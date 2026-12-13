/* tests/cext/vecmath_ext.c — Standard CPython 3.13t/3.14t Free-Threaded C Extension (M1)
 *
 * Compiles UNMODIFIED against:
 *   1. Spindle (`-Iinclude`) via host `cc` (clang/gcc/msvc)
 *   2. Spindle (`-Iinclude`) via Anvil (Pure-Taut C/C++ compiler)
 *   3. CPython 3.14 (`python3-config --includes`) for exact differential parity!
 *
 * Exercises:
 *   - METH_KEYWORDS + PyArg_ParseTupleAndKeywords
 *   - PEP 3118 buffer protocol (y* + w*)
 *   - PySequence_Length / PySequence_GetItem + PyMem_Malloc / PyMem_Free
 *   - PyObject_GetAttrString / PyObject_SetAttrString
 *   - Custom C extension type `Vec2` via PyType_Ready (tp_new, tp_dealloc, tp_repr, tp_methods)
 *   - Multi-threaded no-GIL re-entrant calls from 4 real OS threads
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdio.h>

/* 1. axpy(x, y, alpha=1.0, beta=1.0): y[i] = alpha * x[i] + beta * y[i], returns sum(y) */
static PyObject *vecmath_axpy(PyObject *self, PyObject *args, PyObject *kwds) {
    (void)self;
    Py_buffer xbuf;
    Py_buffer ybuf;
    double alpha = 1.0;
    double beta = 1.0;
    static char *kwlist[] = {"x", "y", "alpha", "beta", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "y*w*|dd", kwlist, &xbuf, &ybuf, &alpha, &beta)) {
        return NULL;
    }
    if (xbuf.len != ybuf.len || (xbuf.len % (Py_ssize_t)sizeof(double)) != 0) {
        PyBuffer_Release(&xbuf);
        PyBuffer_Release(&ybuf);
        PyErr_SetString(PyExc_ValueError, "buffers must have equal lengths divisible by 8");
        return NULL;
    }
    Py_ssize_t n = xbuf.len / (Py_ssize_t)sizeof(double);
    const double *x = (const double *)xbuf.buf;
    double *y = (double *)ybuf.buf;
    double acc = 0.0;
    for (Py_ssize_t i = 0; i < n; ++i) {
        y[i] = alpha * x[i] + beta * y[i];
        acc += y[i];
    }
    PyBuffer_Release(&xbuf);
    PyBuffer_Release(&ybuf);
    return PyFloat_FromDouble(acc);
}

/* 2. dot_seq(a, b): PySequence_Length + PySequence_GetItem + PyMem_Malloc/Free */
static PyObject *vecmath_dot_seq(PyObject *self, PyObject *args) {
    (void)self;
    PyObject *seq_a = NULL;
    PyObject *seq_b = NULL;
    if (!PyArg_ParseTuple(args, "OO", &seq_a, &seq_b)) {
        return NULL;
    }
    Py_ssize_t na = PySequence_Length(seq_a);
    Py_ssize_t nb = PySequence_Length(seq_b);
    if (na < 0 || nb < 0) {
        return NULL;
    }
    if (na != nb) {
        PyErr_SetString(PyExc_ValueError, "sequences must have equal length");
        return NULL;
    }
    double *tmp = (double *)PyMem_Malloc((size_t)(na > 0 ? na : 1) * sizeof(double));
    if (!tmp) {
        PyErr_SetString(PyExc_MemoryError, "PyMem_Malloc failed");
        return NULL;
    }
    double total = 0.0;
    for (Py_ssize_t i = 0; i < na; ++i) {
        PyObject *ea = PySequence_GetItem(seq_a, i);
        PyObject *eb = PySequence_GetItem(seq_b, i);
        if (!ea || !eb) {
            Py_XDECREF(ea);
            Py_XDECREF(eb);
            PyMem_Free(tmp);
            return NULL;
        }
        double da = PyFloat_AsDouble(ea);
        double db = PyFloat_AsDouble(eb);
        Py_DECREF(ea);
        Py_DECREF(eb);
        if (PyErr_Occurred()) {
            PyMem_Free(tmp);
            return NULL;
        }
        tmp[i] = da * db;
        total += tmp[i];
    }
    PyMem_Free(tmp);
    return PyFloat_FromDouble(total);
}

/* 3. bump_attr(obj, name, delta=1): PyObject_GetAttrString + PyObject_SetAttrString */
static PyObject *vecmath_bump_attr(PyObject *self, PyObject *args, PyObject *kwds) {
    (void)self;
    PyObject *obj = NULL;
    const char *name = NULL;
    long delta = 1;
    static char *kwlist[] = {"obj", "name", "delta", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "Os|l", kwlist, &obj, &name, &delta)) {
        return NULL;
    }
    PyObject *cur = PyObject_GetAttrString(obj, name);
    if (!cur) {
        return NULL;
    }
    long val = PyLong_AsLong(cur);
    Py_DECREF(cur);
    if (PyErr_Occurred()) {
        return NULL;
    }
    long next = val + delta;
    PyObject *nv = PyLong_FromLong(next);
    if (!nv) {
        return NULL;
    }
    if (PyObject_SetAttrString(obj, name, nv) < 0) {
        Py_DECREF(nv);
        return NULL;
    }
    return nv;
}

/* 4. Custom C Extension Type `Vec2` */
typedef struct {
    PyObject_HEAD
    double x;
    double y;
} Vec2Object;

static PyTypeObject Vec2Type;

static void Vec2_dealloc(Vec2Object *self) {
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static PyObject *Vec2_new(PyTypeObject *type, PyObject *args, PyObject *kwds) {
    double x = 0.0;
    double y = 0.0;
    static char *kwlist[] = {"x", "y", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "|dd", kwlist, &x, &y)) {
        return NULL;
    }
    Vec2Object *self = (Vec2Object *)type->tp_alloc(type, 0);
    if (!self) {
        return NULL;
    }
    self->x = x;
    self->y = y;
    return (PyObject *)self;
}

static PyObject *Vec2_repr(Vec2Object *self) {
    char buf[96];
    snprintf(buf, sizeof(buf), "Vec2(%.1f, %.1f)", self->x, self->y);
    return PyUnicode_FromString(buf);
}

static PyObject *Vec2_norm2(Vec2Object *self, PyObject *ignored) {
    (void)ignored;
    return PyFloat_FromDouble(self->x * self->x + self->y * self->y);
}

static PyObject *Vec2_scale(Vec2Object *self, PyObject *args, PyObject *kwds) {
    double factor = 1.0;
    static char *kwlist[] = {"factor", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "d", kwlist, &factor)) {
        return NULL;
    }
    Vec2Object *out = (Vec2Object *)Vec2Type.tp_alloc(&Vec2Type, 0);
    if (!out) {
        return NULL;
    }
    out->x = self->x * factor;
    out->y = self->y * factor;
    return (PyObject *)out;
}

static PyObject *Vec2_dot(Vec2Object *self, PyObject *other_obj) {
    Vec2Object *other = (Vec2Object *)other_obj;
    return PyFloat_FromDouble(self->x * other->x + self->y * other->y);
}

static PyMethodDef Vec2_methods[] = {
    {"norm2", NULL, METH_NOARGS, "Squared Euclidean norm"},
    {"scale", NULL, METH_VARARGS | METH_KEYWORDS, "Return scaled Vec2"},
    {"dot", NULL, METH_O, "Dot product with another Vec2"},
    {NULL, NULL, 0, NULL}
};

static PyTypeObject Vec2Type = {
    PyVarObject_HEAD_INIT(NULL, 0)
    "vecmath_ext.Vec2"
};

static PyMethodDef VecmathMethods[] = {
    {"axpy", NULL, METH_VARARGS | METH_KEYWORDS, "In-place AXPY on double buffers"},
    {"dot_seq", vecmath_dot_seq, METH_VARARGS, "Dot product over Python sequences using PySequence + PyMem"},
    {"bump_attr", NULL, METH_VARARGS | METH_KEYWORDS, "Increment numeric attribute via C-API"},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef vecmathmodule = {
    PyModuleDef_HEAD_INIT,
    "vecmath_ext",
    "Spindle M1 CPython 3.14t C-API compatibility test extension",
    -1,
    VecmathMethods,
    NULL, NULL, NULL, NULL
};

PyMODINIT_FUNC PyInit_vecmath_ext(void) {
    VecmathMethods[0].ml_meth = (PyCFunction)vecmath_axpy;
    VecmathMethods[2].ml_meth = (PyCFunction)vecmath_bump_attr;
    Vec2_methods[0].ml_meth = (PyCFunction)Vec2_norm2;
    Vec2_methods[1].ml_meth = (PyCFunction)Vec2_scale;
    Vec2_methods[2].ml_meth = (PyCFunction)Vec2_dot;
    Vec2Type.tp_name = "vecmath_ext.Vec2";
    Vec2Type.tp_basicsize = (Py_ssize_t)sizeof(Vec2Object);
    Vec2Type.tp_itemsize = 0;
    Vec2Type.tp_flags = Py_TPFLAGS_DEFAULT;
    Vec2Type.tp_doc = "2D double vector C extension type";
    Vec2Type.tp_dealloc = (destructor)Vec2_dealloc;
    Vec2Type.tp_repr = (reprfunc)Vec2_repr;
    Vec2Type.tp_methods = Vec2_methods;
    Vec2Type.tp_new = Vec2_new;

    if (PyType_Ready(&Vec2Type) < 0) {
        return NULL;
    }
    PyObject *m = PyModule_Create(&vecmathmodule);
    if (!m) {
        return NULL;
    }
    Py_INCREF((PyObject *)&Vec2Type);
    if (PyModule_AddObject(m, "Vec2", (PyObject *)&Vec2Type) < 0) {
        Py_DECREF((PyObject *)&Vec2Type);
        Py_DECREF(m);
        return NULL;
    }
    return m;
}

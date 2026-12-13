/* tests/cext/spam_ext.c — Unmodified Standard CPython 3.13t/3.14t C-Extension Test
 *
 * Uses standard `#include <Python.h>`, `PyModule_Create`, `PyArg_ParseTuple`, `PyLong_FromLong`,
 * `PyFloat_FromDouble`, `PyUnicode_FromString`, `PyList_New`, `PyDict_New`, and PEP 3118
 * `PyObject_GetBuffer` / `PyBuffer_Release`.
 *
 * Compiles identically against:
 *   1. Spindle `include/Python.h` via Anvil (`anvil -c -O2 -Iinclude ...`)
 *   2. Spindle `include/Python.h` via host C compiler (`cc -shared -O2 -Iinclude ...`)
 *   3. CPython 3.14 headers (`cc -shared -O2 $(python3-config --includes) ...`)
 */
#include <Python.h>
#include <stdint.h>

static PyObject *spam_add(PyObject *self, PyObject *args) {
    long a = 0, b = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "ll", &a, &b)) {
        return NULL;
    }
    return PyLong_FromLong(a + b);
}

static PyObject *spam_scale_add(PyObject *self, PyObject *args) {
    double a = 0.0, b = 0.0;
    (void)self;
    if (!PyArg_ParseTuple(args, "dd", &a, &b)) {
        return NULL;
    }
    return PyFloat_FromDouble(a * 2.5 + b);
}

static PyObject *spam_greet(PyObject *self, PyObject *args) {
    const char *name = NULL;
    (void)self;
    if (!PyArg_ParseTuple(args, "s", &name)) {
        return NULL;
    }
    char buf[256];
    const char *prefix = "hello, ";
    int pos = 0;
    for (int i = 0; prefix[i] && pos < 240; ++i) buf[pos++] = prefix[i];
    for (int i = 0; name[i] && pos < 254; ++i) buf[pos++] = name[i];
    buf[pos] = '\0';
    return PyUnicode_FromString(buf);
}

/* PEP 3118 zero-copy read-only buffer sum kernel */
static PyObject *spam_sum_buffer(PyObject *self, PyObject *args) {
    Py_buffer view;
    (void)self;
    if (!PyArg_ParseTuple(args, "y*", &view)) {
        return NULL;
    }
    const uint8_t *data = (const uint8_t *)view.buf;
    int64_t total = 0;
    for (Py_ssize_t i = 0; i < view.len; ++i) {
        total += (int64_t)data[i];
    }
    PyBuffer_Release(&view);
    return PyLong_FromLong((long)total);
}

/* PEP 3118 zero-copy writable buffer in-place XOR transform */
static PyObject *spam_xor_inplace(PyObject *self, PyObject *args) {
    Py_buffer view;
    int key = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "w*i", &view, &key)) {
        return NULL;
    }
    uint8_t *data = (uint8_t *)view.buf;
    uint8_t k = (uint8_t)(key & 0xFF);
    for (Py_ssize_t i = 0; i < view.len; ++i) {
        data[i] ^= k;
    }
    Py_ssize_t n = view.len;
    PyBuffer_Release(&view);
    return PyLong_FromLong((long)n);
}

/* Direct PyObject_GetBuffer / PyBuffer_Release API test */
static PyObject *spam_buffer_checksum(PyObject *self, PyObject *arg) {
    Py_buffer view;
    (void)self;
    if (PyObject_GetBuffer(arg, &view, PyBUF_SIMPLE) != 0) {
        return NULL;
    }
    const uint8_t *data = (const uint8_t *)view.buf;
    uint64_t acc = 17;
    for (Py_ssize_t i = 0; i < view.len; ++i) {
        acc = (acc * 31 + (uint64_t)data[i]) & 0x7FFFFFFFULL;
    }
    PyBuffer_Release(&view);
    return PyLong_FromLong((long)acc);
}

static PyObject *spam_make_report(PyObject *self, PyObject *args) {
    long n = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "l", &n)) {
        return NULL;
    }
    PyObject *d = PyDict_New();
    PyObject *lst = PyList_New(3);
    PyList_SetItem(lst, 0, PyLong_FromLong(n));
    PyList_SetItem(lst, 1, PyLong_FromLong(n * n));
    PyList_SetItem(lst, 2, PyLong_FromLong(n * n * n));
    PyDict_SetItemString(d, "powers", lst);
    Py_DECREF(lst);
    PyObject *tag = PyUnicode_FromString("ok");
    PyDict_SetItemString(d, "status", tag);
    Py_DECREF(tag);
    return d;
}

static PyObject *spam_is_nogil(PyObject *self, PyObject *ignored) {
    (void)self;
    (void)ignored;
#ifdef Py_GIL_DISABLED
    return PyLong_FromLong(Py_GIL_DISABLED);
#else
    return PyLong_FromLong(0);
#endif
}

static PyMethodDef SpamMethods[] = {
    {"add", spam_add, METH_VARARGS, "Add two integers."},
    {"scale_add", spam_scale_add, METH_VARARGS, "Compute a * 2.5 + b."},
    {"greet", spam_greet, METH_VARARGS, "Return greeting string."},
    {"sum_buffer", spam_sum_buffer, METH_VARARGS, "Sum bytes via PEP 3118 y* buffer."},
    {"xor_inplace", spam_xor_inplace, METH_VARARGS, "XOR mutable buffer in-place via w*."},
    {"buffer_checksum", spam_buffer_checksum, METH_O, "Checksum via direct PyObject_GetBuffer."},
    {"make_report", spam_make_report, METH_VARARGS, "Build dict + list via C-API."},
    {"is_nogil", spam_is_nogil, METH_NOARGS, "Return Py_GIL_DISABLED compile-time flag."},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef spammodule = {
    PyModuleDef_HEAD_INIT,
    "spam_ext",
    "CPython 3.13t/3.14t compatible C extension test module",
    -1,
    SpamMethods
};

PyMODINIT_FUNC PyInit_spam_ext(void) {
    PyObject *m = PyModule_Create(&spammodule);
    if (!m) return NULL;
    PyModule_AddIntConstant(m, "MAGIC", 1337);
    return m;
}

/* tests/cext/ndarray_ext.c — Authentic CPython 3.14t Free-Threaded 2D Strided NdArray C Extension (M10)
 *
 * Compiles UNMODIFIED against BOTH:
 *   1. Pivot (`-Iinclude`) via host `cc` or Carve
 *   2. Official CPython 3.14 (`python3.14-config --includes`) for bit-exact differential parity!
 *
 * Features:
 *   - PEP 489 multi-phase init (`PyModuleDef_Init`, `Py_mod_exec`) + PEP 703 (`Py_MOD_GIL_NOT_USED`)
 *   - Custom C type `NdArray` with atomic-refcounted shared `NdStorage`
 *   - Zero-copy strided views (`transpose()`, `slice_rows(start, stop)`) sharing identical backing memory
 *   - Strided 2D float64 `matmul(other)`, `scale(alpha)`, `sum()`, `get(r, c)`, `set(r, c, v)`
 *   - Zero-copy `as_memoryview()` (`PyMemoryView_FromMemory`)
 *   - Zero-copy DLPack v1.0 export (`__dlpack__`, `__dlpack_device__`) for Python <-> C <-> Taut interop!
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    double  *data;
    int64_t  refcnt;
    int64_t  nelems;
} NdStorage;

static NdStorage *nd_storage_new(int64_t nelems) {
    NdStorage *st = (NdStorage *)malloc(sizeof(NdStorage));
    if (!st) return NULL;
    int64_t alloc_n = nelems > 0 ? nelems : 1;
    st->data = (double *)calloc((size_t)alloc_n, sizeof(double));
    if (!st->data) {
        free(st);
        return NULL;
    }
    st->refcnt = 1;
    st->nelems = nelems;
    return st;
}

static void nd_storage_incref(NdStorage *st) {
    if (st) __atomic_add_fetch(&st->refcnt, 1, __ATOMIC_RELAXED);
}

static void nd_storage_decref(NdStorage *st) {
    if (!st) return;
    if (__atomic_sub_fetch(&st->refcnt, 1, __ATOMIC_ACQ_REL) == 0) {
        free(st->data);
        free(st);
    }
}

typedef struct {
    PyObject_HEAD
    NdStorage *storage;
    int64_t    offset;   /* element offset into storage->data */
    int64_t    rows;
    int64_t    cols;
    int64_t    stride0;  /* in elements (not bytes) */
    int64_t    stride1;  /* in elements (not bytes) */
} NdArrayObject;

static PyTypeObject NdArrayType;

static NdArrayObject *nd_alloc_view(
    NdStorage *st, int64_t offset, int64_t rows, int64_t cols, int64_t s0, int64_t s1
) {
    NdArrayObject *obj = (NdArrayObject *)NdArrayType.tp_alloc(&NdArrayType, 0);
    if (!obj) return NULL;
    nd_storage_incref(st);
    obj->storage = st;
    obj->offset = offset;
    obj->rows = rows;
    obj->cols = cols;
    obj->stride0 = s0;
    obj->stride1 = s1;
    return obj;
}

static void NdArray_dealloc(NdArrayObject *self) {
    nd_storage_decref(self->storage);
    self->storage = NULL;
    Py_TYPE(self)->tp_free((PyObject *)self);
}

static PyObject *NdArray_new(PyTypeObject *type, PyObject *args, PyObject *kwds) {
    long long rows = 0;
    long long cols = 0;
    static char *kwlist[] = {"rows", "cols", NULL};
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "LL", kwlist, &rows, &cols)) {
        return NULL;
    }
    if (rows < 0 || cols < 0 || rows > 16384 || cols > 16384) {
        PyErr_SetString(PyExc_ValueError, "NdArray dimensions out of bounds");
        return NULL;
    }
    NdStorage *st = nd_storage_new((int64_t)rows * (int64_t)cols);
    if (!st) {
        PyErr_SetString(PyExc_MemoryError, "NdArray allocation failed");
        return NULL;
    }
    NdArrayObject *self = (NdArrayObject *)type->tp_alloc(type, 0);
    if (!self) {
        nd_storage_decref(st);
        return NULL;
    }
    self->storage = st;
    self->offset = 0;
    self->rows = (int64_t)rows;
    self->cols = (int64_t)cols;
    self->stride0 = (int64_t)cols;
    self->stride1 = 1;
    return (PyObject *)self;
}

static PyObject *NdArray_repr(NdArrayObject *self) {
    char buf[128];
    snprintf(
        buf, sizeof(buf),
        "NdArray(shape=(%lld, %lld), strides=(%lld, %lld))",
        (long long)self->rows, (long long)self->cols,
        (long long)(self->stride0 * (int64_t)sizeof(double)),
        (long long)(self->stride1 * (int64_t)sizeof(double))
    );
    return PyUnicode_FromString(buf);
}

static PyObject *NdArray_shape(NdArrayObject *self, PyObject *ignored) {
    (void)ignored;
    PyObject *t = PyTuple_New(2);
    if (!t) return NULL;
    PyTuple_SetItem(t, 0, PyLong_FromLongLong((long long)self->rows));
    PyTuple_SetItem(t, 1, PyLong_FromLongLong((long long)self->cols));
    return t;
}

static PyObject *NdArray_strides(NdArrayObject *self, PyObject *ignored) {
    (void)ignored;
    PyObject *t = PyTuple_New(2);
    if (!t) return NULL;
    PyTuple_SetItem(t, 0, PyLong_FromLongLong((long long)(self->stride0 * (int64_t)sizeof(double))));
    PyTuple_SetItem(t, 1, PyLong_FromLongLong((long long)(self->stride1 * (int64_t)sizeof(double))));
    return t;
}

static PyObject *NdArray_data_ptr(NdArrayObject *self, PyObject *ignored) {
    (void)ignored;
    double *p = self->storage ? (self->storage->data + self->offset) : NULL;
    return PyLong_FromLongLong((long long)(uintptr_t)p);
}

static PyObject *NdArray_get(NdArrayObject *self, PyObject *args) {
    long long r = 0, c = 0;
    if (!PyArg_ParseTuple(args, "LL", &r, &c)) return NULL;
    if (r < 0 || r >= self->rows || c < 0 || c >= self->cols) {
        PyErr_SetString(PyExc_IndexError, "NdArray index out of bounds");
        return NULL;
    }
    double v = self->storage->data[self->offset + r * self->stride0 + c * self->stride1];
    return PyFloat_FromDouble(v);
}

static PyObject *NdArray_set(NdArrayObject *self, PyObject *args) {
    long long r = 0, c = 0;
    double v = 0.0;
    if (!PyArg_ParseTuple(args, "LLd", &r, &c, &v)) return NULL;
    if (r < 0 || r >= self->rows || c < 0 || c >= self->cols) {
        PyErr_SetString(PyExc_IndexError, "NdArray index out of bounds");
        return NULL;
    }
    self->storage->data[self->offset + r * self->stride0 + c * self->stride1] = v;
    Py_RETURN_NONE;
}

static PyObject *NdArray_transpose(NdArrayObject *self, PyObject *ignored) {
    (void)ignored;
    return (PyObject *)nd_alloc_view(
        self->storage, self->offset, self->cols, self->rows, self->stride1, self->stride0
    );
}

static PyObject *NdArray_slice_rows(NdArrayObject *self, PyObject *args) {
    long long start = 0, stop = 0;
    if (!PyArg_ParseTuple(args, "LL", &start, &stop)) return NULL;
    if (start < 0 || stop < start || stop > self->rows) {
        PyErr_SetString(PyExc_IndexError, "NdArray row slice out of bounds");
        return NULL;
    }
    return (PyObject *)nd_alloc_view(
        self->storage,
        self->offset + start * self->stride0,
        stop - start,
        self->cols,
        self->stride0,
        self->stride1
    );
}

static PyObject *NdArray_sum(NdArrayObject *self, PyObject *ignored) {
    (void)ignored;
    const double *base = self->storage->data + self->offset;
    double acc = 0.0;
    for (int64_t r = 0; r < self->rows; ++r) {
        const double *rp = base + r * self->stride0;
        for (int64_t c = 0; c < self->cols; ++c) {
            acc += rp[c * self->stride1];
        }
    }
    return PyFloat_FromDouble(acc);
}

static PyObject *NdArray_scale(NdArrayObject *self, PyObject *args) {
    double alpha = 1.0;
    if (!PyArg_ParseTuple(args, "d", &alpha)) return NULL;
    double *base = self->storage->data + self->offset;
    for (int64_t r = 0; r < self->rows; ++r) {
        double *rp = base + r * self->stride0;
        for (int64_t c = 0; c < self->cols; ++c) {
            rp[c * self->stride1] *= alpha;
        }
    }
    Py_RETURN_NONE;
}

static PyObject *NdArray_matmul(NdArrayObject *self, PyObject *other_obj) {
    NdArrayObject *other = (NdArrayObject *)other_obj;
    if (!other || self->cols != other->rows) {
        PyErr_SetString(PyExc_ValueError, "NdArray matmul shape mismatch");
        return NULL;
    }
    int64_t M = self->rows;
    int64_t K = self->cols;
    int64_t N = other->cols;
    NdStorage *out_st = nd_storage_new(M * N);
    if (!out_st) {
        PyErr_SetString(PyExc_MemoryError, "NdArray matmul allocation failed");
        return NULL;
    }
    const double *a_base = self->storage->data + self->offset;
    const double *b_base = other->storage->data + other->offset;
    double *c_base = out_st->data;
    int64_t as0 = self->stride0, as1 = self->stride1;
    int64_t bs0 = other->stride0, bs1 = other->stride1;

    if (as1 == 1 && bs1 == 1) {
        /* Cache-friendly contiguous row-major i-k-j kernel */
        for (int64_t i = 0; i < M; ++i) {
            const double *arow = a_base + i * as0;
            double *crow = c_base + i * N;
            for (int64_t k = 0; k < K; ++k) {
                double aik = arow[k];
                const double *brow = b_base + k * bs0;
                for (int64_t j = 0; j < N; ++j) {
                    crow[j] += aik * brow[j];
                }
            }
        }
    } else {
        /* General strided 2D kernel (handles transposed views directly without copies!) */
        for (int64_t i = 0; i < M; ++i) {
            double *crow = c_base + i * N;
            for (int64_t j = 0; j < N; ++j) {
                double acc = 0.0;
                for (int64_t k = 0; k < K; ++k) {
                    acc += a_base[i * as0 + k * as1] * b_base[k * bs0 + j * bs1];
                }
                crow[j] = acc;
            }
        }
    }

    NdArrayObject *out = (NdArrayObject *)NdArrayType.tp_alloc(&NdArrayType, 0);
    if (!out) {
        nd_storage_decref(out_st);
        return NULL;
    }
    out->storage = out_st;
    out->offset = 0;
    out->rows = M;
    out->cols = N;
    out->stride0 = N;
    out->stride1 = 1;
    return (PyObject *)out;
}

static PyObject *NdArray_as_memoryview(NdArrayObject *self, PyObject *ignored) {
    (void)ignored;
    if (self->stride1 != 1 || self->stride0 != self->cols) {
        PyErr_SetString(PyExc_BufferError, "NdArray view is not C-contiguous");
        return NULL;
    }
    char *raw = (char *)(self->storage->data + self->offset);
    Py_ssize_t nbytes = (Py_ssize_t)(self->rows * self->cols * (int64_t)sizeof(double));
    return PyMemoryView_FromMemory(raw, nbytes, PyBUF_WRITE);
}

/* DLPack v1.0 Zero-Copy Tensor Export */
typedef struct {
    int32_t device_type;
    int32_t device_id;
} NdDLDevice;

typedef struct {
    uint8_t  code;
    uint8_t  bits;
    uint16_t lanes;
} NdDLDataType;

typedef struct {
    void        *data;
    NdDLDevice   device;
    int32_t      ndim;
    NdDLDataType dtype;
    int64_t     *shape;
    int64_t     *strides;
    uint64_t     byte_offset;
} NdDLTensor;

typedef struct NdDLManagedTensor {
    NdDLTensor dl_tensor;
    void      *manager_ctx;
    void     (*deleter)(struct NdDLManagedTensor *self);
    int64_t    shape_buf[2];
    int64_t    strides_buf[2];
} NdDLManagedTensor;

static void nd_dlpack_deleter(NdDLManagedTensor *mt) {
    if (!mt) return;
    if (mt->manager_ctx) {
        nd_storage_decref((NdStorage *)mt->manager_ctx);
        mt->manager_ctx = NULL;
    }
    free(mt);
}

static void nd_dlpack_capsule_destructor(PyObject *cap) {
    NdDLManagedTensor *mt = (NdDLManagedTensor *)PyCapsule_GetPointer(cap, "dltensor");
    if (mt && mt->deleter) {
        mt->deleter(mt);
    } else {
        PyErr_Clear();
    }
}

static PyObject *NdArray_dlpack(NdArrayObject *self, PyObject *ignored) {
    (void)ignored;
    NdDLManagedTensor *mt = (NdDLManagedTensor *)calloc(1, sizeof(NdDLManagedTensor));
    if (!mt) {
        PyErr_SetString(PyExc_MemoryError, "DLPack allocation failed");
        return NULL;
    }
    nd_storage_incref(self->storage);
    mt->shape_buf[0] = self->rows;
    mt->shape_buf[1] = self->cols;
    mt->strides_buf[0] = self->stride0;
    mt->strides_buf[1] = self->stride1;
    mt->dl_tensor.data = (void *)(self->storage->data + self->offset);
    mt->dl_tensor.device.device_type = 1; /* kDLCPU */
    mt->dl_tensor.device.device_id = 0;
    mt->dl_tensor.ndim = 2;
    mt->dl_tensor.dtype.code = 2;  /* kDLFloat */
    mt->dl_tensor.dtype.bits = 64;
    mt->dl_tensor.dtype.lanes = 1;
    mt->dl_tensor.shape = mt->shape_buf;
    mt->dl_tensor.strides = mt->strides_buf;
    mt->dl_tensor.byte_offset = 0;
    mt->manager_ctx = (void *)self->storage;
    mt->deleter = nd_dlpack_deleter;
    PyObject *cap = PyCapsule_New((void *)mt, "dltensor", nd_dlpack_capsule_destructor);
    if (!cap) {
        nd_dlpack_deleter(mt);
        return NULL;
    }
    return cap;
}

static PyObject *NdArray_dlpack_device(NdArrayObject *self, PyObject *ignored) {
    (void)self;
    (void)ignored;
    PyObject *t = PyTuple_New(2);
    if (!t) return NULL;
    PyTuple_SetItem(t, 0, PyLong_FromLong(1));
    PyTuple_SetItem(t, 1, PyLong_FromLong(0));
    return t;
}

static PyObject *ndarray_from_list(PyObject *self, PyObject *rows_obj) {
    (void)self;
    Py_ssize_t rows = PySequence_Length(rows_obj);
    if (rows < 0) return NULL;
    Py_ssize_t cols = 0;
    if (rows > 0) {
        PyObject *r0 = PySequence_GetItem(rows_obj, 0);
        if (!r0) return NULL;
        cols = PySequence_Length(r0);
        Py_DECREF(r0);
        if (cols < 0) return NULL;
    }
    NdStorage *st = nd_storage_new((int64_t)rows * (int64_t)cols);
    if (!st) {
        PyErr_SetString(PyExc_MemoryError, "NdArray from_list allocation failed");
        return NULL;
    }
    for (Py_ssize_t r = 0; r < rows; ++r) {
        PyObject *row = PySequence_GetItem(rows_obj, r);
        if (!row) {
            nd_storage_decref(st);
            return NULL;
        }
        Py_ssize_t rlen = PySequence_Length(row);
        if (rlen != cols) {
            Py_DECREF(row);
            nd_storage_decref(st);
            PyErr_SetString(PyExc_ValueError, "NdArray rows must have equal length");
            return NULL;
        }
        for (Py_ssize_t c = 0; c < cols; ++c) {
            PyObject *item = PySequence_GetItem(row, c);
            if (!item) {
                Py_DECREF(row);
                nd_storage_decref(st);
                return NULL;
            }
            double val = PyFloat_AsDouble(item);
            Py_DECREF(item);
            if (PyErr_Occurred()) {
                Py_DECREF(row);
                nd_storage_decref(st);
                return NULL;
            }
            st->data[r * cols + c] = val;
        }
        Py_DECREF(row);
    }
    NdArrayObject *out = (NdArrayObject *)NdArrayType.tp_alloc(&NdArrayType, 0);
    if (!out) {
        nd_storage_decref(st);
        return NULL;
    }
    out->storage = st;
    out->offset = 0;
    out->rows = (int64_t)rows;
    out->cols = (int64_t)cols;
    out->stride0 = (int64_t)cols;
    out->stride1 = 1;
    return (PyObject *)out;
}

static PyObject *ndarray_fill_pattern(PyObject *self, PyObject *args) {
    (void)self;
    long long rows = 0, cols = 0, mul = 7, add = 3, modv = 13;
    if (!PyArg_ParseTuple(args, "LLLLL", &rows, &cols, &mul, &add, &modv)) return NULL;
    if (rows < 0 || cols < 0 || modv <= 0) {
        PyErr_SetString(PyExc_ValueError, "invalid pattern parameters");
        return NULL;
    }
    NdStorage *st = nd_storage_new((int64_t)rows * (int64_t)cols);
    if (!st) {
        PyErr_SetString(PyExc_MemoryError, "NdArray allocation failed");
        return NULL;
    }
    int64_t n = (int64_t)rows * (int64_t)cols;
    for (int64_t i = 0; i < n; ++i) {
        st->data[i] = (double)((i * mul + add) % modv) * 0.1;
    }
    NdArrayObject *out = (NdArrayObject *)NdArrayType.tp_alloc(&NdArrayType, 0);
    if (!out) {
        nd_storage_decref(st);
        return NULL;
    }
    out->storage = st;
    out->offset = 0;
    out->rows = (int64_t)rows;
    out->cols = (int64_t)cols;
    out->stride0 = (int64_t)cols;
    out->stride1 = 1;
    return (PyObject *)out;
}

static PyMethodDef NdArray_methods[] = {
    {"shape", NULL, METH_NOARGS, "Return (rows, cols) tuple"},
    {"strides", NULL, METH_NOARGS, "Return (stride0_bytes, stride1_bytes) tuple"},
    {"data_ptr", NULL, METH_NOARGS, "Return backing double* address as int"},
    {"get", NULL, METH_VARARGS, "Get float64 element at (r, c)"},
    {"set", NULL, METH_VARARGS, "Set float64 element at (r, c, val)"},
    {"transpose", NULL, METH_NOARGS, "Return zero-copy strided transposed view"},
    {"slice_rows", NULL, METH_VARARGS, "Return zero-copy row-sliced view"},
    {"sum", NULL, METH_NOARGS, "Sum all float64 elements"},
    {"scale", NULL, METH_VARARGS, "In-place scalar multiplication"},
    {"matmul", NULL, METH_O, "2D strided matrix multiply"},
    {"as_memoryview", NULL, METH_NOARGS, "Return zero-copy writable memoryview"},
    {"__dlpack__", NULL, METH_NOARGS, "Export DLPack v1.0 dltensor capsule"},
    {"__dlpack_device__", NULL, METH_NOARGS, "Return DLPack (device_type, device_id)"},
    {NULL, NULL, 0, NULL}
};

static PyTypeObject NdArrayType = {
    PyVarObject_HEAD_INIT(NULL, 0)
    "ndarray_ext.NdArray"
};

static PyMethodDef NdArrayModMethods[] = {
    {"from_list", ndarray_from_list, METH_O, "Create 2D NdArray from nested Python sequences"},
    {"fill_pattern", ndarray_fill_pattern, METH_VARARGS, "Create deterministic 2D float64 test matrix"},
    {NULL, NULL, 0, NULL}
};

static int ndarray_mod_exec(PyObject *m) {
    NdArray_methods[0].ml_meth = (PyCFunction)NdArray_shape;
    NdArray_methods[1].ml_meth = (PyCFunction)NdArray_strides;
    NdArray_methods[2].ml_meth = (PyCFunction)NdArray_data_ptr;
    NdArray_methods[3].ml_meth = (PyCFunction)NdArray_get;
    NdArray_methods[4].ml_meth = (PyCFunction)NdArray_set;
    NdArray_methods[5].ml_meth = (PyCFunction)NdArray_transpose;
    NdArray_methods[6].ml_meth = (PyCFunction)NdArray_slice_rows;
    NdArray_methods[7].ml_meth = (PyCFunction)NdArray_sum;
    NdArray_methods[8].ml_meth = (PyCFunction)NdArray_scale;
    NdArray_methods[9].ml_meth = (PyCFunction)NdArray_matmul;
    NdArray_methods[10].ml_meth = (PyCFunction)NdArray_as_memoryview;
    NdArray_methods[11].ml_meth = (PyCFunction)NdArray_dlpack;
    NdArray_methods[12].ml_meth = (PyCFunction)NdArray_dlpack_device;

    NdArrayType.tp_name = "ndarray_ext.NdArray";
    NdArrayType.tp_basicsize = (Py_ssize_t)sizeof(NdArrayObject);
    NdArrayType.tp_itemsize = 0;
    NdArrayType.tp_flags = Py_TPFLAGS_DEFAULT;
    NdArrayType.tp_doc = "2D strided float64 NdArray with zero-copy views and DLPack v1.0";
    NdArrayType.tp_dealloc = (destructor)NdArray_dealloc;
    NdArrayType.tp_repr = (reprfunc)NdArray_repr;
    NdArrayType.tp_methods = NdArray_methods;
    NdArrayType.tp_new = NdArray_new;

    if (PyType_Ready(&NdArrayType) < 0) return -1;
    Py_INCREF((PyObject *)&NdArrayType);
    if (PyModule_AddObject(m, "NdArray", (PyObject *)&NdArrayType) < 0) {
        Py_DECREF((PyObject *)&NdArrayType);
        return -1;
    }
    return 0;
}

static PyModuleDef_Slot ndarray_slots[] = {
    {Py_mod_exec, (void *)ndarray_mod_exec},
#ifdef Py_mod_gil
    {Py_mod_gil, Py_MOD_GIL_NOT_USED},
#endif
    {0, NULL}
};

static struct PyModuleDef ndarray_module = {
    PyModuleDef_HEAD_INIT,
    "ndarray_ext",
    "Pivot M10 2D strided NdArray C extension (PEP 703 + DLPack v1.0)",
    0,
    NdArrayModMethods,
    ndarray_slots,
    NULL,
    NULL,
    NULL
};

PyMODINIT_FUNC PyInit_ndarray_ext(void) {
    return PyModuleDef_Init(&ndarray_module);
}

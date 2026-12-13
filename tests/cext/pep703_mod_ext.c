/* tests/cext/pep703_mod_ext.c — Authentic CPython 3.13t/3.14t PEP 703 Multi-Phase Init & DLPack C Extension
 *
 * Compiles UNMODIFIED against BOTH Spindle `include/Python.h` (with Anvil or cc) AND host CPython 3.14t headers!
 * Exercises:
 *   - PEP 489 multi-phase init (`PyModuleDef_Init`, `Py_mod_exec`)
 *   - PEP 703 free-threaded declaration (`Py_mod_gil = Py_MOD_GIL_NOT_USED`)
 *   - `PyCapsule_New` / `PyCapsule_GetPointer` / `PyCapsule_SetName`
 *   - Zero-copy DLPack v1.0 `DLManagedTensor` inspection + mutation from C!
 */
#include <Python.h>
#include <stdint.h>

typedef struct {
    int32_t device_type;
    int32_t device_id;
} MiniDLDevice;

typedef struct {
    uint8_t  code;
    uint8_t  bits;
    uint16_t lanes;
} MiniDLDataType;

typedef struct {
    void          *data;
    MiniDLDevice   device;
    int32_t        ndim;
    MiniDLDataType dtype;
    int64_t       *shape;
    int64_t       *strides;
    uint64_t       byte_offset;
} MiniDLTensor;

typedef struct MiniDLManagedTensor {
    MiniDLTensor dl_tensor;
    void        *manager_ctx;
    void       (*deleter)(struct MiniDLManagedTensor *self);
} MiniDLManagedTensor;

/* Inspect a DLPack v1.0 `"dltensor"` capsule from C, scale its float64 elements in-place, and return data addr! */
static PyObject *pep703_dlpack_scale_f64(PyObject *self, PyObject *args) {
    PyObject *cap = NULL;
    double factor = 1.0;
    (void)self;
    if (!PyArg_ParseTuple(args, "Od", &cap, &factor)) {
        return NULL;
    }
    MiniDLManagedTensor *mt = (MiniDLManagedTensor *)PyCapsule_GetPointer(cap, "dltensor");
    if (!mt) {
        return NULL;
    }
    double *data = (double *)((uint8_t *)mt->dl_tensor.data + mt->dl_tensor.byte_offset);
    int64_t n = (mt->dl_tensor.ndim >= 1 && mt->dl_tensor.shape) ? mt->dl_tensor.shape[0] : 0;
    double sum = 0.0;
    for (int64_t i = 0; i < n; ++i) {
        data[i] = data[i] * factor;
        sum += data[i];
    }
    PyObject *tup = PyTuple_New(2);
    PyTuple_SetItem(tup, 0, PyLong_FromLongLong((long long)(uintptr_t)data));
    PyTuple_SetItem(tup, 1, PyFloat_FromDouble(sum));
    return tup;
}

static PyObject *pep703_make_capsule(PyObject *self, PyObject *args) {
    long long v = 0;
    (void)self;
    if (!PyArg_ParseTuple(args, "L", &v)) {
        return NULL;
    }
    return PyCapsule_New((void *)(uintptr_t)v, "spindle.test", NULL);
}

static PyObject *pep703_read_capsule(PyObject *self, PyObject *args) {
    PyObject *cap = NULL;
    (void)self;
    if (!PyArg_ParseTuple(args, "O", &cap)) {
        return NULL;
    }
    void *p = PyCapsule_GetPointer(cap, "spindle.test");
    if (!p) {
        return NULL;
    }
    return PyLong_FromLongLong((long long)(uintptr_t)p);
}

static PyMethodDef pep703_methods[] = {
    {"dlpack_scale_f64", pep703_dlpack_scale_f64, METH_VARARGS, "Scale DLPack float64 tensor in-place"},
    {"make_capsule", pep703_make_capsule, METH_VARARGS, "Create test PyCapsule"},
    {"read_capsule", pep703_read_capsule, METH_VARARGS, "Read test PyCapsule"},
    {NULL, NULL, 0, NULL}
};

static int pep703_mod_exec(PyObject *m) {
    if (PyModule_AddIntConstant(m, "EXEC_RAN", 42) < 0) {
        return -1;
    }
    if (PyModule_AddIntConstant(m, "GIL_DISABLED_BUILD",
#ifdef Py_GIL_DISABLED
        1
#else
        0
#endif
    ) < 0) {
        return -1;
    }
    return 0;
}

static PyModuleDef_Slot pep703_slots[] = {
    {Py_mod_exec, (void *)pep703_mod_exec},
#ifdef Py_mod_gil
    {Py_mod_gil, Py_MOD_GIL_NOT_USED},
#endif
    {0, NULL}
};

static struct PyModuleDef pep703_module = {
    PyModuleDef_HEAD_INIT,
    "pep703_mod_ext",
    "PEP 703 multi-phase free-threaded C extension test",
    0,
    pep703_methods,
    pep703_slots,
    NULL,
    NULL,
    NULL
};

PyMODINIT_FUNC PyInit_pep703_mod_ext(void) {
    return PyModuleDef_Init(&pep703_module);
}

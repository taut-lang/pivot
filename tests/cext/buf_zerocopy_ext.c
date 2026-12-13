/* tests/cext/buf_zerocopy_ext.c — Zero-Copy PEP 3118 Buffer & MemoryView CPython 3.14t C-Extension Test
 *
 * Compiles UNMODIFIED with:
 *   1. Spindle + Anvil (Pure-Taut C/C++ compiler)
 *   2. Spindle + host cc (clang/gcc/msvc)
 *   3. Host CPython 3.14 (`python3-config --includes`)
 */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <stdint.h>

static char g_static_bytes[8] = { 'S', 'P', 'I', 'N', 'D', 'L', 'E', '!' };

static PyObject *buf_addr_and_len(PyObject *self, PyObject *args) {
    PyObject *obj = NULL;
    Py_buffer view;
    if (!PyArg_ParseTuple(args, "O", &obj)) {
        return NULL;
    }
    if (PyObject_GetBuffer(obj, &view, PyBUF_SIMPLE) < 0) {
        return NULL;
    }
    int64_t addr = (int64_t)(uintptr_t)view.buf;
    Py_ssize_t n = view.len;
    PyBuffer_Release(&view);

    PyObject *tup = PyTuple_New(2);
    if (!tup) return NULL;
    PyTuple_SetItem(tup, 0, PyLong_FromLongLong((long long)addr));
    PyTuple_SetItem(tup, 1, PyLong_FromSsize_t(n));
    return tup;
}

static PyObject *buf_xor_inplace(PyObject *self, PyObject *args) {
    Py_buffer view;
    int mask = 0;
    if (!PyArg_ParseTuple(args, "w*i", &view, &mask)) {
        return NULL;
    }
    uint8_t *p = (uint8_t *)view.buf;
    Py_ssize_t n = view.len;
    for (Py_ssize_t i = 0; i < n; ++i) {
        p[i] = (uint8_t)(p[i] ^ (uint8_t)(mask & 0xFF));
    }
    PyBuffer_Release(&view);
    Py_RETURN_NONE;
}

static PyObject *buf_check_buffer(PyObject *self, PyObject *args) {
    PyObject *obj = NULL;
    if (!PyArg_ParseTuple(args, "O", &obj)) {
        return NULL;
    }
    return PyBool_FromLong((long)PyObject_CheckBuffer(obj));
}

static PyObject *buf_static_view(PyObject *self, PyObject *args) {
    return PyMemoryView_FromMemory(g_static_bytes, 8, PyBUF_READ);
}

static PyMethodDef BufZeroCopyMethods[5];
static PyModuleDef BufZeroCopyModule = {
    PyModuleDef_HEAD_INIT,
    "buf_zerocopy_ext",
    "Zero-copy PEP 3118 buffer & memoryview verification extension",
    -1,
    BufZeroCopyMethods,
    NULL, NULL, NULL, NULL
};

PyMODINIT_FUNC PyInit_buf_zerocopy_ext(void) {
    BufZeroCopyMethods[0].ml_name = "addr_and_len";
    BufZeroCopyMethods[0].ml_meth = buf_addr_and_len;
    BufZeroCopyMethods[0].ml_flags = METH_VARARGS;
    BufZeroCopyMethods[0].ml_doc = "Return (raw_ptr_addr, byte_len) via PEP 3118";

    BufZeroCopyMethods[1].ml_name = "xor_inplace";
    BufZeroCopyMethods[1].ml_meth = buf_xor_inplace;
    BufZeroCopyMethods[1].ml_flags = METH_VARARGS;
    BufZeroCopyMethods[1].ml_doc = "XOR writable buffer bytes in-place";

    BufZeroCopyMethods[2].ml_name = "check_buffer";
    BufZeroCopyMethods[2].ml_meth = buf_check_buffer;
    BufZeroCopyMethods[2].ml_flags = METH_VARARGS;
    BufZeroCopyMethods[2].ml_doc = "Check PEP 3118 buffer support";

    BufZeroCopyMethods[3].ml_name = "static_view";
    BufZeroCopyMethods[3].ml_meth = buf_static_view;
    BufZeroCopyMethods[3].ml_flags = METH_NOARGS;
    BufZeroCopyMethods[3].ml_doc = "Return zero-copy memoryview over static C memory";

    BufZeroCopyMethods[4].ml_name = NULL;
    BufZeroCopyMethods[4].ml_meth = NULL;
    BufZeroCopyMethods[4].ml_flags = 0;
    BufZeroCopyMethods[4].ml_doc = NULL;

    return PyModule_Create(&BufZeroCopyModule);
}

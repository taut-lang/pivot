/* include/Python.h — Spindle CPython 3.13t/3.14t Free-Threaded (`Py_GIL_DISABLED = 1`) C-API Header
 *
 * Source-compatible with standard CPython 3.13t/3.14t C extensions (PEP 703 no-GIL + PEP 3118 buffer protocol).
 * Compiles cleanly with Anvil (Pure-Taut C/C++ compiler) and host C compilers (clang/gcc/msvc)
 * across macOS ARM64, Linux x86_64, Linux AArch64, and Windows x86_64.
 */
#ifndef SPINDLE_PYTHON_H
#define SPINDLE_PYTHON_H

#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define PY_MAJOR_VERSION 3
#define PY_MINOR_VERSION 14
#define PY_MICRO_VERSION 0
#define Py_GIL_DISABLED  1
#define SPINDLE_PYTHON   1
#define PYTHON_API_VERSION 1013

typedef int64_t Py_ssize_t;

#if defined(_WIN32) || defined(__CYGWIN__)
#define SPINDLE_EXPORT __declspec(dllexport)
#else
#define SPINDLE_EXPORT __attribute__((visibility("default")))
#endif

/* Forward declarations */
struct _typeobject;

/* PEP 703 Free-Threaded PyObject Header (40 bytes, matches runtime/mem.taut bit-for-bit) */
typedef struct _object {
    uint64_t            ob_tid;        /* +0  : owning OS thread ID (0 = immortal / merged) */
    uint32_t            ob_ref_local;  /* +8  : non-atomic owner-thread refcount */
    uint32_t            ob_mutex;      /* +12 : per-object critical-section lock */
    int64_t             ob_ref_shared; /* +16 : atomic shared refcount ((count << 2) | flags) */
    struct _typeobject *ob_type;       /* +24 : type descriptor */
    uint64_t            ob_meta;       /* +32 : kind + gc flags */
} PyObject;

#define PyObject_HEAD        PyObject ob_base;
#define PyObject_HEAD_INIT(t) { 0, 1, 0, 0, (t), 0 },

typedef struct {
    PyObject   ob_base;
    Py_ssize_t ob_size;                /* +40 : variable length element/byte count */
} PyVarObject;

#define PyObject_VAR_HEAD    PyVarObject ob_base;
#define PyVarObject_HEAD_INIT(t, sz) { { 0, 1, 0, 0, (t), 0 }, (sz) },

#define Py_TYPE(ob)          (((PyObject *)(ob))->ob_type)
#define Py_SIZE(ob)          (((PyVarObject *)(ob))->ob_size)

typedef struct _typeobject {
    PyVarObject ob_base;
    const char *tp_name;               /* +48 */
    Py_ssize_t  tp_basicsize;          /* +56 */
    Py_ssize_t  tp_itemsize;           /* +64 */
    uint64_t    tp_flags;              /* +72 */
} PyTypeObject;

/* Method table & calling flags */
typedef PyObject *(*PyCFunction)(PyObject *, PyObject *);

#define METH_VARARGS  0x0001
#define METH_KEYWORDS 0x0002
#define METH_NOARGS   0x0004
#define METH_O        0x0008

typedef struct PyMethodDef {
    const char *ml_name;               /* +0  */
    PyCFunction ml_meth;               /* +8  */
    int         ml_flags;              /* +16 */
    const char *ml_doc;                /* +24 */
} PyMethodDef;

typedef struct PyModuleDef_Base {
    PyObject   ob_base;                /* +0..39 */
    PyObject *(*m_init)(void);         /* +40 */
    Py_ssize_t m_index;                /* +48 */
    PyObject  *m_copy;                 /* +56 */
} PyModuleDef_Base;

#define PyModuleDef_HEAD_INIT { { 0, 1, 0, 0, NULL, 0 }, NULL, 0, NULL }

typedef struct PyModuleDef {
    PyModuleDef_Base m_base;           /* +0..63 */
    const char      *m_name;           /* +64 */
    const char      *m_doc;            /* +72 */
    Py_ssize_t       m_size;           /* +80 */
    PyMethodDef     *m_methods;        /* +88 */
    void            *m_slots;          /* +96 */
    void            *m_traverse;       /* +104 */
    void            *m_clear;          /* +112 */
    void            *m_free;           /* +120 */
} PyModuleDef;

/* PEP 3118 Buffer Protocol */
#define PyBUF_SIMPLE         0
#define PyBUF_WRITABLE       0x0001
#define PyBUF_FORMAT         0x0004
#define PyBUF_ND             0x0008
#define PyBUF_STRIDES        (0x0010 | PyBUF_ND)
#define PyBUF_C_CONTIGUOUS   (0x0020 | PyBUF_STRIDES)
#define PyBUF_F_CONTIGUOUS   (0x0040 | PyBUF_STRIDES)
#define PyBUF_ANY_CONTIGUOUS (0x0080 | PyBUF_STRIDES)
#define PyBUF_INDIRECT       (0x0100 | PyBUF_STRIDES)
#define PyBUF_CONTIG         (PyBUF_ND | PyBUF_WRITABLE)
#define PyBUF_CONTIG_RO      (PyBUF_ND)
#define PyBUF_FULL           (PyBUF_INDIRECT | PyBUF_WRITABLE | PyBUF_FORMAT)
#define PyBUF_FULL_RO        (PyBUF_INDIRECT | PyBUF_FORMAT)

typedef struct bufferinfo {
    void       *buf;                   /* +0  */
    PyObject   *obj;                   /* +8  */
    Py_ssize_t  len;                   /* +16 */
    Py_ssize_t  itemsize;              /* +24 */
    int         readonly;              /* +32 */
    int         ndim;                  /* +36 */
    char       *format;                /* +40 */
    Py_ssize_t *shape;                 /* +48 */
    Py_ssize_t *strides;               /* +56 */
    Py_ssize_t *suboffsets;            /* +64 */
    void       *internal;              /* +72 */
} Py_buffer;

/* Standard Exception IDs (passed as PyObject* sentinel tokens to PyErr_SetString) */
#define PyExc_Exception         ((PyObject *)(uintptr_t)1)
#define PyExc_TypeError         ((PyObject *)(uintptr_t)2)
#define PyExc_ValueError        ((PyObject *)(uintptr_t)3)
#define PyExc_KeyError          ((PyObject *)(uintptr_t)4)
#define PyExc_IndexError        ((PyObject *)(uintptr_t)5)
#define PyExc_AttributeError    ((PyObject *)(uintptr_t)6)
#define PyExc_ZeroDivisionError ((PyObject *)(uintptr_t)7)
#define PyExc_RuntimeError      ((PyObject *)(uintptr_t)8)
#define PyExc_StopIteration     ((PyObject *)(uintptr_t)9)
#define PyExc_AssertionError    ((PyObject *)(uintptr_t)10)
#define PyExc_NameError         ((PyObject *)(uintptr_t)11)
#define PyExc_ImportError       ((PyObject *)(uintptr_t)12)
#define PyExc_NotImplementedError ((PyObject *)(uintptr_t)13)
#define PyExc_OverflowError     ((PyObject *)(uintptr_t)14)
#define PyExc_BufferError       ((PyObject *)(uintptr_t)15)
#define PyExc_MemoryError       ((PyObject *)(uintptr_t)16)
#define PyExc_OSError           ((PyObject *)(uintptr_t)17)

/* Cross-Platform Spindle C-API Dispatch Table (bound once on extension dlopen) */
typedef struct SpindleCApi {
    void        (*Py_IncRef)(PyObject *);                                    /* 0  */
    void        (*Py_DecRef)(PyObject *);                                    /* 1  */
    PyObject   *(*PyLong_FromLong)(int64_t);                                 /* 2  */
    int64_t     (*PyLong_AsLong)(PyObject *);                                /* 3  */
    PyObject   *(*PyFloat_FromDouble)(double);                               /* 4  */
    double      (*PyFloat_AsDouble)(PyObject *);                             /* 5  */
    PyObject   *(*PyBool_FromLong)(int64_t);                                 /* 6  */
    PyObject   *(*Py_GetNone)(void);                                         /* 7  */
    PyObject   *(*Py_GetTrue)(void);                                         /* 8  */
    PyObject   *(*Py_GetFalse)(void);                                        /* 9  */
    PyObject   *(*PyUnicode_FromString)(const char *);                       /* 10 */
    const char *(*PyUnicode_AsUTF8)(PyObject *);                             /* 11 */
    PyObject   *(*PyBytes_FromStringAndSize)(const char *, Py_ssize_t);      /* 12 */
    char       *(*PyBytes_AsString)(PyObject *);                             /* 13 */
    Py_ssize_t  (*PyBytes_Size)(PyObject *);                                 /* 14 */
    PyObject   *(*PyList_New)(Py_ssize_t);                                   /* 15 */
    Py_ssize_t  (*PyList_Size)(PyObject *);                                  /* 16 */
    PyObject   *(*PyList_GetItem)(PyObject *, Py_ssize_t);                   /* 17 */
    int64_t     (*PyList_SetItem)(PyObject *, Py_ssize_t, PyObject *);       /* 18 */
    int64_t     (*PyList_Append)(PyObject *, PyObject *);                    /* 19 */
    PyObject   *(*PyTuple_New)(Py_ssize_t);                                  /* 20 */
    Py_ssize_t  (*PyTuple_Size)(PyObject *);                                 /* 21 */
    PyObject   *(*PyTuple_GetItem)(PyObject *, Py_ssize_t);                  /* 22 */
    int64_t     (*PyTuple_SetItem)(PyObject *, Py_ssize_t, PyObject *);      /* 23 */
    PyObject   *(*PyDict_New)(void);                                         /* 24 */
    int64_t     (*PyDict_SetItemString)(PyObject *, const char *, PyObject *); /* 25 */
    PyObject   *(*PyDict_GetItemString)(PyObject *, const char *);           /* 26 */
    Py_ssize_t  (*PyDict_Size)(PyObject *);                                  /* 27 */
    PyObject   *(*PyModule_Create2)(PyModuleDef *, int64_t);                 /* 28 */
    int64_t     (*PyArg_ParseTupleArray)(PyObject *, const char *, void **, int64_t); /* 29 */
    int64_t     (*PyObject_GetBuffer)(PyObject *, Py_buffer *, int64_t);     /* 30 */
    void        (*PyBuffer_Release)(Py_buffer *);                            /* 31 */
    void        (*PyErr_SetString)(PyObject *, const char *);                /* 32 */
    PyObject   *(*PyErr_Occurred)(void);                                     /* 33 */
    void        (*PyErr_Clear)(void);                                        /* 34 */
    int64_t     (*PyModule_AddObject)(PyObject *, const char *, PyObject *); /* 35 */
    int64_t     (*PyModule_AddIntConstant)(PyObject *, const char *, int64_t); /* 36 */
    PyObject   *(*PyObject_CallObject)(PyObject *, PyObject *);              /* 37 */
} SpindleCApi;

static const SpindleCApi *_spindle_api = NULL;

SPINDLE_EXPORT void _spindle_bind_api(const SpindleCApi *api) {
    _spindle_api = api;
}

#define PyMODINIT_FUNC SPINDLE_EXPORT PyObject *

/* Singletons & Refcount Macros */
#define Py_None  (_spindle_api->Py_GetNone())
#define Py_True  (_spindle_api->Py_GetTrue())
#define Py_False (_spindle_api->Py_GetFalse())

static inline void Py_INCREF(PyObject *o) { if (o) _spindle_api->Py_IncRef(o); }
static inline void Py_DECREF(PyObject *o) { if (o) _spindle_api->Py_DecRef(o); }
static inline void Py_XINCREF(PyObject *o) { if (o) _spindle_api->Py_IncRef(o); }
static inline void Py_XDECREF(PyObject *o) { if (o) _spindle_api->Py_DecRef(o); }

#define Py_RETURN_NONE  do { PyObject *_r = Py_None; Py_INCREF(_r); return _r; } while (0)
#define Py_RETURN_TRUE  do { PyObject *_r = Py_True; Py_INCREF(_r); return _r; } while (0)
#define Py_RETURN_FALSE do { PyObject *_r = Py_False; Py_INCREF(_r); return _r; } while (0)

/* Numbers */
static inline PyObject *PyLong_FromLong(long v) { return _spindle_api->PyLong_FromLong((int64_t)v); }
static inline PyObject *PyLong_FromLongLong(long long v) { return _spindle_api->PyLong_FromLong((int64_t)v); }
static inline PyObject *PyLong_FromSsize_t(Py_ssize_t v) { return _spindle_api->PyLong_FromLong((int64_t)v); }
static inline long PyLong_AsLong(PyObject *o) { return (long)_spindle_api->PyLong_AsLong(o); }
static inline long long PyLong_AsLongLong(PyObject *o) { return (long long)_spindle_api->PyLong_AsLong(o); }
static inline Py_ssize_t PyLong_AsSsize_t(PyObject *o) { return (Py_ssize_t)_spindle_api->PyLong_AsLong(o); }
static inline PyObject *PyFloat_FromDouble(double v) { return _spindle_api->PyFloat_FromDouble(v); }
static inline double PyFloat_AsDouble(PyObject *o) { return _spindle_api->PyFloat_AsDouble(o); }
static inline PyObject *PyBool_FromLong(long v) { return _spindle_api->PyBool_FromLong((int64_t)v); }

/* Strings & Bytes */
static inline PyObject *PyUnicode_FromString(const char *s) { return _spindle_api->PyUnicode_FromString(s); }
static inline const char *PyUnicode_AsUTF8(PyObject *o) { return _spindle_api->PyUnicode_AsUTF8(o); }
static inline PyObject *PyBytes_FromStringAndSize(const char *s, Py_ssize_t n) { return _spindle_api->PyBytes_FromStringAndSize(s, n); }
static inline char *PyBytes_AsString(PyObject *o) { return _spindle_api->PyBytes_AsString(o); }
static inline Py_ssize_t PyBytes_Size(PyObject *o) { return _spindle_api->PyBytes_Size(o); }

/* Lists */
static inline PyObject *PyList_New(Py_ssize_t n) { return _spindle_api->PyList_New(n); }
static inline Py_ssize_t PyList_Size(PyObject *l) { return _spindle_api->PyList_Size(l); }
static inline PyObject *PyList_GetItem(PyObject *l, Py_ssize_t i) { return _spindle_api->PyList_GetItem(l, i); }
static inline int PyList_SetItem(PyObject *l, Py_ssize_t i, PyObject *v) { return (int)_spindle_api->PyList_SetItem(l, i, v); }
static inline int PyList_Append(PyObject *l, PyObject *v) { return (int)_spindle_api->PyList_Append(l, v); }

/* Tuples */
static inline PyObject *PyTuple_New(Py_ssize_t n) { return _spindle_api->PyTuple_New(n); }
static inline Py_ssize_t PyTuple_Size(PyObject *t) { return _spindle_api->PyTuple_Size(t); }
static inline PyObject *PyTuple_GetItem(PyObject *t, Py_ssize_t i) { return _spindle_api->PyTuple_GetItem(t, i); }
static inline int PyTuple_SetItem(PyObject *t, Py_ssize_t i, PyObject *v) { return (int)_spindle_api->PyTuple_SetItem(t, i, v); }

/* Dicts */
static inline PyObject *PyDict_New(void) { return _spindle_api->PyDict_New(); }
static inline int PyDict_SetItemString(PyObject *d, const char *k, PyObject *v) { return (int)_spindle_api->PyDict_SetItemString(d, k, v); }
static inline PyObject *PyDict_GetItemString(PyObject *d, const char *k) { return _spindle_api->PyDict_GetItemString(d, k); }
static inline Py_ssize_t PyDict_Size(PyObject *d) { return _spindle_api->PyDict_Size(d); }

/* Modules */
static inline PyObject *PyModule_Create2(PyModuleDef *def, int ver) { return _spindle_api->PyModule_Create2(def, (int64_t)ver); }
#define PyModule_Create(def) PyModule_Create2((def), PYTHON_API_VERSION)
static inline int PyModule_AddObject(PyObject *m, const char *n, PyObject *v) { return (int)_spindle_api->PyModule_AddObject(m, n, v); }
static inline int PyModule_AddIntConstant(PyObject *m, const char *n, long v) { return (int)_spindle_api->PyModule_AddIntConstant(m, n, (int64_t)v); }

/* PEP 3118 Buffer Protocol */
static inline int PyObject_GetBuffer(PyObject *exporter, Py_buffer *view, int flags) {
    return (int)_spindle_api->PyObject_GetBuffer(exporter, view, (int64_t)flags);
}
static inline void PyBuffer_Release(Py_buffer *view) { _spindle_api->PyBuffer_Release(view); }

/* Exceptions & Calls */
static inline void PyErr_SetString(PyObject *exc, const char *msg) { _spindle_api->PyErr_SetString(exc, msg); }
static inline PyObject *PyErr_Occurred(void) { return _spindle_api->PyErr_Occurred(); }
static inline void PyErr_Clear(void) { _spindle_api->PyErr_Clear(); }
static inline PyObject *PyObject_CallObject(PyObject *fn, PyObject *args) { return _spindle_api->PyObject_CallObject(fn, args); }

/* Portable Variadic PyArg_ParseTuple -> Pure-Taut Array Engine */
static int PyArg_ParseTuple(PyObject *args, const char *fmt, ...) {
    void *ptrs[16];
    int n = 0;
    va_list ap;
    va_start(ap, fmt);
    for (const char *p = fmt; p && *p && *p != ':' && *p != ';' && n < 16; ++p) {
        char c = *p;
        if (c == '|' || c == '$' || c == ' ') continue;
        if ((c == 'y' || c == 's' || c == 'w') && (p[1] == '*' || p[1] == '#')) {
            ptrs[n++] = va_arg(ap, void *);
            if (p[1] == '#' && n < 16) {
                ptrs[n++] = va_arg(ap, void *);
            }
            ++p;
        } else {
            ptrs[n++] = va_arg(ap, void *);
        }
    }
    va_end(ap);
    return (int)_spindle_api->PyArg_ParseTupleArray(args, fmt, ptrs, (int64_t)n);
}

#ifdef __cplusplus
}
#endif

#endif /* SPINDLE_PYTHON_H */

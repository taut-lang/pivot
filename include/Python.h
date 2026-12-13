/* include/Python.h — Spindle CPython 3.13t/3.14t Free-Threaded (`Py_GIL_DISABLED = 1`) C-API Header
 *
 * Source-compatible with standard CPython 3.13t/3.14t C extensions (PEP 703 no-GIL + PEP 3118 buffer protocol).
 * Compiles cleanly with Anvil (Pure-Taut C/C++ compiler) and host C compilers (clang/gcc/msvc)
 * across macOS ARM64, Linux x86_64, Linux AArch64, and Windows x86_64.
 *
 * Includes defensive `_spindle_api == NULL` runtime guards so a Spindle-compiled extension
 * loaded into a non-Spindle Python runtime prints a clear diagnostic and returns NULL
 * instead of dereferencing NULL / segfaulting.
 */
#ifndef SPINDLE_PYTHON_H
#define SPINDLE_PYTHON_H

#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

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
#define Py_SET_TYPE(ob, t)   (((PyObject *)(ob))->ob_type = (t))
#define Py_SIZE(ob)          (((PyVarObject *)(ob))->ob_size)

/* Method table & calling flags */
typedef PyObject *(*PyCFunction)(PyObject *, PyObject *);
typedef PyObject *(*PyCFunctionWithKeywords)(PyObject *, PyObject *, PyObject *);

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

/* Custom C Extension Type Slots (exact offsets verified against runtime/mem.taut, builtins.taut, fmt.taut, vm/call.taut) */
typedef void      (*destructor)(PyObject *);
typedef PyObject *(*reprfunc)(PyObject *);
typedef int       (*initproc)(PyObject *, PyObject *, PyObject *);
typedef PyObject *(*allocfunc)(struct _typeobject *, Py_ssize_t);
typedef PyObject *(*newfunc)(struct _typeobject *, PyObject *, PyObject *);
typedef void      (*freefunc)(void *);

#define Py_TPFLAGS_DEFAULT 0ULL

typedef struct _typeobject {
    PyVarObject  ob_base;              /* +0..47  */
    const char  *tp_name;              /* +48  */
    Py_ssize_t   tp_basicsize;         /* +56  */
    Py_ssize_t   tp_itemsize;          /* +64  */
    uint64_t     tp_flags;             /* +72  */
    destructor   tp_dealloc;           /* +80  */
    reprfunc     tp_repr;              /* +88  */
    reprfunc     tp_str;               /* +96  */
    PyMethodDef *tp_methods;           /* +104 */
    const char  *tp_doc;               /* +112 */
    initproc     tp_init;              /* +120 */
    allocfunc    tp_alloc;             /* +128 */
    newfunc      tp_new;               /* +136 */
    freefunc     tp_free;              /* +144 */
} PyTypeObject;

typedef struct PyModuleDef_Base {
    PyObject   ob_base;                /* +0..39 */
    PyObject *(*m_init)(void);         /* +40 */
    Py_ssize_t m_index;                /* +48 */
    PyObject  *m_copy;                 /* +56 */
} PyModuleDef_Base;

#define PyModuleDef_HEAD_INIT { { 0, 1, 0, 0, NULL, 0 }, NULL, 0, NULL }

typedef struct PyModuleDef_Slot {
    int   slot;                        /* +0 */
    void *value;                       /* +8 */
} PyModuleDef_Slot;

#define Py_mod_create                 1
#define Py_mod_exec                   2
#define Py_mod_multiple_interpreters  3
#define Py_mod_gil                    4

#define Py_MOD_GIL_USED               ((void *)0)
#define Py_MOD_GIL_NOT_USED           ((void *)1)

typedef void (*PyCapsule_Destructor)(PyObject *);

typedef struct PyModuleDef {
    PyModuleDef_Base m_base;           /* +0..63 */
    const char      *m_name;           /* +64 */
    const char      *m_doc;            /* +72 */
    Py_ssize_t       m_size;           /* +80 */
    PyMethodDef     *m_methods;        /* +88 */
    PyModuleDef_Slot *m_slots;         /* +96 */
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
#define PyBUF_READ           0x0100
#define PyBUF_WRITE          0x0200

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
#define PyExc_Exception           ((PyObject *)(uintptr_t)1)
#define PyExc_TypeError           ((PyObject *)(uintptr_t)2)
#define PyExc_ValueError          ((PyObject *)(uintptr_t)3)
#define PyExc_KeyError            ((PyObject *)(uintptr_t)4)
#define PyExc_IndexError          ((PyObject *)(uintptr_t)5)
#define PyExc_AttributeError      ((PyObject *)(uintptr_t)6)
#define PyExc_ZeroDivisionError   ((PyObject *)(uintptr_t)7)
#define PyExc_RuntimeError        ((PyObject *)(uintptr_t)8)
#define PyExc_StopIteration       ((PyObject *)(uintptr_t)9)
#define PyExc_AssertionError      ((PyObject *)(uintptr_t)10)
#define PyExc_NameError           ((PyObject *)(uintptr_t)11)
#define PyExc_ImportError         ((PyObject *)(uintptr_t)12)
#define PyExc_NotImplementedError ((PyObject *)(uintptr_t)13)
#define PyExc_OverflowError       ((PyObject *)(uintptr_t)14)
#define PyExc_BufferError         ((PyObject *)(uintptr_t)15)
#define PyExc_MemoryError         ((PyObject *)(uintptr_t)16)
#define PyExc_OSError             ((PyObject *)(uintptr_t)17)

/* Cross-Platform Spindle C-API Dispatch Table (bound once on extension dlopen; all int slots are int64_t for Win64 LLP64) */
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
    /* M1 Extended C-API (slots 38..50) */
    int64_t     (*PyArg_ParseTupleAndKeywordsArray)(PyObject *, PyObject *, const char *, char **, void **, int64_t); /* 38 */
    PyObject   *(*PyObject_GetAttrString)(PyObject *, const char *);         /* 39 */
    int64_t     (*PyObject_SetAttrString)(PyObject *, const char *, PyObject *); /* 40 */
    void       *(*PyMem_Malloc)(size_t);                                     /* 41 */
    void       *(*PyMem_Calloc)(size_t, size_t);                             /* 42 */
    void       *(*PyMem_Realloc)(void *, size_t);                            /* 43 */
    void        (*PyMem_Free)(void *);                                       /* 44 */
    Py_ssize_t  (*PySequence_Length)(PyObject *);                            /* 45 */
    PyObject   *(*PySequence_GetItem)(PyObject *, Py_ssize_t);               /* 46 */
    int64_t     (*PyType_Ready)(PyTypeObject *);                             /* 47 */
    PyObject   *(*PyType_GenericAlloc)(PyTypeObject *, Py_ssize_t);          /* 48 */
    void        (*PyObject_Del)(void *);                                     /* 49 */
    int64_t     (*PyModule_AddType)(PyObject *, PyTypeObject *);             /* 50 */
    /* M2 Extended PEP 3118 C-API (slots 51..54) */
    int64_t     (*PyObject_CheckBuffer)(PyObject *);                         /* 51 */
    PyObject   *(*PyMemoryView_FromMemory)(char *, Py_ssize_t, int64_t);     /* 52 */
    PyObject   *(*Spindle_FloatFromBits)(int64_t);                           /* 53 */
    int64_t     (*Spindle_FloatAsBits)(PyObject *);                          /* 54 */
    /* M3 PEP 489/703 Multi-Phase Init & PyCapsule C-API (slots 55..59) */
    PyObject   *(*PyModuleDef_Init)(PyModuleDef *);                          /* 55 */
    int64_t     (*PyUnstable_Module_SetGIL)(PyObject *, void *);             /* 56 */
    PyObject   *(*PyCapsule_New)(void *, const char *, PyCapsule_Destructor);/* 57 */
    void       *(*PyCapsule_GetPointer)(PyObject *, const char *);           /* 58 */
    int64_t     (*PyCapsule_SetName)(PyObject *, const char *);              /* 59 */
} SpindleCApi;

static const SpindleCApi *_spindle_api = NULL;

SPINDLE_EXPORT void _spindle_bind_api(const SpindleCApi *api) {
    _spindle_api = api;
}

static int _spindle_check_api(void) {
    if (!_spindle_api) {
        fprintf(stderr,
                "ImportError: Spindle C extension loaded under non-Spindle Python runtime; "
                "run with `spindle` or recompile against CPython headers\n");
        fflush(stderr);
        return 0;
    }
    return 1;
}

#define PyMODINIT_FUNC SPINDLE_EXPORT PyObject *

/* Singletons & Refcount Macros */
#define Py_None  (_spindle_check_api() ? _spindle_api->Py_GetNone() : NULL)
#define Py_True  (_spindle_check_api() ? _spindle_api->Py_GetTrue() : NULL)
#define Py_False (_spindle_check_api() ? _spindle_api->Py_GetFalse() : NULL)

static inline void Py_INCREF(PyObject *o) { if (o && _spindle_check_api()) _spindle_api->Py_IncRef(o); }
static inline void Py_DECREF(PyObject *o) { if (o && _spindle_check_api()) _spindle_api->Py_DecRef(o); }
static inline void Py_XINCREF(PyObject *o) { if (o && _spindle_check_api()) _spindle_api->Py_IncRef(o); }
static inline void Py_XDECREF(PyObject *o) { if (o && _spindle_check_api()) _spindle_api->Py_DecRef(o); }

#define Py_RETURN_NONE  do { PyObject *_r = Py_None; Py_INCREF(_r); return _r; } while (0)
#define Py_RETURN_TRUE  do { PyObject *_r = Py_True; Py_INCREF(_r); return _r; } while (0)
#define Py_RETURN_FALSE do { PyObject *_r = Py_False; Py_INCREF(_r); return _r; } while (0)

/* Numbers */
static inline PyObject *PyLong_FromLong(long v) { return _spindle_check_api() ? _spindle_api->PyLong_FromLong((int64_t)v) : NULL; }
static inline PyObject *PyLong_FromLongLong(long long v) { return _spindle_check_api() ? _spindle_api->PyLong_FromLong((int64_t)v) : NULL; }
static inline PyObject *PyLong_FromSsize_t(Py_ssize_t v) { return _spindle_check_api() ? _spindle_api->PyLong_FromLong((int64_t)v) : NULL; }
static inline long PyLong_AsLong(PyObject *o) { return _spindle_check_api() ? (long)_spindle_api->PyLong_AsLong(o) : -1; }
static inline long long PyLong_AsLongLong(PyObject *o) { return _spindle_check_api() ? (long long)_spindle_api->PyLong_AsLong(o) : -1; }
static inline Py_ssize_t PyLong_AsSsize_t(PyObject *o) { return _spindle_check_api() ? (Py_ssize_t)_spindle_api->PyLong_AsLong(o) : -1; }
static inline PyObject *PyFloat_FromDouble(double v) { return _spindle_check_api() ? _spindle_api->PyFloat_FromDouble(v) : NULL; }
static inline double PyFloat_AsDouble(PyObject *o) { return _spindle_check_api() ? _spindle_api->PyFloat_AsDouble(o) : -1.0; }
static inline PyObject *PyBool_FromLong(long v) { return _spindle_check_api() ? _spindle_api->PyBool_FromLong((int64_t)v) : NULL; }

/* Strings & Bytes */
static inline PyObject *PyUnicode_FromString(const char *s) { return _spindle_check_api() ? _spindle_api->PyUnicode_FromString(s) : NULL; }
static inline const char *PyUnicode_AsUTF8(PyObject *o) { return _spindle_check_api() ? _spindle_api->PyUnicode_AsUTF8(o) : NULL; }
static inline PyObject *PyBytes_FromStringAndSize(const char *s, Py_ssize_t n) { return _spindle_check_api() ? _spindle_api->PyBytes_FromStringAndSize(s, n) : NULL; }
static inline char *PyBytes_AsString(PyObject *o) { return _spindle_check_api() ? _spindle_api->PyBytes_AsString(o) : NULL; }
static inline Py_ssize_t PyBytes_Size(PyObject *o) { return _spindle_check_api() ? _spindle_api->PyBytes_Size(o) : -1; }

/* Lists */
static inline PyObject *PyList_New(Py_ssize_t n) { return _spindle_check_api() ? _spindle_api->PyList_New(n) : NULL; }
static inline Py_ssize_t PyList_Size(PyObject *l) { return _spindle_check_api() ? _spindle_api->PyList_Size(l) : -1; }
static inline PyObject *PyList_GetItem(PyObject *l, Py_ssize_t i) { return _spindle_check_api() ? _spindle_api->PyList_GetItem(l, i) : NULL; }
static inline int PyList_SetItem(PyObject *l, Py_ssize_t i, PyObject *v) { return _spindle_check_api() ? (int)_spindle_api->PyList_SetItem(l, i, v) : -1; }
static inline int PyList_Append(PyObject *l, PyObject *v) { return _spindle_check_api() ? (int)_spindle_api->PyList_Append(l, v) : -1; }

/* Tuples */
static inline PyObject *PyTuple_New(Py_ssize_t n) { return _spindle_check_api() ? _spindle_api->PyTuple_New(n) : NULL; }
static inline Py_ssize_t PyTuple_Size(PyObject *t) { return _spindle_check_api() ? _spindle_api->PyTuple_Size(t) : -1; }
static inline PyObject *PyTuple_GetItem(PyObject *t, Py_ssize_t i) { return _spindle_check_api() ? _spindle_api->PyTuple_GetItem(t, i) : NULL; }
static inline int PyTuple_SetItem(PyObject *t, Py_ssize_t i, PyObject *v) { return _spindle_check_api() ? (int)_spindle_api->PyTuple_SetItem(t, i, v) : -1; }

/* Dicts */
static inline PyObject *PyDict_New(void) { return _spindle_check_api() ? _spindle_api->PyDict_New() : NULL; }
static inline int PyDict_SetItemString(PyObject *d, const char *k, PyObject *v) { return _spindle_check_api() ? (int)_spindle_api->PyDict_SetItemString(d, k, v) : -1; }
static inline PyObject *PyDict_GetItemString(PyObject *d, const char *k) { return _spindle_check_api() ? _spindle_api->PyDict_GetItemString(d, k) : NULL; }
static inline Py_ssize_t PyDict_Size(PyObject *d) { return _spindle_check_api() ? _spindle_api->PyDict_Size(d) : -1; }

/* Attributes & Sequences */
static inline PyObject *PyObject_GetAttrString(PyObject *o, const char *name) {
    return _spindle_check_api() ? _spindle_api->PyObject_GetAttrString(o, name) : NULL;
}
static inline int PyObject_SetAttrString(PyObject *o, const char *name, PyObject *v) {
    return _spindle_check_api() ? (int)_spindle_api->PyObject_SetAttrString(o, name, v) : -1;
}
static inline Py_ssize_t PySequence_Length(PyObject *o) {
    return _spindle_check_api() ? _spindle_api->PySequence_Length(o) : -1;
}
static inline Py_ssize_t PySequence_Size(PyObject *o) {
    return PySequence_Length(o);
}
static inline PyObject *PySequence_GetItem(PyObject *o, Py_ssize_t i) {
    return _spindle_check_api() ? _spindle_api->PySequence_GetItem(o, i) : NULL;
}

/* Memory Allocators (PyMem_*) */
static inline void *PyMem_Malloc(size_t n) { return _spindle_check_api() ? _spindle_api->PyMem_Malloc(n) : NULL; }
static inline void *PyMem_Calloc(size_t nelem, size_t elsize) { return _spindle_check_api() ? _spindle_api->PyMem_Calloc(nelem, elsize) : NULL; }
static inline void *PyMem_Realloc(void *p, size_t n) { return _spindle_check_api() ? _spindle_api->PyMem_Realloc(p, n) : NULL; }
static inline void  PyMem_Free(void *p) { if (p && _spindle_check_api()) _spindle_api->PyMem_Free(p); }
#define PyMem_RawMalloc  PyMem_Malloc
#define PyMem_RawCalloc  PyMem_Calloc
#define PyMem_RawRealloc PyMem_Realloc
#define PyMem_RawFree    PyMem_Free
#define PyObject_Malloc  PyMem_Malloc
#define PyObject_Free    PyMem_Free

/* Custom C Extension Types */
static inline int PyType_Ready(PyTypeObject *type) {
    return _spindle_check_api() ? (int)_spindle_api->PyType_Ready(type) : -1;
}
static inline PyObject *PyType_GenericAlloc(PyTypeObject *type, Py_ssize_t nitems) {
    return _spindle_check_api() ? _spindle_api->PyType_GenericAlloc(type, nitems) : NULL;
}
static inline void PyObject_Del(void *op) {
    if (op && _spindle_check_api()) _spindle_api->PyObject_Del(op);
}
#define PyObject_New(type, typeobj) ((type *)PyType_GenericAlloc((typeobj), 0))

/* Modules */
static inline PyObject *PyModule_Create2(PyModuleDef *def, int ver) {
    return _spindle_check_api() ? _spindle_api->PyModule_Create2(def, (int64_t)ver) : NULL;
}
#define PyModule_Create(def) PyModule_Create2((def), PYTHON_API_VERSION)
static inline int PyModule_AddObject(PyObject *m, const char *n, PyObject *v) {
    return _spindle_check_api() ? (int)_spindle_api->PyModule_AddObject(m, n, v) : -1;
}
static inline int PyModule_AddType(PyObject *m, PyTypeObject *type) {
    return _spindle_check_api() ? (int)_spindle_api->PyModule_AddType(m, type) : -1;
}
static inline int PyModule_AddIntConstant(PyObject *m, const char *n, long v) {
    return _spindle_check_api() ? (int)_spindle_api->PyModule_AddIntConstant(m, n, (int64_t)v) : -1;
}
static inline PyObject *PyModuleDef_Init(PyModuleDef *def) {
    return _spindle_check_api() ? _spindle_api->PyModuleDef_Init(def) : NULL;
}
static inline int PyUnstable_Module_SetGIL(PyObject *m, void *gil) {
    return _spindle_check_api() ? (int)_spindle_api->PyUnstable_Module_SetGIL(m, gil) : -1;
}

/* PyCapsule (used by DLPack v1.0 & C-extension pointer exchange) */
static inline PyObject *PyCapsule_New(void *ptr, const char *name, PyCapsule_Destructor dtor) {
    return _spindle_check_api() ? _spindle_api->PyCapsule_New(ptr, name, dtor) : NULL;
}
static inline void *PyCapsule_GetPointer(PyObject *cap, const char *name) {
    return _spindle_check_api() ? _spindle_api->PyCapsule_GetPointer(cap, name) : NULL;
}
static inline int PyCapsule_SetName(PyObject *cap, const char *name) {
    return _spindle_check_api() ? (int)_spindle_api->PyCapsule_SetName(cap, name) : -1;
}

/* PEP 3118 Buffer Protocol */
static inline int PyObject_GetBuffer(PyObject *exporter, Py_buffer *view, int flags) {
    return _spindle_check_api() ? (int)_spindle_api->PyObject_GetBuffer(exporter, view, (int64_t)flags) : -1;
}
static inline void PyBuffer_Release(Py_buffer *view) { if (_spindle_check_api()) _spindle_api->PyBuffer_Release(view); }
static inline int PyObject_CheckBuffer(PyObject *obj) {
    return _spindle_check_api() ? (int)_spindle_api->PyObject_CheckBuffer(obj) : 0;
}
static inline PyObject *PyMemoryView_FromMemory(char *mem, Py_ssize_t size, int flags) {
    return _spindle_check_api() ? _spindle_api->PyMemoryView_FromMemory(mem, size, (int64_t)flags) : NULL;
}

/* Exceptions & Calls */
static inline void PyErr_SetString(PyObject *exc, const char *msg) { if (_spindle_check_api()) _spindle_api->PyErr_SetString(exc, msg); }
static inline PyObject *PyErr_Occurred(void) { return _spindle_check_api() ? _spindle_api->PyErr_Occurred() : NULL; }
static inline void PyErr_Clear(void) { if (_spindle_check_api()) _spindle_api->PyErr_Clear(); }
static inline PyObject *PyObject_CallObject(PyObject *fn, PyObject *args) {
    return _spindle_check_api() ? _spindle_api->PyObject_CallObject(fn, args) : NULL;
}

/* Portable Variadic PyArg_ParseTuple & PyArg_ParseTupleAndKeywords -> Pure-Taut Array Engine */
static int PyArg_ParseTuple(PyObject *args, const char *fmt, ...) {
    if (!_spindle_check_api()) return 0;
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

static int PyArg_ParseTupleAndKeywords(PyObject *args, PyObject *kwds, const char *fmt, char *kwlist[], ...) {
    if (!_spindle_check_api()) return 0;
    void *ptrs[16];
    int n = 0;
    va_list ap;
    va_start(ap, kwlist);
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
    return (int)_spindle_api->PyArg_ParseTupleAndKeywordsArray(args, kwds, fmt, kwlist, ptrs, (int64_t)n);
}

#ifdef __cplusplus
}
#endif

#endif /* SPINDLE_PYTHON_H */

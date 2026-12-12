/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 */

#ifndef TA_FORMAT_V0_H
#define TA_FORMAT_V0_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Tantalum (ta) Binary Artifact & Export Block Contract — Draft v0
 * Normative reference: spec/01-artifact-format-v0.md
 * Target base triplet: linux-x86_64-v1
 * Wire byte order: strictly little-endian, fixed-width integers, zero reserved.
 * ============================================================================ */

#define TA_FORMAT_VERSION_V1 1u
#define TA_EXPORT_FORMAT_VERSION 5u
#define TA_ERRORS_FORMAT_VERSION 2u /* .ta.errors: entries name their declaring module */

/* 4-byte section/file magics */
#define TA_MAGIC_LEN 4u
#define TA_MAGIC_MANIFEST "TAMN"
#define TA_MAGIC_EXPORT   "TAEX"
#define TA_MAGIC_BINDINGS "TABD"
#define TA_MAGIC_IMPORTS  "TAIM"
#define TA_MAGIC_ERRORS   "TAER"
#define TA_MAGIC_SIG      "TASG"
#define TA_MAGIC_PUBKEY   "TAKY" /* .takey */
#define TA_MAGIC_SECKEY   "TASK" /* .tasec (never allowed in .tapkg) */
#define TA_MAGIC_TRUST    "TATR" /* .tatrust */
#define TA_MAGIC_PKGMN    "TAPM" /* pkg.manifest inside .tapkg */
#define TA_MAGIC_OBJ      "TAOB" /* .ta.obj inside .taobj / .talib */

#define TA_SEC_OBJ        ".ta.obj"
#define TA_COMPILER_ID_SIZE 32u

/* Private SysV handoff from the static executable bootstrap.
 * (arg_views, argc, &u32_payload) -> u32 tag; 0 = exit code, 1 = error ID. */
#define TA_EXE_ENTRY_V0     "__ta_exe_entry_v0"
#define TA_EXE_ERROR_STATUS 0x10u

/* Standard ELF64 section names */
#define TA_SEC_MANIFEST     ".ta.manifest"
#define TA_SEC_EXPORT_PFX   ".ta.export."
#define TA_SEC_BINDINGS     ".ta.bindings"
#define TA_SEC_IMPORTS      ".ta.imports"
#define TA_SEC_IMPORT_SLOTS ".ta.import_slots"
#define TA_SEC_META         ".ta.meta"
#define TA_SEC_ERRORS       ".ta.errors"
#define TA_SEC_ERROR_SLOTS  ".ta.error_slots"
#define TA_SEC_RT_HOOKS     ".ta.rt_hooks"
#define TA_SEC_SIG          ".ta.sig"
#define TA_SEC_DOC          ".ta.doc"
#define TA_SEC_HINTS        ".ta.hints"
/* ET_REL only: canonical TAEX contract of one export block, named
 * ".ta.contract.<module>:<block>"; hashed into payload_hash, stripped from .tadyn. */
#define TA_SEC_CONTRACT_PFX ".ta.contract."

/* .ta.import_slots, .ta.error_slots and .ta.rt_hooks of a .tadyn each start on a page boundary
 * and span whole pages, so the loader can seal them read-only (RELRO) before activation. */
#define TA_RELRO_PAGE_SIZE 4096u

/* Domain separation prefixes (include trailing NUL byte in hash/signature input) */
#define TA_DOMAIN_PAYLOAD_V1     "tantalum-payload-v1"
#define TA_DOMAIN_PAYLOAD_V1_LEN 20u /* includes '\0' */

#define TA_DOMAIN_SIG_V1     "tantalum-artifact-sig-v1"
#define TA_DOMAIN_SIG_V1_LEN 25u /* includes '\0' */

#define TA_DOMAIN_TRUST_V1     "tantalum-trust-v1"
#define TA_DOMAIN_TRUST_V1_LEN 18u /* includes '\0' */

#define TA_DOMAIN_PKG_V1     "tantalum-pkg-v1"
#define TA_DOMAIN_PKG_V1_LEN 16u /* includes '\0' */

/* Cryptographic primitive sizes */
#define TA_HASH_SIZE   32u /* SHA-256 */
#define TA_PUBKEY_SIZE 32u /* Ed25519 public key */
#define TA_SECKEY_SIZE 64u /* Ed25519 expanded secret key (libsodium format) */
#define TA_SIG_SIZE    64u /* Ed25519 detached signature */

/* Fixed-width canonical ASCII identifier field sizes (zero-padded, no central ID registry) */
#define TA_TRIPLET_SIZE     32u
#define TA_ABI_PROFILE_SIZE 16u
#define TA_CC_SIZE          16u

/* Standard canonical names (users may freely define custom ASCII names) */
#define TA_TRIPLET_LINUX_X86_64_V1 "linux-x86_64-v1"
#define TA_ABI_PROFILE_NATIVE      "native" /* forbidden for public export blocks */
#define TA_ABI_PROFILE_STD         "std"
#define TA_ABI_PROFILE_C           "C"
#define TA_CC_SYSV_AMD64           "sysv_amd64"

/* ManifestHeader.flags */
typedef enum ta_manifest_flags_e {
    TA_MANIFEST_FLAG_HAS_INIT      = 1u << 0,
    TA_MANIFEST_FLAG_HAS_FINI      = 1u << 1,
    TA_MANIFEST_FLAG_HAS_TLS       = 1u << 2,
    TA_MANIFEST_FLAG_VERIFIED_MODE = 1u << 3,
    TA_MANIFEST_FLAGS_KNOWN_MASK   = 0x000Fu
} ta_manifest_flags_t;

/* Built-in TypeId values (0..63); user TypeDef[i] has TypeId = 64 + i */
typedef enum ta_builtin_type_id_e {
    TA_TYPE_UNIT    = 0u,
    TA_TYPE_BOOL    = 1u,
    TA_TYPE_I8      = 2u,
    TA_TYPE_U8      = 3u,
    TA_TYPE_I16     = 4u,
    TA_TYPE_U16     = 5u,
    TA_TYPE_I32     = 6u,
    TA_TYPE_U32     = 7u,
    TA_TYPE_I64     = 8u,
    TA_TYPE_U64     = 9u,
    TA_TYPE_F32     = 10u,
    TA_TYPE_F64     = 11u,
    TA_TYPE_USIZE   = 12u,
    TA_TYPE_ISIZE   = 13u,
    TA_TYPE_POINTER = 14u,
    TA_TYPE_ERROR   = 15u,
    TA_TYPE_I128    = 16u,
    TA_TYPE_U128    = 17u,
    TA_TYPE_C8      = 18u,
    TA_TYPE_C16     = 19u,
    TA_TYPE_C32     = 20u,
    TA_TYPE_BUILTIN_MAX_DEFINED = 20u,
    TA_TYPE_USER_BASE = 64u
} ta_builtin_type_id_t;

/* TypeDef.kind */
typedef enum ta_type_kind_e {
    TA_TYPE_KIND_CLASS         = 1u,
    TA_TYPE_KIND_OPAQUE        = 2u,
    TA_TYPE_KIND_TUPLE         = 3u,
    TA_TYPE_KIND_UNION         = 4u,
    TA_TYPE_KIND_VARIANT       = 5u,
    TA_TYPE_KIND_VIEW          = 6u,
    TA_TYPE_KIND_REF           = 7u,
    TA_TYPE_KIND_UNIQUE        = 8u,
    TA_TYPE_KIND_SHARED        = 9u,
    TA_TYPE_KIND_RUNTIME_IFACE = 10u,
    TA_TYPE_KIND_EXTERNAL_TYPE = 11u,
    TA_TYPE_KIND_ARRAY         = 12u,
    TA_TYPE_KIND_FN_PTR        = 13u,
    TA_TYPE_KIND_ENUM          = 14u,
    TA_TYPE_KIND_FLAGS         = 15u  /* flags(E): a set of the bits of `enum flags` E */
} ta_type_kind_t;

/* ENUM TypeDef flags */
#define TA_ENUM_FLAG_FLAGS 1u /* `enum flags`: variants are bit masks */

/* ConstDef kinds: values of class field defaults (TAEX v3) and of exported constants (v5) */
typedef enum ta_const_kind_e {
    TA_CONST_INT   = 1u, /* bits : u64; bool, integer, enum, null pointer or no-error value */
    TA_CONST_FLOAT = 2u, /* bits : u64 of an IEEE-754 binary64 value */
    TA_CONST_BYTES = 3u, /* len : u32 + bytes, zero-padded to 4; a view(u8) string */
    TA_CONST_AGG   = 4u  /* count : u32 + (name_str, const_ref)[]; class, tuple or array initializer */
} ta_const_kind_t;

/* runtime I ownership kind */
typedef enum ta_runtime_iface_ownership_e {
    TA_OWN_BORROW     = 0u,
    TA_OWN_UNIQUE     = 1u,
    TA_OWN_SHARED     = 2u,
    TA_OWN_MUT_BORROW = 3u
} ta_runtime_iface_ownership_t;

/* Parameter / receiver pass mode */
typedef enum ta_pass_mode_e {
    TA_PASS_VALUE     = 0u, /* immutable local value (a : T) */
    TA_PASS_MUT_VALUE = 1u, /* mutable local value (a : mut T) */
    TA_PASS_MOVE       = 2u, /* ownership transfer (a : move T) */
    TA_PASS_COPY       = 3u  /* explicit copy (a : copy T) */
} ta_pass_mode_t;

/* FnDef.flags */
typedef enum ta_fn_flags_e {
    TA_FN_FLAG_PURE            = 1u << 0,
    TA_FN_FLAG_UNSAFE_BOUNDARY = 1u << 1,
    TA_FN_FLAG_DROP_HAS_ERROR  = 1u << 2,
    TA_FN_FLAG_METHOD          = 1u << 3, /* `Class.method`: params[0] is the receiver (CLASS) */
    TA_FN_FLAGS_KNOWN_MASK     = 0x000Fu
} ta_fn_flags_t;

/* ImportLib.policy_kind */
typedef enum ta_import_policy_e {
    TA_POLICY_ANY_COMPATIBLE     = 0u,
    TA_POLICY_PUBLISHER_ONLY     = 1u,
    TA_POLICY_EXACT_PAYLOAD_HASH = 2u
} ta_import_policy_t;

/* ErrorKeyEntry.kind */
typedef enum ta_error_key_kind_e {
    TA_ERR_OWN_EXPORT    = 0u,
    TA_ERR_IMPORTED_API  = 1u,
    TA_ERR_INTERNAL_FILE = 2u
} ta_error_key_kind_t;

/* SigEntry.alg & SigEntry.role */
typedef enum ta_sig_alg_e {
    TA_SIG_ALG_ED25519 = 1u
} ta_sig_alg_t;

typedef enum ta_sig_role_e {
    TA_SIG_ROLE_PUBLISHER           = 1u,
    TA_SIG_ROLE_BUILDER_ATTESTATION = 2u
} ta_sig_role_t;

/* .tatrust grant role bitmask, scope kind, and revocation target kind */
typedef enum ta_trust_role_mask_e {
    TA_TRUST_ROLE_PUBLISHER           = 1u << 0,
    TA_TRUST_ROLE_BUILDER_ATTESTATION = 1u << 1,
    TA_TRUST_ROLE_DELEGATOR           = 1u << 2,
    TA_TRUST_ROLES_KNOWN_MASK         = 0x07u
} ta_trust_role_mask_t;

typedef enum ta_trust_scope_kind_e {
    TA_TRUST_SCOPE_EXACT  = 1u,
    TA_TRUST_SCOPE_PREFIX = 2u
} ta_trust_scope_kind_t;

typedef enum ta_trust_revoke_kind_e {
    TA_TRUST_REVOKE_KEY_ID       = 1u,
    TA_TRUST_REVOKE_PAYLOAD_HASH = 2u
} ta_trust_revoke_kind_t;

/* .tapkg file roles (strictly 3-letter directories) */
typedef enum ta_pkg_file_role_e {
    TA_PKG_ROLE_CFG = 1u, /* cfg/ (TAVL configs) */
    TA_PKG_ROLE_SRC = 2u, /* src/ (.ta sources) */
    TA_PKG_ROLE_EXP = 3u, /* exp/ (.taexp contracts) */
    TA_PKG_ROLE_DOC = 4u, /* doc/ (.tah headers & docs) */
    TA_PKG_ROLE_LIB = 5u, /* lib/ (.talib, .tadyn) */
    TA_PKG_ROLE_BIN = 6u, /* bin/ (taexe executables) */
    TA_PKG_ROLE_DBG = 7u, /* dbg/ (.tadbg debug info) */
    TA_PKG_ROLE_KEY = 8u  /* key/ (.takey, .tatrust) */
} ta_pkg_file_role_t;

/* .ta.obj ("TAOB") object kind */
typedef enum ta_obj_kind_e {
    TA_OBJ_KIND_TAOBJ = 1u, /* compiler output object (.taobj) */
    TA_OBJ_KIND_TALIB = 2u  /* sealed smart static library (.talib) */
} ta_obj_kind_t;

/* Exact canonical wire sizes (in bytes, little-endian, no tail padding) */
enum {
    TA_WIRE_MANIFEST_HEADER_SIZE = 92u,
    TA_WIRE_EXPORT_ENTRY_SIZE    = 92u,
    TA_WIRE_EXPORT_HEADER_SIZE   = 104u,
    TA_WIRE_VALUE_DEF_SIZE       = 8u,
    TA_WIRE_DEP_API_REF_SIZE     = 36u,
    TA_WIRE_PUB_ERROR_DEF_SIZE   = 4u,
    TA_WIRE_BINDING_HEADER_SIZE  = 16u,
    TA_WIRE_FN_BINDING_SIZE      = 24u,
    TA_WIRE_META_BINDING_SIZE    = 16u,
    TA_WIRE_IMPORT_HEADER_SIZE   = 24u,
    TA_WIRE_IMPORT_LIB_SIZE      = 64u,
    TA_WIRE_IMPORT_SYM_SIZE      = 12u,
    TA_WIRE_ERROR_HEADER_SIZE    = 16u,
    TA_WIRE_ERROR_KEY_ENTRY_SIZE = 20u,
    TA_WIRE_SIG_HEADER_SIZE      = 40u,
    TA_WIRE_SIG_ENTRY_SIZE       = 108u,
    TA_WIRE_PUBKEY_FILE_SIZE     = 40u,  /* "TAKY" + u16 ver + u8 alg + u8 res + pk[32] */
    TA_WIRE_SECKEY_FILE_SIZE     = 104u, /* "TASK" + u16 ver + u8 alg + u8 res + pk[32] + sk[64] */
    TA_WIRE_TRUST_HEADER_SIZE    = 76u,
    TA_WIRE_TRUST_GRANT_SIZE     = 48u,
    TA_WIRE_TRUST_REVOKE_SIZE    = 40u,
    TA_WIRE_TRUST_SIG_TAIL_SIZE  = 68u,
    TA_WIRE_PKG_HEADER_SIZE      = 32u,
    TA_WIRE_PKG_FILE_ENTRY_SIZE  = 48u,
    TA_WIRE_PKG_DEP_ENTRY_SIZE   = 48u,
    TA_WIRE_OBJ_HEADER_SIZE      = 96u,
    TA_WIRE_OBJ_EXPORT_FRAG_SIZE = 28u,
    TA_WIRE_OBJ_IMPORT_REQ_SIZE  = 52u,
    TA_WIRE_OBJ_LINK_ID_REQ_SIZE = 28u,
    TA_WIRE_OBJ_DEP_LIB_SIZE     = 4u
};

/*
 * String pool convention (v0):
 *   - Stored at the end of a section as:
 *       u32 str_offs[string_count + 1]
 *       u8  str_bytes[str_offs[string_count]]
 *   - str_offs[0] == 0, strictly non-decreasing, str_offs[string_count] == exact
 *     number of remaining bytes in the section.
 *   - When string_count > 0, entry 0 is reserved for the canonical empty string ""
 *     (str_offs[0] == 0 && str_offs[1] == 0), so index 0 unambiguously means
 *     empty/absent everywhere (e.g. section_name_str == 0 when is_embedded == 0).
 *   - All entries are valid UTF-8 and strictly sorted in ascending raw byte order
 *     (which guarantees both canonical ordering and deduplication).
 */

/* Host-endian decoded header structures */

typedef struct ta_manifest_header_s {
    uint16_t format_version;
    uint16_t flags;
    char     target_triplet[TA_TRIPLET_SIZE + 1]; /* NUL-terminated decoded ASCII */
    uint32_t cpu_features_str;
    uint32_t library_id_str;
    uint32_t version_tag_str;
    uint32_t reserved0;
    uint64_t init_rva;
    uint64_t fini_rva;
    uint32_t export_count;
    uint32_t import_lib_count;
    uint32_t import_slot_count;
    uint32_t error_slot_count;
    uint32_t string_count;
} ta_manifest_header_t;

typedef struct ta_export_entry_s {
    uint32_t name_str;
    uint32_t section_name_str;
    char     abi_profile[TA_ABI_PROFILE_SIZE + 1]; /* NUL-terminated decoded ASCII */
    uint8_t  is_embedded;
    uint8_t  has_compile_layer;
    uint16_t reserved;
    uint8_t  exec_api_hash[TA_HASH_SIZE];
    uint8_t  compile_api_hash[TA_HASH_SIZE];
} ta_export_entry_t;

typedef struct ta_export_header_s {
    uint16_t format_version;
    uint16_t reserved;
    char     target_triplet[TA_TRIPLET_SIZE + 1];  /* NUL-terminated decoded ASCII */
    char     abi_profile[TA_ABI_PROFILE_SIZE + 1]; /* NUL-terminated decoded ASCII */
    char     target_cc[TA_CC_SIZE + 1];            /* NUL-terminated decoded ASCII */
    uint32_t dep_api_count;
    uint32_t type_count;
    uint32_t iface_count;
    uint32_t fn_count;
    uint32_t pub_error_count;
    uint32_t const_count;
    uint32_t value_count; /* ValueDef[]: exported module constants */
    uint32_t string_count;
} ta_export_header_t;

typedef struct ta_dep_api_ref_s {
    uint8_t  api_hash[TA_HASH_SIZE];
    uint32_t block_name_str;
} ta_dep_api_ref_t;

typedef struct ta_binding_header_s {
    uint16_t format_version;
    uint16_t reserved;
    uint32_t fn_bind_count;
    uint32_t meta_bind_count;
} ta_binding_header_t;

typedef struct ta_fn_binding_s {
    uint32_t export_idx;
    uint32_t fn_idx;
    uint64_t code_rva;
    uint64_t unified_rva;
} ta_fn_binding_t;

typedef struct ta_meta_binding_s {
    uint32_t export_idx;
    uint32_t type_idx;
    uint64_t meta_rva;
} ta_meta_binding_t;

typedef struct ta_import_header_s {
    uint16_t format_version;
    uint16_t reserved;
    uint32_t lib_count;
    uint32_t sym_count;
    uint32_t exact_hash_count;
    uint32_t string_count;
} ta_import_header_t;

typedef struct ta_import_lib_s {
    uint32_t alias_str;
    uint32_t block_str;
    uint8_t  expected_api_hash[TA_HASH_SIZE];
    uint8_t  policy_kind;
    uint8_t  reserved[3];
    uint32_t required_lib_id;
    uint32_t exact_hash_off;
    uint32_t exact_hash_cnt;
    uint32_t sym_off;
    uint32_t sym_cnt;
} ta_import_lib_t;

typedef struct ta_import_sym_s {
    uint32_t fn_idx;
    uint32_t fn_name_str;
    uint32_t slot_idx;
} ta_import_sym_t;

typedef struct ta_error_header_s {
    uint16_t format_version;
    uint16_t reserved;
    uint32_t entry_count;
    uint32_t string_count;
} ta_error_header_t;

typedef struct ta_error_key_entry_s {
    uint8_t  kind;
    uint8_t  reserved[3];
    uint32_t owner_idx;
    uint32_t path_str;
    uint32_t module_str; /* the module declaring the error; 0 = none (the library is its owner) */
    uint32_t slot_idx;
} ta_error_key_entry_t;

typedef struct ta_sig_header_s {
    uint16_t format_version;
    uint16_t sig_count;
    uint8_t  payload_hash[TA_HASH_SIZE];
} ta_sig_header_t;

typedef struct ta_sig_entry_s {
    uint8_t  alg;
    uint8_t  role;
    uint16_t reserved;
    uint8_t  key_id[TA_HASH_SIZE];
    uint64_t timestamp_unix;
    uint8_t  signature[TA_SIG_SIZE];
} ta_sig_entry_t;

typedef struct ta_trust_header_s {
    uint16_t format_version;
    uint16_t reserved;
    uint64_t seq_no;
    uint64_t issued_unix;
    uint64_t expires_unix;
    uint8_t  issuer_key_id[TA_HASH_SIZE];
    uint32_t grant_count;
    uint32_t revoke_count;
    uint32_t string_count;
} ta_trust_header_t;

typedef struct ta_trust_grant_s {
    uint8_t  subject_pubkey[TA_PUBKEY_SIZE];
    uint8_t  allowed_roles;
    uint8_t  scope_kind;
    uint16_t reserved;
    uint32_t scope_str;
    uint64_t not_after_unix;
} ta_trust_grant_t;

typedef struct ta_trust_revoke_s {
    uint8_t  target_kind;
    uint8_t  reserved[3];
    uint8_t  target_hash[TA_HASH_SIZE];
    uint32_t reason_str;
} ta_trust_revoke_t;

typedef struct ta_pkg_header_s {
    uint16_t format_version;
    uint16_t reserved;
    uint32_t family_str;
    uint32_t name_str;
    uint32_t version_tag_str;
    uint32_t file_count;
    uint32_t dep_count;
    uint32_t string_count;
} ta_pkg_header_t;

typedef struct ta_pkg_file_entry_s {
    uint32_t path_str;
    uint8_t  role;
    uint8_t  reserved[3];
    uint64_t size;
    uint8_t  sha256[TA_HASH_SIZE];
} ta_pkg_file_entry_t;

typedef struct ta_pkg_dep_entry_s {
    uint32_t family_str;
    uint32_t name_str;
    uint32_t ref_str;
    uint8_t  expected_api[TA_HASH_SIZE];
    uint8_t  has_api_hash;
    uint8_t  reserved[3];
} ta_pkg_dep_entry_t;

typedef struct ta_obj_header_s {
    uint16_t format_version;
    uint8_t  kind;
    uint8_t  reserved;
    char     target_triplet[TA_TRIPLET_SIZE + 1];
    char     compiler_id[TA_COMPILER_ID_SIZE + 1];
    uint32_t module_or_lib_str;
    uint32_t export_frag_count;
    uint32_t import_req_count;
    uint32_t link_id_req_count;
    uint32_t dep_lib_count;
    uint32_t string_count;
} ta_obj_header_t;

typedef struct ta_obj_export_frag_s {
    uint32_t block_name_str;
    char     abi_profile[TA_ABI_PROFILE_SIZE + 1];
    uint32_t export_fn_name_str;
    uint32_t elf_sym_str;
} ta_obj_export_frag_t;

typedef struct ta_obj_import_req_s {
    uint32_t alias_str;
    uint32_t block_str;
    uint8_t  expected_api_hash[TA_HASH_SIZE];
    uint32_t fn_idx;
    uint32_t fn_name_str;
    uint32_t local_sym_str;
} ta_obj_import_req_t;

typedef struct ta_obj_link_id_req_s {
    uint32_t domain_key_str;
    uint32_t entity_key_str;
    uint32_t target_sym_str;
    uint64_t target_offset;
    uint8_t  is_domain_count;
    uint8_t  reserved[7];
} ta_obj_link_id_req_t;

/* Verification & error codes (shared contract across runtime & validators) */
typedef enum ta_status_e {
    TA_OK = 0,
    TA_ERR_INVALID_ARG = 1,
    TA_ERR_OUT_OF_MEMORY = 2,
    TA_ERR_TRUNCATED = 3,
    TA_ERR_TRAILING_BYTES = 4,
    TA_ERR_BAD_MAGIC = 5,
    TA_ERR_UNSUPPORTED_VERSION = 6,
    TA_ERR_NONZERO_RESERVED = 7,
    TA_ERR_BAD_TARGET = 8,
    TA_ERR_BAD_ABI_PROFILE = 9,
    TA_ERR_BAD_STRING_POOL = 10,
    TA_ERR_BAD_UTF8 = 11,
    TA_ERR_UNSORTED_TABLE = 12,
    TA_ERR_INVALID_INDEX = 13,
    TA_ERR_INVALID_KIND = 14,
    TA_ERR_INVALID_FLAGS = 15,
    TA_ERR_ELF_FORMAT = 16,
    TA_ERR_ELF_WX_SEGMENT = 17,
    TA_ERR_ELF_FORBIDDEN_INIT_FINI = 18,
    TA_ERR_ELF_FORBIDDEN_IFUNC = 19,
    TA_ERR_ELF_OVERLAP_OR_OOB = 20,
    TA_ERR_MISSING_REQUIRED_SECTION = 21,
    TA_ERR_HASH_MISMATCH = 22,
    TA_ERR_SIG_INVALID = 23,
    TA_ERR_SIG_NOT_FOUND = 24,
    TA_ERR_CRYPTO_INIT = 25,
    TA_ERR_MAP_FAILED = 26,
    TA_ERR_UNSUPPORTED_RELOC = 27,
    TA_ERR_UNRESOLVED_IMPORT = 28,
    TA_ERR_INIT_FAILED = 29,
    TA_ERR_IO = 30,
    TA_ERR_TRUST_UNAUTHORIZED = 31,
    TA_ERR_TRUST_REVOKED = 32,
    TA_ERR_TRUST_EXPIRED = 33,
    TA_ERR_PKG_FORMAT = 34,
    TA_ERR_PKG_FORBIDDEN_FILE = 35,
    TA_ERR_PKG_COMPRESS = 36,
    TA_ERR_INVALID_STATE = 37
} ta_status_t;

#ifdef __cplusplus
}
#endif

#endif /* TA_FORMAT_V0_H */

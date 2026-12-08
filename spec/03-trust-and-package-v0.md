# Спецификация v0: Документы доверия (`.tatrust`) и пакет разработки (`.tapkg`)

**Статус:** Draft v0 (рабочий черновик для Этапа 2).  
**Лицензия текста спецификации:** `CC-BY-4.0`.

Документ определяет:
1. бинарный формат подписанного документа доверия **`.tatrust`** (`"TATR"`) и правила офлайн-хранилища доверия (ориентир — TUF);
2. формат внутреннего пакета разработки **`.tapkg`** (канонический `tar` + `zstd`, манифест `"TAPM"`, подпись `"TASG"`, текстовый слой `cfg/` в формате **[TAVL](https://github.com/devildevilson/tavl)**).

---

## 1. Модель доверия и формат `.tatrust` (`"TATR"`)

Документ `.tatrust` криптографически подтверждает, **почему** бинарный артефакт (`.tadyn`/`.talib`/`taexe`) или пакет (`.tapkg`) с заданным `library_id` или `<family>/<name>`, подписанный определённым ключом, считается доверенным в локальном офлайн-хранилище.

Принципы:
- **Без центрального реестра:** владелец системы или проекта сам выбирает один или несколько корневых ключей (`.takey`), которым доверяет.
- **Офлайн-проверка:** проверка подписи, делегирования, сроков и отзывов выполняется полностью локально без обращений к сети.
- **Сужающееся делегирование:** ключ с правом `DELEGATOR` может делегировать полномочия только в пределах собственного `scope` (нельзя расширить полномочия родителя).
- **Приоритет отзыва:** отозванный `key_id` или отозванный `payload_hash` отклоняется **безусловно**, даже если криптографическая подпись валидна.

### 1.1. Бинарная структура `.tatrust` (`little-endian`)

Файл состоит из **тела** (`body_bytes`) и **хвоста подписи** (68 байт):

```text
TrustHeader {
    magic           : [u8; 4]  = "TATR"
    format_version  : u16      = 1
    reserved        : u16      = 0
    seq_no          : u64      // монотонный номер версии документа (защита от отката)
    issued_unix     : u64
    expires_unix    : u64      // 0 = бессрочно
    issuer_key_id   : [u8; 32] // SHA-256 публичного ключа подписанта
    grant_count     : u32      // TrustGrant[]
    revoke_count    : u32      // TrustRevoke[]
    string_count    : u32      // канонический StringPool в конце body_bytes
}

TrustGrant {
    subject_pubkey  : [u8; 32] // Ed25519 публичный ключ делегата
    allowed_roles   : u8       // bit0=PUBLISHER, bit1=BUILDER_ATTESTATION, bit2=DELEGATOR
    scope_kind      : u8       // 1 = EXACT, 2 = PREFIX ("*" разрешён только для PREFIX корня)
    reserved        : u16      = 0
    scope_str       : u32      // индекс в string_pool (напр. "org.tantalum." или "tantalum/")
    not_after_unix  : u64      // 0 = наследует expires_unix
}

TrustRevoke {
    target_kind     : u8       // 1 = KEY_ID, 2 = PAYLOAD_HASH
    reserved        : [u8; 3]  = 0
    target_hash     : [u8; 32]
    reason_str      : u32      // индекс в string_pool (0 = нет)
}

// Далее идёт канонический StringPool (u32 offs[string_count + 1] + UTF-8 bytes) — конец body_bytes.

TrustSigTail {                 // 68 байт в конце файла (не входят в body_bytes)
    sig_alg         : u8       = 1 // Ed25519
    reserved        : [u8; 3]  = 0
    signature       : [u8; 64] // Ed25519("tantalum-trust-v1\0" || SHA-256(body_bytes))
}
```

### 1.2. Проверка авторизации (офлайн)

Чтобы допустить артефакт (`.tadyn` с `library_id` и `payload_hash`) или пакет (`.tapkg` с `<family>/<name>` и `pkg_revision_hash`) в момент времени `now_unix`:
1. Проверить, что `payload_hash` (или `pkg_revision_hash`) **не находится** в списке отзывов `TrustRevoke(PAYLOAD_HASH)`.
2. Найти в `.ta.sig` (или `pkg.sig`) подпись с требуемой ролью (`PUBLISHER` / `BUILDER_ATTESTATION`), чей `key_id`:
   - **не отозван** (`TrustRevoke(KEY_ID)`);
   - является либо доверенным корневым ключом, либо имеет действующий `TrustGrant` (с подходящей ролью, `not_after_unix == 0 || now_unix <= not_after_unix`, и `scope`, покрывающим `library_id` / `<family>/<name>`), выданный по проверенной цепочке от корня.
3. Проверить Ed25519-подпись поверх независимо вычисленного хеша.

---

## 2. Пакет разработки `.tapkg` (`tar` + `zstd`)

`.tapkg` — внутренний формат пакета разработки Tantalum (не заменяет системный пакетный менеджер ОС и не определяет поставку конечного продукта пользователю).

### 2.1. Контейнер и канонический порядок

- Архив представляет собой канонический POSIX `ustar` `tar`, сжатый **`zstd`** (потоковое чтение и распаковка).
- В `tar`-заголовках `uid = 0`, `gid = 0`, `mtime = 0`, имена владельца/группы пустые; допускаются **только обычные файлы** (`typeflag == '0'`).
- **Порядок записей:**
  1. Запись `0` — строго **`pkg.manifest`** (бинарный формат `"TAPM"`).
  2. Запись `1` — **`pkg.sig`** (формат `"TASG"`, опционально для неподписанных локальных пакетов).
  3. Все остальные файлы — строго в лексикографическом порядке UTF-8 путей, только внутри разрешённых 3-буквенных каталогов:
     - `cfg/` — текстовые конфиги использования и сборки в формате **[TAVL](https://github.com/devildevilson/tavl)**;
     - `src/` — исходники `.ta`;
     - `exp/` — внешние `.taexp` (обычно `exp/<triplet>/...`);
     - `doc/` — сгенерированные `.tah` и документация;
     - `lib/` — `.talib` и `.tadyn` (`lib/<triplet>/...`);
     - `bin/` — `taexe` инструменты (`host`) и программы (`target`);
     - `dbg/` — вынесенные `.tadbg`;
     - `key/` — `.takey` и `.tatrust`.
- **Жёсткие запреты (fail-closed):**
  - любые пути с `..`, ведущим `/`, обратным слешем `\`, пустыми сегментами `//` или дубликатами;
  - симлинки, хардлинки, устройства, FIFO;
  - любые файлы с расширением **`.tasec`** (секретные ключи запрещены в пакетах);
  - любые файлы, не перечисленные в `pkg.manifest`, либо расхождение размера / `SHA-256`.

### 2.2. Формат `pkg.manifest` (`"TAPM"`)

```text
PkgManifestHeader {
    magic           : [u8; 4]  = "TAPM"
    format_version  : u16      = 1
    reserved        : u16      = 0
    family_str      : u32      // напр. "tantalum"
    name_str        : u32      // напр. "sample"
    version_tag_str : u32      // человекочитаемый тег, напр. "0.1.0"
    file_count      : u32      // PkgFileEntry[] (строго отсортированы по path_str)
    dep_count       : u32      // PkgDepEntry[]  (строго отсортированы по family/name)
    string_count    : u32
}

PkgFileEntry {
    path_str        : u32      // относительный путь в архиве (напр. "cfg/package.tavl")
    role            : u8       // 1=CFG, 2=SRC, 3=EXP, 4=DOC, 5=LIB, 6=BIN, 7=DBG, 8=KEY
    reserved        : [u8; 3]  = 0
    size            : u64
    sha256          : [u8; 32]
}

PkgDepEntry {
    family_str      : u32
    name_str        : u32
    ref_str         : u32      // тег или 64-hex SHA-256
    expected_api    : [u8; 32] // 0..0 если has_api_hash == 0
    has_api_hash    : u8       // 0/1
    reserved        : [u8; 3]  = 0
}
```

### 2.3. Ревизия пакета и подпись `pkg.sig`

- **Хеш ревизии пакета:** `pkg_revision_hash = SHA-256("tantalum-pkg-v1\0" || raw_pkg_manifest_bytes)`.
- Поскольку `pkg.manifest` хранит `SHA-256` и размер каждого файла в архиве, подпись в `pkg.sig` (стандартный контейнер `"TASG"` поверх `pkg_revision_hash`) криптографически защищает весь пакет целиком и проверяется потоково после чтения первых двух записей архива.

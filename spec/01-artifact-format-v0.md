# Спецификация v0: Формат бинарного артефакта и экспорт-блока Tantalum (`ta`)

**Статус:** Draft v0 (рабочий черновик для Этапов 0–1; до версии `1.0.0` формат может меняться по результатам прототипирования).  
**Лицензия текста спецификации:** `CC-BY-4.0`.  
**Целевой базовый триплет v0:** `linux-x86_64-v1`.

Документ определяет минимальный машиночитаемый формат (см. также общую таксономию в [00-artifacts-v0.md](00-artifacts-v0.md)):
1. **канонического экспорт-блока** (файл `.taexp` либо встроенная секция `.ta.export.<name>`, строго слой исполнения);
2. **динамической библиотеки** (`.tadyn` в контейнере **`TAELF`** поверх ELF64);
3. **базовой процедуры проверки и загрузки** из сырой памяти (`std::lib::read(bytes, policy)`).

---

## 1. Триплет и профили `abi(...)`

### 1.1. Триплет цели (`target_triplet`)

Триплет хранится как **свободная каноническая ASCII-строка фиксированной длины 32 байта (`[u8; 32]`)** с заполнением оставшихся байтов нулями `'\0'` (никакого глобального числового реестра платформ и архитектур не вводится).

Правила каноничности фиксированных ASCII-полей (`target_triplet[32]`, `abi_profile[16]`, `target_cc[16]`):
- строка непуста, состоит только из печатных ASCII-символов `0x21..0x7E` (без пробелов и управляющих символов);
- все байты начиная с первого `'\0'` до конца поля **обязаны быть `0x00`** (иначе валидатор отклоняет артефакт).

Для основных ОС и архитектур спецификация закрепляет стандартные имена вида `<platform>-<arch>-<abi_version>` (базовый триплет v0 — **`"linux-x86_64-v1"`**):

| Часть стандартного имени | Значение в `linux-x86_64-v1` | Смысл |
| --- | --- | --- |
| `platform` | `linux` | Целевая ОС и системное окружение (`TAELF` / `ELF64`, `LP64`) |
| `arch` | `x86_64` | Целевая архитектура процессора (`64-bit`, `little-endian`) |
| `abi_version` | `v1` | Версия ABI языка Tantalum для данной платформы |

Пользователи и сторонние платформы вправе определять произвольные имена триплетов (например, `"myos-riscv64-v1"` или `"abracadabra777"`), самостоятельно отвечая за их совместимость; парсеры и упаковщики принимают любой валидный ASCII-триплет, а загрузчик сверяет совпадение с триплетом текущей среды исполнения.

**Набор инструкций CPU** (например, `"sse4.2,avx2"`) **не входит в `target_triplet` и хеш API**: это свойство кодогенерации конкретного бинарника, если оно не меняет соглашение вызова и layout на публичной границе. Требуемые инструкции указываются отдельно в `.ta.manifest` строкой `cpu_features_str` (отсортированный список через запятую в `string_pool`, `0` = базовый ISA триплета).

### 1.2. Профили `abi(...)`

Профиль `abi(...)` хранится как **каноническая ASCII-строка длиной 16 байт (`[u8; 16]`)** с `\0`-заполнением. Стандартные имена:

| Профиль | Строка (`[u8; 16]`) | Назначение |
| --- | --- | --- |
| `abi(native)` | `"native"` | Свободная реализация ABI для платформы (по умолчанию для внутренних типов; **запрещён** для публичного экспорт-блока) |
| `abi(std)` | `"std"` | Стандартизованный ABI между любыми библиотеками Tantalum |
| `abi(C)` | `"C"` | C ABI целевой платформы (`System V AMD64 LP64` для `linux-x86_64-v1`) |

*(Сторонние и будущие профили, например `"gpu.std140"` или пользовательские, задаются свободными ASCII-именами без центрального реестра.)*

### 1.3. Нормализованные правила `linux-x86_64-v1`

- **Соглашение вызова:** System V AMD64 psABI для `abi(C)` и `abi(std)` в v1.
- **Раскрутка стека (unwinding):** отсутствует (`none`); для диагностики рекомендуется сохранять frame pointer.
- **Скаляры (`size / align`):** `bool` (`1/1`, биты `0`/`1`), `i8`/`u8` (`1/1`), `i16`/`u16` (`2/2`), `i32`/`u32` (`4/4`), `i64`/`u64` (`8/8`), `f32` (`4/4`), `f64` (`8/8`), `usize`/`isize` (`8/8`), `pointer` (`8/8`), `error` (`u32`, `4/4`, `0` = нет ошибки).
- **`abi(std)` v1 layout:**
  - `class` / кортеж: поля в порядке объявления (родительские части → собственные поля), выравнивание каждого поля, `align = max(align полей)` (минимум 1), `size = round_up(конец последнего поля, align)`.
  - Пустой класс без полей: `size = 0, align = 1` (как в Rust).
  - `union`: `align = max(align альтернатив)`, `size = round_up(max(size альтернатив), align)`.
  - `variant(T0, ...)`: `{ tag, payload : union(...) }` по правилам `class`, ширина `tag` — минимальная (`0..1` → `0` байт, `2..256` → `u8`, `257..65536` → `u16`, `65537..2^32` → `u32`).
  - `view(T)`: `{ ptr : pointer, len : usize }` (`16/8`, длина в элементах).
  - `runtime I` (заимствованный): `{ data : pointer, witness : pointer }` (`16/8`).
  - `unique T` (на границе экспорта): `{ ptr : pointer, deleter : pointer }` (`16/8`, вызывает `dtor` + `free` окружения библиотеки-создателя; для `unique runtime I` тоже `16/8`, где `deleter` доступен через свидетельство).

---

## 2. Общие правила канонического кодирования

Для 100% совпадения хешей API между независимыми компиляторами и инструментами:

1. **Порядок байтов:** строго `little-endian` во всех `.ta.*` секциях и файлах `.taexp`.
2. **Фиксированные ширины:** только `u8`, `u16`, `u32`, `u64` (никаких varint/LEB128).
3. **Нулевые резервы:** все `reserved`-поля обязаны быть `0`; валидатор отвергает ненулевые значения.
4. **Плоские таблицы без указателей:** все ссылки внутри секции — `u32`-индексы в массивах этой секции.
5. **Пул строк (`string_pool`):** единый блок UTF-8 строк в конце секции, отсортированных лексикографически по байтам и дедуплицированных; используется таблица смещений `u32 str_offs[str_count + 1]` ($O(1)$ доступ и проверяемая монотонность, `str_offs[0] == 0`). При `str_count > 0` индекс `0` всегда зарезервирован под пустую строку `""` (`str_offs[1] == 0`), поэтому `0` однозначно обозначает отсутствующую строку во всех полях. Ограничение UTF-8 относится **только** к пулу строк метаданных `.ta.*`; произвольные бинарные данные программы (изображения, байтовые массивы и т. п.) размещаются в обычных секциях `.rodata`/`.data`.
6. **Каноническая сортировка:** все именованные таблицы верхнего уровня (`ExportEntry`, `DepApiRef`, `TypeDef`, `IfaceDef`, `FnDef`, `PubErrorDef`, `ImportLib`) отсортированы лексикографически по UTF-8 байтам ключа; поля классов, родительские части, альтернативы `variant` и параметры функций хранятся строго в порядке объявления.
7. **Никаких RVA/VA в экспорт-блоке:** все адреса реализации вынесены в `.ta.bindings`, чтобы две разные реализации одного API имели одинаковый `SHA-256` экспорт-блока.

---

## 3. Встроенный vs внешний экспорт-блок

Экспорт-блок имеет **один и тот же канонический бинарный формат (`"TAEX"`)** и один и тот же **хеш API (`SHA-256`)** в двух формах поставки:

- **Внешний файл `.taexp`** (основной способ поставки в пакете разработки `.tapkg` и для закрытых/компактных библиотек): лежит вне бинарника, описывает строго слой исполнения, используется компилятором/линковщиком потребителя и, при желании, передаётся загрузчику (шаблоны и `const fn` поставляются в исходниках `.ta`).
- **Встроенная секция `.ta.export.<name>`** внутри `.tadyn` (**опциональна**): включается автором, когда библиотека предназначена для самодостаточного распространения (плагины, динамическая инспекция и рантайм-обход `meta` без отдельного `.taexp`).

Если секция не встроена (`is_embedded = 0` в `.ta.manifest`), подписанный `.ta.manifest` всё равно хранит её `exec_api_hash` (защищённый подписью издателя), а `.ta.bindings` связывает индексы `fn_idx` / `type_idx` контракта с RVA этой реализации.

---

## 4. Карта секций контейнера `TAELF` (`.tadyn` поверх ELF64)

Базовый контейнер — **`TAELF`** (строгий профиль ELF64 `ET_DYN` PIC) с обязательными ограничениями безопасности:

- **Запрещены:** `PF_W | PF_X` (строгий W^X, включая разделение 4 KiB страниц между `PT_LOAD`-сегментами с разными правами `W`/`X`), `DT_INIT`, `DT_INIT_ARRAY`, `DT_PREINIT_ARRAY`, `DT_FINI`, `DT_FINI_ARRAY`, `STT_GNU_IFUNC`, `R_X86_64_IRELATIVE`.
- **Запрещены:** перекрывающиеся или выходящие за границы буфера сегменты и секции, дублирующиеся имена `.ta.*`, секции `SHT_RELA`/`SHT_REL` с префиксом `.ta.*`, тип `SHT_NOBITS` для метаданных/подписей `.ta.*`, а также встроенный байт `0x00` в строковых пулах.

| Секция | Права в памяти | Входит в `payload_hash` | Обязательна | Назначение |
| --- | --- | --- | --- | --- |
| `.text`, `.rodata`, `.data`, `.bss` | `RX` / `RO` / `RW` | **Да** | Да | PIC машинный код и данные |
| `.ta.manifest` | `RO` | **Да** | Да | Паспорт артефакта, триплет, `Library ID`, список `export`, `init`/`fini`, `cpu_features_required` |
| `.ta.export.<name>` | `RO` | **Да** | **Опц.** | Встроенный канонический экспорт-блок (`"TAEX"`). `SHA-256` = хеш API |
| `.ta.bindings` | `RO` | **Да** | Да | Привязка `fn_idx` / `type_idx` каждого экспорт-блока к RVA в `.text` / `.ta.meta` |
| `.ta.imports` | `RO` | **Да** | Опц. | Привязанные импорты (`expected_api_hash` + политика) и индексы слотов |
| `.ta.import_slots` | `RW → RO` (RELRO) | *(размер)* | При наличии импортов | Массив `u64` слотов адресов импортов; закрывается в `RO` до активации |
| `.ta.meta` | `RO` | **Да** | Опц. | `TypeMeta` и таблицы свидетельств `WitnessTable` для `runtime I` |
| `.ta.errors` | `RO` | **Да** | Опц. | Таблица ключей ошибок (публичных, импортированных и внутренних) |
| `.ta.error_slots` | `RW → RO` (RELRO) | *(размер)* | При наличии ошибок | Массив `u32` номеров ошибок от диспетчера; закрывается в `RO` до активации |
| `.ta.sig` | `RO` (non-alloc или RO) | **Нет** | Для подписанных | Подписи Ed25519 поверх `payload_hash` |
| `.ta.doc` | non-alloc | **Нет** | Опц. | Документация и минимальные человекочитаемые заголовки |
| `.ta.hints` | non-alloc | **Нет** | Опц. | Подсказки доставки зависимостей (зеркала/пакеты) |

### Вычисление `payload_hash`

`payload_hash = SHA-256(...)` считается детерминированно поверх:
1. доменного префикса `"tantalum-payload-v1\0"`;
2. значимых полей ELF-заголовка (`e_type`, `e_machine`, `e_flags`);
3. всех `PT_LOAD`-сегментов по порядку (`p_flags`, `p_vaddr`, `p_memsz`, `p_align`, `p_filesz`, сырые байты сегмента; если сегмент покрывает начало файла `p_offset == 0` и `Elf64_Ehdr`, поля `e_shoff`, `e_shnum`, `e_shstrndx` в копии заголовка обнуляются, чтобы добавление нехешируемых секций `.ta.sig`/`.ta.doc`/`.ta.hints` не меняло `payload_hash`);
4. всех входящих в `payload_hash` секций `.ta.*` и релокаций, отсортированных по имени секции (`имя`, `sh_type`, `sh_flags`, `sh_addr`, `sh_size`, сырые байты секции).

Секции `.ta.sig`, `.ta.doc`, `.ta.hints` **исключены** из `payload_hash` строго при условии `sh_type == SHT_PROGBITS` и отсутствия флагов `SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR`: добавление подписи, обновление зеркал или правка документации не меняют `payload_hash` и не ломают существующие подписи.

---

## 5. Форматы секций

### 5.1. `.ta.manifest`

```text
ManifestHeader {
    magic                 : [u8; 4]  = "TAMN"
    format_version        : u16      = 1
    flags                 : u16      // bit0=HAS_INIT, bit1=HAS_FINI, bit2=HAS_TLS, bit3=VERIFIED_MODE
    target_triplet        : [u8; 32] // канонический ASCII + '\0'-паддинг, напр. "linux-x86_64-v1"
    cpu_features_str      : u32      // список требуемых ISA в string_pool (0 = базовый ISA, не входит в ABI-хеш)
    library_id_str        : u32      // сквозной ID библиотеки (напр. "org.example.parser")
    version_tag_str       : u32      // произвольный человекочитаемый тег
    reserved0             : u32      = 0
    init_rva              : u64      // RVA явной init() : error (0 = нет)
    fini_rva              : u64      // RVA явной fini() : error (0 = нет)
    export_count          : u32      // ExportEntry[]
    import_lib_count      : u32
    import_slot_count     : u32      // число u64-слотов в .ta.import_slots
    error_slot_count      : u32      // число u32-слотов в .ta.error_slots
    string_count          : u32      // таблица смещений u32[string_count + 1] + UTF-8 байты
}

ExportEntry {
    name_str              : u32      // имя блока (тег), напр. "v1"
    section_name_str      : u32      // ".ta.export.v1" (0 если is_embedded == 0)
    abi_profile           : [u8; 16] // канонический ASCII + '\0'-паддинг, напр. "std", "C"
    is_embedded           : u8       // 0 = внешний .taexp, 1 = встроенная секция .ta.export.<name>
    has_compile_layer     : u8       // 0/1
    reserved              : u16      = 0
    exec_api_hash         : [u8; 32] // SHA-256 канонического экспорт-блока "TAEX"
    compile_api_hash      : [u8; 32] // 0..0 если слоя компиляции нет
}
```

### 5.2. Экспорт-блок `"TAEX"` (`.taexp` или `.ta.export.<name>`)

`SHA-256` сырых байтов этой структуры = **строгий хеш API**.

```text
ExportHeader {
    magic           : [u8; 4]  = "TAEX"
    format_version  : u16      = 1
    reserved        : u16      = 0
    target_triplet  : [u8; 32] // канонический ASCII + '\0'-паддинг, напр. "linux-x86_64-v1"
    abi_profile     : [u8; 16] // "std", "C", и т.д. ("native" запрещён для публичного экспорта)
    target_cc       : [u8; 16] // соглашение вызова по умолчанию, напр. "sysv_amd64"
    dep_api_count   : u32      // DepApiRef[]   (сортировка по api_hash)
    type_count      : u32      // TypeDef[]     (сортировка по каноническому имени)
    iface_count     : u32      // IfaceDef[]    (сортировка по имени)
    fn_count        : u32      // FnDef[]       (сортировка по каноническому имени)
    pub_error_count : u32      // PubErrorDef[] (сортировка по пути)
    string_count    : u32
}
```

- **`TypeId : u32`:** `0..63` — встроенные скаляры (`0=unit`, `1=bool`, `2=i8`, `3=u8`, `4=i16`, `5=u16`, `6=i32`, `7=u32`, `8=i64`, `9=u64`, `10=f32`, `11=f64`, `12=usize`, `13=isize`, `14=pointer`, `15=error`); `64 + i` — запись `TypeDef[i]`.
- **`DepApiRef`:** `{ api_hash : [u8; 32], block_name_str : u32 }` — внешние экспорт-блоки, чьи типы используются в сигнатурах (замкнутость контракта).
- **`TypeDef` (`kind : u8`):**
  - `1 = CLASS`: `name_str`, `abi_profile`, `size : u32`, `align : u32`, `flags`, `parents[]` (`type_id`, `offset`), `fields[]` (`name_str`, `type_id`, `offset`), `impl_ifaces[]` (`iface_idx`). Конкретные `inst`-специализации записываются сюда как обычные `CLASS`.
  - `2 = OPAQUE`: `name_str`, `flags`.
  - `3 = TUPLE`: `size`, `align`, `elems[]` (`name_str_or_0`, `type_id`, `offset`).
  - `4 = UNION`: `size`, `align`, `alts[]` (`name_str`, `type_id`).
  - `5 = VARIANT`: `size`, `align`, `tag_bytes : u8` (`0/1/2/4`), `payload_offset : u32`, `alts[]` (`type_id`).
  - `6 = VIEW`: `elem_type_id`, `is_mut : u8`.
  - `7 = REF`: `target_type_id`, `is_mut : u8`.
  - `8 = UNIQUE` / `9 = SHARED`: `inner_type_id`.
  - `10 = RUNTIME_IFACE`: `iface_idx`, `ownership : u8` (`0=borrow`, `1=unique`, `2=shared`).
  - `11 = EXTERNAL_TYPE`: `dep_api_idx`, `remote_type_name_str`.
- **`IfaceDef`:** `name_str`, `req_fields[]` (`name_str`, `type_id`, `is_mut`), `req_methods[]` (`name_str`, `receiver_kind`, `params[]`, `ret_type_id`).
- **`FnDef`:** `name_str`, `calling_conv_str` (`0` = наследовать `ExportHeader.target_cc`), `flags` (`pure`, `unsafe_boundary`, `drop_has_error`), `reserved : u16 = 0`, `params[]` (`type_id`, `pass_mode`), `ret_type_id`.
- **`PubErrorDef`:** `path_str` (канонический ключ при `intern` = `(block_name, exec_api_hash, path)`).

### 5.3. `.ta.bindings`

```text
BindingHeader {
    magic           : [u8; 4] = "TABD"
    format_version  : u16     = 1
    reserved        : u16     = 0
    fn_bind_count   : u32     // FnBinding[]
    meta_bind_count : u32     // MetaBinding[]
}

FnBinding {
    export_idx      : u32     // индекс ExportEntry в .ta.manifest
    fn_idx          : u32     // индекс FnDef в соответствующем экспорт-блоке
    code_rva        : u64     // RVA нативного входа в .text
    unified_rva     : u64     // RVA единого входа для вызова по meta (0 = нет)
}

MetaBinding {
    export_idx      : u32
    type_idx        : u32     // индекс TypeDef
    meta_rva        : u64     // RVA TypeMeta в .ta.meta
}
```

### 5.4. `.ta.imports` и `.ta.import_slots`

```text
ImportHeader {
    magic           : [u8; 4] = "TAIM"
    format_version  : u16     = 1
    reserved        : u16     = 0
    lib_count       : u32     // ImportLib[]
    sym_count       : u32     // ImportSym[]
    exact_hash_count: u32     // [u8; 32][]
    string_count    : u32
}

ImportLib {
    alias_str        : u32    // логическое имя зависимости
    block_str        : u32    // имя блока, напр. "v1"
    expected_api_hash: [u8; 32]
    policy_kind      : u8     // 0=AnyCompatible, 1=PublisherOnly, 2=ExactPayloadHash
    reserved         : [u8; 3] = 0
    required_lib_id  : u32    // для PublisherOnly (0 = любой)
    exact_hash_off   : u32
    exact_hash_cnt   : u32
    sym_off          : u32
    sym_cnt          : u32
}

ImportSym {
    fn_idx           : u32    // индекс функции в expected_api_hash (стабилен при фиксированном хеше API!)
    fn_name_str      : u32    // имя функции (для диагностики и сверки при наличии экспорт-блока)
    slot_idx         : u32    // индекс в .ta.import_slots (u64)
}
```

Использование `fn_idx` в `ImportSym` позволяет связывать импорты даже с компактными библиотеками (`is_embedded = 0`), не встроенными со своим `.taexp`: при совпадении строгого `expected_api_hash` индексы `FnDef` гарантированно идентичны.

### 5.5. `.ta.errors` и `.ta.error_slots`

```text
ErrorHeader {
    magic           : [u8; 4] = "TAER"
    format_version  : u16     = 1
    reserved        : u16     = 0
    entry_count     : u32     // ErrorKeyEntry[]
    string_count    : u32
}

ErrorKeyEntry {
    kind            : u8      // 0 = OwnExport, 1 = ImportedApi, 2 = InternalFile
    reserved        : [u8; 3] = 0
    owner_idx       : u32     // для 0: export_idx; для 1: import_lib_idx; для 2: 0 (подставляется payload_hash)
    path_str        : u32     // напр. "parse::bad_token"
    slot_idx        : u32     // индекс в .ta.error_slots (u32)
}
```

### 5.6. `.ta.meta`

В v0 `TypeMeta` ссылается на описание типа в экспорт-блоке (без дублирования полей) и хранит рантайм-данные:
- `type_registry_id : u32` (интернируется при загрузке, 0 в файле);
- `export_idx : u32`, `type_idx : u32`, `size : u32`, `align : u32`;
- `copy_rva : u64`, `move_rva : u64`, `dtor_rva : u64`;
- таблица `WitnessTable` для каждого реализованного `IfaceDef`: `{ iface_idx, deleter_rva, field_offsets[], method_rvas[] }`.

### 5.7. `.ta.sig`

```text
SigHeader {
    magic           : [u8; 4] = "TASG"
    format_version  : u16     = 1
    sig_count       : u16
    payload_hash    : [u8; 32]// справочный; загрузчик ОБЯЗАН пересчитать payload_hash сам
}

SigEntry {
    alg             : u8      // 1 = Ed25519
    role            : u8      // 1 = Publisher, 2 = BuilderAttestation
    reserved        : u16     = 0
    key_id          : [u8; 32]// SHA-256 публичного ключа в локальном хранилище доверия
    timestamp_unix  : u64     // информативно
    signature       : [u8; 64]// Ed25519("tantalum-artifact-sig-v1\0" || payload_hash || key_id || role)
}
```

---

## 6. Алгоритм `std::lib::read(bytes : view(u8), policy)` (v0)

Все шаги 1–7 выполняются **до исполнения первой инструкции** загружаемого кода (fail closed):

1. **Проверка контейнера (чистые данные):** проверить ELF64-заголовок, границы всех сегментов/секций внутри `bytes`, строгий W^X, отсутствие `DT_INIT`/`INIT_ARRAY`/`FINI_ARRAY`/`IFUNC`/`IRELATIVE`.
2. **Расчёт `payload_hash` и проверка доверия:** независимо вычислить `payload_hash`, проверить `.ta.sig` по локальному хранилищу доверия, отзывам и `policy` (`Exact` / `Publisher` / `Compatible` / `Local`).
3. **Проверка `.ta.manifest` и железа:** сверить `target_triplet` с триплетом среды исполнения (напр. `"linux-x86_64-v1"`) и `cpu_features_str` с текущим процессором.
4. **Проверка экспорт-блоков:** для каждого требуемого блока:
   - если `is_embedded == 1`: пересчитать `SHA-256(.ta.export.<name>)` и проверить совпадение с `ExportEntry.exec_api_hash` и ожиданием потребителя;
   - если `is_embedded == 0`: проверить `ExportEntry.exec_api_hash` (защищён подписью в `payload_hash`) и, если передан внешний `.taexp`, сверить его `SHA-256`.
5. **Отображение в память:** разместить `PT_LOAD`-сегменты (например, через запечатанный `memfd` или анонимный `mmap` с копированием из `bytes`), выставить `RX`/`RO`/`RW` без одновременного `W+X`.
6. **Связывание импортов и релокации:** разрешить `.ta.imports` по политике, заполнить `.ta.import_slots` адресами `FnBinding.code_rva` поставщиков, выполнить допустимые PIC-релокации, перевести `.ta.import_slots` в `RO` (`mprotect`).
7. **Интернирование ошибок и `meta`:** проверить каждую запись `.ta.errors` (публичные — в экспорте, импортированные — у связанного поставщика, внутренние — принудительно привязать к `payload_hash`), заполнить `.ta.error_slots` через диспетчер ошибок и перевести `.ta.error_slots` в `RO`.
8. **Активация:** если `init_rva != 0`, вызвать явную `init()`. При ошибке `init()` размапить сегменты и вернуть ошибку; при успехе вернуть владеющий RAII-хендл `std::lib::handle`.

> **Контракт выгрузки в v0 (`ta_lib_close`):** в v0 загрузчик не ведёт подсчёт ссылок на код компонента внутри переданных наружу `unique runtime I` или колбэков. Компоненты, отдающие наружу владеющие динамические объекты или указатели на код, в v0 считаются живущими до завершения процесса; вызов `ta_lib_close()` допустим только когда хост гарантирует, что живых объектов/колбэков этого компонента больше нет.

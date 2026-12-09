# Спецификации Tantalum (`ta`)

Лицензия текстов в каталоге `spec/`: **`CC-BY-4.0`**.

Каталог содержит нормативные документы (и их рабочие черновики до `1.0.0`), определяющие контракты стыков инфраструктуры и языка Tantalum для независимых реализаций.

## Список документов

1. [00-artifacts-v0.md](00-artifacts-v0.md) — **Draft v0**: таксономия артефактов (`.ta`, `.tah`, `.tamod`, `.taobj`, `.taexp`, `.talib`, `.tadyn`, `taexe`, `.tapkg`, `.takey`, `.tasec`, `.tatrust`, `.tadbg`), контейнер `TAELF`, границы ответственности и структура `.tapkg` (`tar+zstd` + `TAVL`).
2. [01-artifact-format-v0.md](01-artifact-format-v0.md) — **Draft v0**: триплет `linux-x86_64-v1`, профили `abi(...)`, канонический формат экспорт-блока `"TAEX"` (`.taexp` / `.ta.export.<name>`), карта секций `TAELF` динамической библиотеки `.tadyn`, форматы `.ta.manifest` / `.ta.bindings` / `.ta.imports` / `.ta.errors` / `.ta.meta` / `.ta.sig`, расчёт `payload_hash` и алгоритм допуска `std::lib::read`.
3. [03-trust-and-package-v0.md](03-trust-and-package-v0.md) — **Draft v0**: формат подписанных документов доверия `.tatrust` (`"TATR"`), офлайн-хранилище доверия (делегирование и отзывы) и формат пакета разработки `.tapkg` (`tar+zstd`, `"TAPM"`, `cfg/` на базе `TAVL`).
4. [04-object-and-linking-v0.md](04-object-and-linking-v0.md) — **Draft v0**: форматы `.taobj` (`"TAOB"`) и «умной» статической библиотеки `.talib` (стык `Компилятор → Линковщик`, изоляция внутренних символов, транзитивная статическая подмена сервисов и домены link-time ID).
5. [05-language-v0.md](05-language-v0.md) — **Draft v0**: синтаксис и семантика минимального языка Tantalum v0 (без `;`, `{}` для кортежей, `do {}`, `as`, `using`, `interface`/`from`/`impl`, `for`/`while`/`if`, `test`).
6. [06-platform-evolution.md](06-platform-evolution.md) — **Draft v0**: независимые оси эволюции платформы (TAELF, `edition`, триплет, `abi(...)`, `export`, подписи без устаревания, `.tapkg`, инвариант локаль-независимости).

## Планируемые документы

- `02-loader-and-runtime-v0.md` — контракт `std::lib::read`/`open`, `runtime_context`, диспетчер ошибок и привязка сервисов.

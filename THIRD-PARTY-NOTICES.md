# Third-party notices

## Blood

Copyright (c) 2026 Anomaly

jit-blood uses [Blood 0.0.26](https://github.com/anomalyco/blood/releases/tag/v0.0.26)
as its compiler and standard library. The JIT implements a subset of Blood's
`std.bytes` functions in [text.blood](jit/src/frontend/text.blood).

[Blood MIT License](licenses/blood-LICENSE.txt)

## Rattle

Copyright 2026 Anthropic PBC

The `Rattle` section of [CrossCheck.lean](proof/BloodJit/CrossCheck.lean) adapts
definitions from [Rattle's x86-64 model](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/lean).
The adaptations cover unsigned 64-bit operations and the carry and zero flags.

[Apache License 2.0](licenses/rattle-LICENSE.txt) · [Rattle notice](licenses/rattle-NOTICE.txt)

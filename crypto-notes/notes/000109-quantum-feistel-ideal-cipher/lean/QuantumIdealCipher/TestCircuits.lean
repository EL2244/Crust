import QuantumIdealCipher.TestCircuits.Memories
import QuantumIdealCipher.TestCircuits.OracleCircuits

/-! # Working with test circuits

Test circuits are defined in `Definitions.TestCircuits`. This folder has the tools for building large ones from small
ones, and for following them in each of their two meanings. Nothing in it is about ciphers.

| File | What it provides |
|-|-|
| `Basic` | The steps that we use, inverse circuits, and the first facts about symbolic execution. |
| `Operators` | The operator of a circuit is unitary, and that of its inverse is the adjoint. |
| `Costs` | Rules for bounding the cost of a circuit. |
| `Placement`, `PlacedOperators` | A circuit can run on some of the registers of a larger machine. |
| `Worlds`, `Memories` | Circuits that answer queries with the help of a memory. |
| `Sketches`, `Frame` | Symbolic execution in which the fresh words have no names. |
| `OracleCircuits` | Circuits that make queries of their own. | -/

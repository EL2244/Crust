import QuantumIdealCipher.Programs.Cells
import QuantumIdealCipher.Programs.Store
import QuantumIdealCipher.Programs.Walk
import QuantumIdealCipher.Programs.Growth

/-! # Reversible programs on formal variables

The paper gives its circuits as pseudocode. This folder has a language for that pseudocode, and the routines that the
simulator and the map between the worlds share. `Compiler` turns a program into a test circuit, and `Gates` turns it
into Hadamard and Toffoli gates.

| File | What it has |
|-|-|
| `Language` | The instructions, their costs, and their meaning on formal variables. |
| `Rules` | A rule of reasoning for each instruction. |
| `Registers` | Adding sums of words, or the answers to queries, to a group of registers. |
| `Slots` | Looking up an answer, and drawing it if it is missing. |
| `Walk` | Evaluating the rounds of a cycle one after another. |
| `Shuffle`, `Cells`, `Store` | Writing a set of entries to a table, in no particular order. |
| `Growth` | Reading off the cost of a program, up to a constant. | -/

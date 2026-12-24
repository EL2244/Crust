import QuantumIdealCipher.Oracles
import QuantumIdealCipher.Worlds.Ciphers
import QuantumIdealCipher.Worlds.Measured
import QuantumIdealCipher.Worlds.Sizes

/-! # The real world and the ideal world as test circuits

Once a compressed oracle keeps its random object, each world of the theorems is a test circuit and can be run on formal
variables. This folder builds the two circuits, and proves that the distinguisher hardly notices the change.

| File | What it shows |
|-|-|
| `Computing`, `Servers` | How a circuit with queries answers the distinguisher. |
| `Evaluation`, `RealWorld`, `IdealWorld` | The two worlds, and what they do to formal variables. |
| `Calls`, `Soundness` | Compressing the oracle of a world changes little. |
| `Measured` | The same holds if the distinguisher measures her interfaces. |
| `Interfaces`, `Permutations` | The oracles and simulators of the theorems, in terms of words and circuits. |
| `Realizations` | The first and the last step of the main theorem: `real_close` and `ideal_close`. |
| `Ciphers`, `LastKey` | The Feistel network and the Even–Mansour cipher are networks. |
| `Sizes` | The sizes of the tables, and the arithmetic of the errors. | -/

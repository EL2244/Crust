import UnconditionalEncryption.Attack.Circuits
import UnconditionalEncryption.Attack.RAM
import UnconditionalEncryption.Attack.Reuse
import UnconditionalEncryption.Attack.StartingSize

/-!
# The whole gap is the cost of moving data (Sections 7 and 15)

| File | Step |
|-|-|
| `Attack/FromTables` | whoever knows the tables decrypts cheaply, by trying all of Bob's puzzles |
| `Attack/Tables` | a circuit makes all the look-ups by sorting |
| `Attack/Circuits` | so it breaks the scheme, and the exponent of the gap is at most 1/400 |
| `Attack/RAM` | a computer makes the look-ups directly, and breaks the scheme in linear time |
| `Attack/EncryptionCost`, `Attack/Reuse` | Eve makes the look-ups once, but each sender works through the public key again |
| `Attack/StartingSize` | the parameters exist only at an enormous size |
-/

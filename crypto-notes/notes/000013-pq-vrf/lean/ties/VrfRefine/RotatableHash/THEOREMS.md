# Theorems of this folder

Design or topic: SHAKE in the crate for rotation.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`joins`](Main.lean#L3) | [`Joins`](Statement.lean#L36) | Each function of hash.rs returns the bits of SHAKE on the text of its point in the model, for tables of at least 384 bits. | 2250 |
| [`texts`](Witness.lean#L12) |  | The model's texts are those that Python prints, on four examples. | 67 |
| [`answers`](Witness.lean#L28) |  | The table gives the answers of Python's hashlib at four points. | 271 |
| [`name_matters`](Witness.lean#L34) | [`Computes`](../Rotatable/Statement/Calls.lean#L30) | Control: the crate's calls with the line check's function for the weights do not compute the table. | 2248 |

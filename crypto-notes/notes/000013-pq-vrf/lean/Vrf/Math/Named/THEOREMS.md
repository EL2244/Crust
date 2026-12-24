# Theorems of this folder

Design or topic: LWE with many named secrets.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`claim`](Main.lean#L7) | [`Single`](Statement.lean#L26) | A distinguisher with at most n + 1 calls for names has n + 1 times the advantage of the named reduction to one secret, which adds no oracle call. | 75 |
| [`small`](Main.lean#L8) | [`Small`](Witness.lean#L12) | Witness and control: two names give the advantage 3/4, twice the 3/8 of the reduction; one name keeps its answer; and with too small a count the equality fails. | 84 |

# The six-round simulator

This program implements the six-round simulator of the paper and three earlier simulators, and runs distinguishers against them. It needs `rustc` and no crates. No proof depends on it.

To watch Example 12.2 of the paper, first with the 2008 simulator and then with ours:

    sh build.sh
    bin/long trace ex:three six08 0
    bin/long trace ex:three sim 0

The first trace ends in an abort. The second prints the two chains with their variables, their independent sides, and the order in which they are set aside. Either chain can wait, and the program picks the one that the paper calls Z′: the chain with x₅ = b₃ (Z₁₂ in the example), not the one through the queried point. [results.md](results.md) shows these lines. (The last argument says how the simulator makes the choices that the paper leaves to a convention: 0 takes the first option, 1 the last, and 2 a random one.)

`sh reproduce.sh` runs all the experiments and prints [results.md](results.md).

## What a run tests

A distinguisher is a script whose queries are XORs of words that it has chosen or received. The program runs it in the real world and in the ideal world, and then evaluates chains that it has started, all the way round. In the larger experiments it takes a sample of them. The run passes if the simulator does not abort, every evaluated chain agrees with the cipher, and the words seen in the two worlds satisfy the same linear relations. Words have 512 bits, except in the last table of the results.

In the results, the columns for queries, entries and cipher queries give the largest number, over the runs, of the distinguisher's queries, the entries in the simulator's table, and the simulator's queries to the cipher. "Sum is 0" counts the runs in which the sum tested by the five-round attack vanishes.

## Names

| Simulator | |
|:-|:-|
| `sim` | Ours. With more than six rounds, the extra rounds are random functions, as in the paper. |
| `five1`, `five2` | Two five-round analogues of ours, which must fail. |
| `six08` | Coron, Patarin and Seurin (2008, full version). We read their pseudocode as skipping chains that are already complete. |
| `six12` | Mandal, Patarin and Seurin (2012). It is meant for sequential distinguishers, and the one that it fails against here is not sequential. |
| `ten09` | Seurin's ten-round simulator (2009). |
| `real` | The real world, as a control. |

A suffix with a minus sign removes something, to show what it is for. For `sim`, `-meet` and `-xor` remove those rules, `-first` and `-second` the checks of the first and second kind, `-distinct` the checks with four distinct entries, and `-123` to `-612` the detection of chains in those rounds. For `six08`, `-virtual` and `-xor1` to `-xor3` remove its extra procedures, and `-skip` the skipping of complete chains; `+swap` and `+both` try other readings of the rounds in its XorQuery2.

`+fast` saves the many checks that are bound to fail: it looks at where the cipher has been sampled, and takes a check of the second kind anywhere else to fail. Its counts of cipher queries leave those checks out. `+audit` recomputes every choice from the definitions by exhaustive search, and `+cross` verifies the claims of the example with any number of chains.

| Distinguisher | Example in the paper |
|:-|:-|
| `ex:five5`, `ex:five` | 12.1, the five-round attack, on five rounds and on six |
| `ex:three`, "three chains" | 12.2, the attack of Holenstein, Künzler and Tessaro that stops the 2008 simulator |
| `ex:four` | 12.3, their stronger attack with four chains |
| `ex:many` | 12.3, the same with any number of chains |
| `ex:xor`, `ex:meet` | 12.4 and 12.5, which need the two extra rules |

The other distinguishers are described in [src/attacks.rs](src/attacks.rs). Our simulator is in [src/symbolic.rs](src/symbolic.rs), the earlier ones in [src/earlier.rs](src/earlier.rs), and the comparison of the worlds in [src/script.rs](src/script.rs).

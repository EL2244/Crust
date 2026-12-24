# Theorems of this folder

Design or topic: Cuts in a graph of inputs.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`cut`](Main.lean#L12) |  | If n sets with at most k outside inputs each open one root down to its own node, and contain none of these nodes, then n is at most 2^(k-1). | 10 |
| [`any_order`](Main.lean#L20) |  | With P roots there are at most P·2^(k-1) such sets. | 10 |
| [`in_order`](Main.lean#L24) |  | If each set has at most T nodes and may contain the nodes of earlier sets, none of them a root, there are at most P·T·2^(k-1). | 10 |
| [`partial_order`](Main.lean#L42) | [`WidthLe`](../Chains/Statement.lean#L7) | If each set has at most T nodes and may contain the nodes of the sets below it in a partial order, none of them a root, the width is at most P·2^(k-1) and the number at most P·T·2^(k-1). | 12 |
| [`tree_meets`](Witness/Small.lean#L16) | [`Opens`](Statement.lean#L15) | Four leaves of a binary tree meet the bound 2^(k-1) at k = 3. | 12 |
| [`chain_meets`](Witness/Small.lean#L38) | [`Opens`](Statement.lean#L15) | A chain of T slots meets the bound in order at k = 1. | 12 |
| [`pair_meets`](Witness/Small.lean#L90) |  | Two chains of two slots under one root meet both bounds for a partial order. | 16 |
| [`needs_feeds`](Witness/Small.lean#L54) |  | The bound fails if the nodes of a set need not feed the root. | 4 |
| [`needs_apart`](Witness/Small.lean#L63) | [`Opens`](Statement.lean#L15) | The bound fails if a set may contain the node of another set. | 12 |
| [`needs_distinct`](Witness/Small.lean#L68) | [`Opens`](Statement.lean#L15) | The bound fails if two sets may have the same node. | 12 |
| [`needs_among`](Witness/Small.lean#L71) | [`Opens`](Statement.lean#L15) | The bound fails if the node of a set need not be one of its inputs. | 12 |
| [`needs_few`](Witness/Small.lean#L75) | [`Opens`](Statement.lean#L15) | The bound fails if a set may have one more outside input. | 12 |
| [`roots_meet`](Witness/Small.lean#L45) | [`Opens`](Statement.lean#L15) | Two roots with one input each meet the bound P·2^(k-1) at k = 1. | 12 |
| [`feeds_pin`](Witness/Small.lean#L80) | [`Feeds`](Statement.lean#L11) | Pins: a node feeds the root along inputs inside the set alone, and the outside inputs of a set in a tree. | 8 |

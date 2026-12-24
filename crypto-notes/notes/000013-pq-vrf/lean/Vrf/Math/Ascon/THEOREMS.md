# Theorems of this folder

Design or topic: Ascon's rounds as polynomials.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`table`](Standard.lean#L24) | [`Table`](Statement.lean#L89) | On bits the S-box polynomials are the S-box of SP 800-232 in note 000014. | 20 |
| [`Ascon.strings`](Standard.lean#L29) | [`Strings`](Statement.lean#L92) | States of bits and the standard's strings of 320 bits correspond one to one. | 11 |
| [`layers`](Standard.lean#L61) | [`Layers`](Statement.lean#L97) | On bits the boxes, the linear layer, the constants and each round are those of the standard, on all states. | 85 |
| [`standard`](Standard.lean#L70) | [`Standard`](Statement.lean#L100) | On bits the last n of the twelve rounds are Ascon-p[n] of the standard, and all twelve are the permutation P. | 93 |
| [`inverse`](Main.lean#L106) | [`Inverse`](Statement.lean#L105) | On bits the backward rounds undo the forward ones. | 51 |
| [`callExact`](Main.lean#L148) | [`CallExact`](Statement.lean#L107) | On bits, with z the product of the key's lanes, the constraints of a call hold exactly for the value F(k, h) = P(h + (0, k, 0, 0)) + Λ(0, 0, 0, k) and the true middle state. | 128 |
| [`vector`](Degree.lean#L86) | [`Vector`](Statement.lean#L102) | The permutation P gives the initial state of Ascon-Hash256. | 72 |
| [`meetExact`](Main.lean#L156) | [`MeetExact`](Statement.lean#L109) | On bits, with z the product of the key's lanes, the constraints that meet in the middle hold exactly for the value F(k, h). | 122 |
| [`meet`](Degree.lean#L58) | [`Deg`](Degree.lean#L8) | Along a curve on which the key and z have degree at most d, these constraints have degree at most 81d. | 66 |
| [`call`](Degree.lean#L53) | [`Deg`](Degree.lean#L8) | Along a curve on which the key, z and the middle state have degree at most d, the constraints of a call have degree at most 9d. | 68 |
| [`line`](Witness.lean#L8) | [`DegLane`](Degree.lean#L9) | Witness: a line of lanes has degree at most 1, and the product of two lines at most 2. | 4 |
| [`boxes`](Witness.lean#L13) |  | Pins: over a field with more than two elements a line does not have degree 0, nor the boxes on it degree 1. | 20 |
| [`needs_product`](Witness.lean#L27) |  | Control: at the key 0, the lane z = 1 gives another first state than the product z = 0. | 37 |
| [`Witness.strings`](Witness.lean#L34) |  | Pins: the state of the vector is the string from which Ascon-Hash256 starts, and the first of the twelve rounds is not Ascon-p[1]. | 99 |
| [`vector_F`](Witness.lean#L39) |  | The keyed function on one key and input is that of the reference. | 81 |
| [`chiFwd_bits`](Chi.lean#L31) |  | On bits the rounds in the form of the C and Rust code are the forward rounds. | 42 |
| [`chiBack_bits`](Chi.lean#L35) |  | On bits their backward form is the backward rounds. | 46 |

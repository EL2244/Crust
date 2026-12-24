# Theorems of this folder

Design or topic: The constraints of the Ascon VRF.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`flatSound`](../Proof/Plain.lean#L40) | [`FlatSound`](../Statement/AsconClaims.lean#L16) | For constraints with no further round that force bits, a statement that no string of bits meets fails at each point over the field. | 96 |
| [`constraints`](Proof/Frame.lean#L31) | [`Constraints`](../Statement/AsconClaims.lean#L23) | The constraints have degree 9, force bits, and hold exactly for the witness of a key that opens the public key and gives the value. | 256 |
| [`offsets`](Proof/Frame.lean#L65) | [`Offsets`](../Statement/AsconClaims.lean#L26) | The witness holds the key and starts with its two lanes, which take each value for a share 2^-128 of the keys. | 73 |
| [`framed`](Proof/Frame.lean#L83) | [`Framed`](../Statement/AsconClaims.lean#L29) | A witness shows a key that opens the public key and gives the value, and an honest key has valid witnesses. | 644 |
| [`sets`](Proof/Frame.lean#L104) | [`Sets`](../Statement/AsconClaims.lean#L40) | The crate's three sets meet the premises of the theorems on AES trees, and a counter is a forgery with chance at most 2^-128. | 344 |
| [`rounds`](Proof/Frame.lean#L111) | [`Rounds`](../Statement/AsconClaims.lean#L44) | With hashed trees a round errs with chance 2^-128 at most, for up to 2^128 openings. | 43 |
| [`valid_exists`](Witness/Constraints.lean#L9) |  | Each key has a valid statement. | 137 |
| [`other_value`](Witness/Constraints.lean#L12) | [`Holds`](../../Vole/Statement/Rel.lean#L39) | Under a public key with one opening no string meets the constraints for another value. | 232 |
| [`without_value_gap`](Witness/Constraints.lean#L17) |  | Without the second gap of the value's call each value passes. | 142 |
| [`without_key_gap`](Witness/Constraints.lean#L30) |  | Without the second gap of the key's call each key passes under each public key. | 186 |
| [`fn_pin`](Witness/Constraints.lean#L43) |  | The function is the permutation between two additions of the key. | 114 |
| [`wired_exists`](Witness/Constraints.lean#L49) |  | Each of the crate's sets has orders that are one to one. | 198 |
| [`without_products`](Witness/Products.lean#L44) |  | Without the 64 constraints on products, a string of bits passes for a statement that no key opens. | 201 |
| [`frame_statements`](Witness/Met.lean#L10) |  | In the frame with hashed matrices and in that of the crate, on one input, each key has a statement that its witness meets. | 624 |
| [`flat_met`](Witness/Met.lean#L21) | [`Flat`](../Statement/AsconClaims.lean#L9) | At the shape of the crate's proofs, on one input, the relation is flat and forces bits, a witness whose offset is not zero meets it, the proof has a simulator, and the three sets on bytes are wired. | 512 |
| [`one_opening`](Witness/Met.lean#L30) |  | With zero matrices a public key has one opening, and a statement under it has another value. | 135 |
| [`rounds_met`](Witness/Met.lean#L37) |  | The premises on rounds hold at 9 trees and 112 bits, with the threshold 2^48/9 of 2^64. | 194 |

# Theorems of this folder

Design or topic: Residue masks by Chinese remaindering.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`general`](Proof/General.lean#L142) | [`General`](Statement.lean#L89) | The tables of residue masks are exact for all coprime moduli of the right degrees and all places whose forms multiply. | 187 |
| [`atPlaces_exact`](Main.lean#L6) | [`AtPlaces`](Statement.lean#L120) | With the places of the page they are exact for all moduli coprime to each other and to the small moduli, for b from 8 to 128. | 197 |
| [`exact_sets`](Main.lean#L19) | [`Sets`](Statement.lean#L137) | They are exact at the six parameter sets, with 312 products and challenges of b bits. | 209 |
| [`depths`](Depths.lean#L89) | [`Depths`](Statement.lean#L140) | They are exact for all depths from 7 to 22 with 8 to 128 bits in all, and so at every set that lean.py can choose. | 207 |
| [`exact_ofDepths`](Main.lean#L11) | [`Exact`](../Statement/Protocol.lean#L63) | For other depths one computation on the moduli suffices. | 208 |
| [`irreducible_sets`](Main.lean#L51) |  | The moduli of the groups are irreducible at these sets. | 18 |
| [`words_hold`](Main.lean#L54) | [`Hold`](Words.lean#L27) | Lists of words that pass a check hold exactly these tables. | 258 |
| [`field_pin`](Witness/Pins.lean#L9) |  | The field passes a test vector of GCM. | 69 |
| [`places_pin`](Witness/Pins.lean#L12) |  | The places are those of the page. | 43 |
| [`fit`](Witness/Pins.lean#L23) | [`Fit`](Statement.lean#L77) | The premise of the general theorem holds at the recommended set. | 79 |
| [`short_place`](Witness/Pins.lean#L27) | [`Good`](Statement.lean#L41) | A place with too few forms is refused. | 28 |
| [`twice_place`](Witness/Pins.lean#L33) | [`Good`](Statement.lean#L41) | A place with a repeated form is refused. | 28 |
| [`no_products`](Witness/Pins.lean#L37) | [`Exact`](../Statement/Protocol.lean#L63) | Tables without products are not exact. | 35 |
| [`same_modulus`](Witness/Pins.lean#L47) | [`fits`](Statement.lean#L143) | Two groups with one modulus are refused, and their tables are not exact. | 202 |
| [`zero_form`](Witness/Pins.lean#L63) | [`Exact`](../Statement/Protocol.lean#L63) | Tables with a further product whose form is zero multiply, and are not exact. | 39 |
| [`forms_pin`](Witness/Pins.lean#L68) |  | A weighted sum fixes the forms and their order to those of forms.json. | 31 |
| [`words_met`](Witness/Met.lean#L33) | [`fits`](Statement.lean#L143) | At the depths and moduli of the set with nine groups and 112 bits the moduli fit, and the lists of words computed from them pass the check. | 145 |
| [`heads_tables`](Witness/HeadsSecond.lean#L10) |  | Pins: the claims on the tables, the six sets and what exact means, written out. | 225 |
| [`terms_fit`](Witness/HeadsSecond.lean#L32) |  | Pins: all that is asked of moduli and places. | 40 |
| [`terms_words`](Witness/HeadsSecond.lean#L43) |  | Pins: lists of words that pass the check give each table. | 248 |

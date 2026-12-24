# Theorems of this folder

Design or topic: The database lemma.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`claim`](Main.lean#L3) | [`Claim`](Statement.lean#L65) | If one new random answer gives a list of fewer than N entries a growing property with chance at most δ, and each of m steps of the game's state gives it with chance at most ε, then after N queries, the verifier's included, the verifier's list has the property with chance at most N δ + m ε + b, or (N (sqrt(10 δ) + b) + sqrt(m ε))^2 for a quantum adversary, where b prices the heavy lists on which δ is not asked; depth is not counted. | 177 |
| [`pricedClaim`](Main.lean#L4) | [`PricedClaim`](Priced.lean#L41) | The same bounds hold with the mean c of a cost of the last state in place of m ε, where each step raises the mean cost by at least its chance to win, and with any constant from 4 on in place of 10. | 183 |
| [`sharpClaim`](Main.lean#L5) | [`Sharp`](Priced.lean#L38) | The quantum bound of Vrf.Database.claim holds with 4 in place of 10. | 171 |
| [`games`](Witness/Games.lean#L119) | [`Pinned`](Witness/Games.lean#L19) | Search and collisions are games of the lemma with the textbook chances, cost under 2^-4 at the share 2^-128 and under 2^-72 at 256 bits for 2^60 quantum queries, and one quantum query beats the classical value. | 223 |
| [`controls`](Witness/Controls.lean#L138) | [`HeavyNeeded`](Witness/Controls.lean#L14) | The terms for heavy lists and for steps are needed, one step meets the classical bound exactly, three queries win with chance 77/125, above N δ = 3/5, at a property that is not kept when a list grows, and a step that moves a load makes a list heavy with chance 1/2 where no entry moves it. | 158 |
| [`met`](Witness/Met.lean#L110) | [`Stepped`](Witness/Met.lean#L11) | One step meets all five bounds exactly, as a count or as a cost; search is also a load, for which the quantum bounds give 10 or 4 times N² ε and one quantum query beats the classical value; and the quantum bounds cover each classical program at all counts. | 284 |
| [`sizes`](Witness/Sizes.lean#L54) | [`Beacon`](Witness/Sizes.lean#L11) | A step that draws a beacon wins with chance N/&#124;Y&#124; at most on tables of N entries and for certain on a full one, and two looks meet the classical bound on heavy lists exactly at the top 2. | 125 |

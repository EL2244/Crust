# Theorems of this folder

Design or topic: The crate table-vrf and its chain tree.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`slots`](Main.lean#L6) | [`Slots`](Statement/Trees.lean#L11) | Slot::new accepts the numbers below 2^20 and no other. | 35 |
| [`table_verifies`](Main.lean#L7) | [`Judges`](Statement/Trees.lean#L21) | The table's verifier and parsers return, on all values and bytes, the verdict of the model. | 620 |
| [`table_owns`](Main.lean#L8) | [`Owns`](Statement/Trees.lean#L38) | The table's key generation, evaluation and prover return the model's key, outputs and proofs. | 872 |
| [`table_plays`](Main.lean#L9) | [`Plays`](Statement/Games.lean#L113) | With the table's code honest proofs never fail, a fork gives a collision, and each game has the model's value with a random oracle. | 1545 |
| [`table_secret`](Main.lean#L10) | [`Secret`](Statement/Games.lean#L118) | The table's code meets the model's bounds on the distance to the ideal game and on pseudorandomness, for classical and quantum queries. | 1534 |
| [`chain_verifies`](Main.lean#L11) | [`Places`](Statement/Trees.lean#L57) | Both layouts match slots and positions one to one, and the chain tree's verifier and parsers return the verdict of the model. | 716 |
| [`chain_owns`](Main.lean#L13) | [`Owns`](Statement/Trees.lean#L74) | The chain tree's key generation, evaluation and prover return the model's values, whatever the cache holds. | 983 |
| [`chain_plays`](Main.lean#L14) | [`Plays`](Statement/Games.lean#L146) | With the chain tree's code honest proofs never fail, a fork gives a collision, and each game has the model's value with a random oracle. | 1652 |
| [`chain_secret`](Main.lean#L15) | [`Secret`](Statement/Games.lean#L152) | The chain tree's code meets the model's bounds on the distance to the ideal game and on pseudorandomness. | 1647 |
| [`lottery_terms`](Main.lean#L16) | [`Registers`](Statement/Lottery.lean#L13) | Rates and terms are accepted just when the model has them, and both searches for a gap give the model's gap. | 861 |
| [`lottery_verifies`](Main.lean#L17) | [`Verifies`](Statement/Lottery.lean#L32) | The lottery's verifier accepts just the tickets that the model accepts, if it holds the window's beacons, and none otherwise. | 2101 |
| [`lottery_owns`](Main.lean#L19) | [`Owns`](Statement/Lottery.lean#L64) | The owner finds the model's candidates in order, passes over none, and claims them as the model does. | 1879 |
| [`lottery_runs`](Main.lean#L20) | [`Runs`](Statement/LotteryGames.lean#L37) | The calls composed for one slot return, and give the model's key, claim, candidate and verdict. | 2753 |
| [`lottery_plays`](Main.lean#L21) | [`Plays`](Statement/LotteryGames.lean#L69) | The games on false tickets, forks, bias and secrecy have the model's values when the code plays them. | 2938 |
| [`lottery_safe`](Main.lean#L22) | [`Safe`](Statement/LotteryGames.lean#L75) | False tickets and forks with the code meet the model's bounds, for classical and quantum queries. | 2748 |
| [`lottery_fair`](Main.lean#L23) | [`Fair`](Statement/LotteryGames.lean#L81) | An owner's gain over ideal lotteries, before the code's verifier, meets the model's bound. | 2117 |
| [`lottery_secret`](Main.lean#L24) | [`Secret`](Statement/LotteryGames.lean#L87) | The lottery's code meets the model's bound on the distance to the ideal game. | 2220 |
| [`table_page`](Main.lean#L25) | [`Page`](Statement/Games.lean#L122) | The table's code meets the model's bounds on bias, and the page's figures for secrecy at up to 2^40 keys whose salts differ. | 1552 |
| [`chain_page`](Main.lean#L26) | [`Page`](Statement/Games.lean#L155) | The chain tree's code meets the model's bounds on bias, and the page's figures for secrecy at up to 2^40 keys. | 1662 |
| [`derived`](Main.lean#L27) | [`Equalities`](Statement/Derived.lean#L13) | Values of the public types are equal just when all their fields are, with rates as ratios, slots are ordered as numbers, and a clone is the value itself. | 502 |
| [`constants`](Proof/Constants.lean#L5) | [`Constants`](Statement/Constants.lean#L6) | There are 2^20 slots, and keys and proofs have 48 and 656 bytes in the table, 32 and 352 in the chain tree, and lottery keys 32. | 51 |
| [`table_calls`](Pins.lean#L48) |  | Pin: for all outside calls, the table's code in the games gives the keys, outputs, proofs and verdicts that the crate's calls return. | 1116 |
| [`chain_calls`](Pins.lean#L74) |  | Pin: for all outside calls, the chain tree's code in the games gives the keys, outputs, proofs and verdicts that the crate's calls return. | 1221 |
| [`lottery_calls`](Pins.lean#L134) |  | Pin: for all outside calls, the lottery's keys, claims and verdicts in the games are those that the crate's calls return. | 2563 |
| [`reached`](Pins.lean#L159) |  | The premises of the pin on claims hold under each hash, and the owner's calls reach a candidate wherever the model has one. | 1598 |
| [`lottery_games`](Pins.lean#L191) |  | Pin: for all outside calls, the lottery's four games read the keys, claims and verdicts of the code. | 2667 |
| [`games`](Pins.lean#L217) |  | Pin: the claims on the games of the trees speak of the scheme that has the code's four calls. | 495 |
| [`met`](Witness.lean#L89) | [`Computes`](Statement/Calls.lean#L31) | For every hash there are outside calls that compute it. | 169 |
| [`spells`](Witness.lean#L103) |  | The maps from points to strings are one to one, and messages are a finite type. | 43 |
| [`supplied`](Witness.lean#L111) |  | For all beacons of the model and each slot, the crate can be handed beacons that agree with them and cover the slot. | 51 |
| [`honest`](Witness.lean#L120) |  | On the crate's own SHA-256 honest proofs verify, and honest tickets do unless points that the seed fixes collide. | 4617 |
| [`tiny_verify`](Witness.lean#L134) |  | The model accepts a ticket at each allowed rate that admits its value and at no other, which the control on rates uses. | 147 |
| [`table_must_climb`](Witness.lean#L151) |  | Control: a verifier that does not climb the path fails the claim. | 205 |
| [`chain_must_place`](Witness.lean#L161) |  | Control: a verifier that reads the slot under the other layout fails the claim. | 388 |
| [`lottery_must_rate`](Witness.lean#L181) |  | Control: a verifier that takes the cap for the rate fails the claim. | 1811 |

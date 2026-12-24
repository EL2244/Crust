# Theorems of this folder

Design or topic: The crate ascon-vrf.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`parses`](Main.lean#L4) | [`Parses`](Statement.lean#L66) | Proofs and public keys are accepted just when the model decodes them, and the errors are the stated ones. | 922 |
| [`verifies`](Main.lean#L5) | [`Verifies`](Statement.lean#L89) | On all bytes and at the three parameter sets, the verifier returns the model's verdict and output. | 9610 |
| [`generates`](Main.lean#L6) | [`Generates`](Statement.lean#L94) | A key made from 33 uniform bytes has the law of the model's key. | 2065 |
| [`evaluates`](Main.lean#L7) | [`Evaluates`](Statement.lean#L101) | Evaluation returns the model's output. | 1765 |
| [`proves`](Main.lean#L8) | [`Proves`](Statement.lean#L104) | Under a generated key the prover returns the model's proof, and it panics just when the model has none. | 10770 |
| [`reparses`](Main.lean#L9) | [`Reparses`](Statement.lean#L109) | The parser gives back the proof that the prover returns. | 9657 |
| [`fits`](Main.lean#L10) | [`Fits`](Statement/Games.lean#L68) | At each table the scheme made of the crate's calls has the laws of the model, and each generated key runs the crate's prover. | 11789 |
| [`pins`](Main.lean#L11) | [`Pins`](Statement/Games.lean#L55) | For all outside calls, each part of that scheme is what the crate's call returns. | 11736 |
| [`carries`](Main.lean#L12) | [`Means`](Statement/Games.lean#L27) | The games with random oracles and ideal ciphers are the means, over the tables, of the games played with the crate. | 12076 |
| [`unique`](Main.lean#L13) | [`Unique`](Statement/Games.lean#L106) | Under any key, against classical and quantum owners, the crate's outputs are unique and unbiasable with the bounds of the model. | 11977 |
| [`correct`](Main.lean#L14) | [`Accepts`](Statement/Games.lean#L118) | At each table a proof that the prover returns is accepted, and the prover panics with chance at most 2^-1044. | 11877 |
| [`hides`](Main.lean#L15) | [`Hides`](Statement/Games.lean#L128) | The crate is pseudorandom up to the error of the proof and the listing game, with the figure and the counts of the model. | 12183 |
| [`one_function`](Main.lean#L16) | [`OneFunction`](Statement/Sets.lean#L14) | Keys, outputs and true outputs do not depend on the parameter set. | 2073 |
| [`pinsAll`](Main.lean#L17) | [`PinsAll`](Statement/Users.lean#L35) | Where a request names the set, each part of the scheme is what the crate's call returns at that set, has the law of the model, and each generated key runs the crate's prover. | 11820 |
| [`carriesAll`](Main.lean#L18) | [`MeansAll`](Statement/Users.lean#L23) | The model's game of pseudorandomness under all sets is the mean, over the shared tables, of the games played with the crate. | 11926 |
| [`hidesAll`](Main.lean#L19) | [`HidesAll`](Statement/Users.lean#L53) | The crate is pseudorandom for m users who prove under any of the three sets, with the bound and the figure of the model and the counts of the reduction. | 12375 |
| [`constants`](Proof/Constants.lean#L63) | [`Constants`](Statement/Constants.lean#L23) | The three parameter sets are listed with Recommended as default, keys have 33 and 56 bytes, values are equal just when all their fields are, and a clone is the value itself. | 276 |
| [`computes_met`](Witness.lean#L42) |  | For all tables there are outside calls that compute them. | 140 |
| [`honest_accepted`](WitnessRuns.lean#L31) |  | At some tables the crate makes a key, proves, and accepts its proof. | 10526 |
| [`trusting_fails`](WitnessRuns.lean#L70) |  | A verifier that accepts every decoded proof does not return the model's verdict. | 1557 |
| [`each_reads`](WitnessPins.lean#L12) |  | A claim for each family of outside calls holds at some family that computes the tables. | 151 |
| [`careless_loses`](WitnessPins.lean#L16) |  | With a verifier that takes the proof for the output, the mean chance of a fork is 1. | 11755 |
| [`unique_small`](WitnessPins.lean#L72) |  | After 2^64 classical calls or 2^32 quantum queries in sequence, a wrong output or a fork of the crate's verifier has chance at most 2^-61. | 11949 |
| [`gaps_small`](WitnessPins.lean#L86) |  | An honest proof of the crate is missing or refused with chance at most 2^-1044. | 11860 |
| [`hides_small`](WitnessPins.lean#L90) |  | After 2^64 calls and 2^32 requests, a tester gains at most 2^-65 beyond the listing game. | 12149 |
| [`shared_met`](WitnessUsers.lean#L11) |  | For all shared tables, one module of outside calls computes the tables of the three sets. | 148 |
| [`hidesAll_small`](WitnessUsers.lean#L28) |  | With 2^32 users, after 2^64 calls and 2^32 requests under any sets, a tester gains at most 2^-65 beyond the listing game. | 12342 |
| [`hidesAll_reads`](WitnessUsers.lean#L34) |  | The bound for all numbers at lists of 4 guesses a query, and the counts of the reduction. | 12363 |

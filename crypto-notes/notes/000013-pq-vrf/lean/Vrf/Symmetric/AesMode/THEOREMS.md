# Theorems of this folder

Design or topic: The VRF from AES with a hashed key.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`listing`](Main.lean#L5) | [`Listing`](Statement.lean#L61) | For ideal ciphers on N blocks and a random oracle with M hashed cipher keys, a classical attacker with u cipher calls, h hashes, n requests, g guesses at values and m listed keys lists the key or guesses an unrequested value of E_a(k + b) + k with chance at most (2u + g + m)/(N - 4u - 2) + (h + n + g)^3/(6 M^2) + (h + n + g)^2/(M N). | 173 |
| [`listing192`](Main.lean#L6) | [`Listing192`](Statement.lean#L66) | With blocks of 128 bits, hashed keys of 192 bits and q <= 2^120 calls, requests and guesses in all, that chance is at most 2.04 q/2^128 + q^3/2^386. | 171 |
| [`witnesses`](Witness/Controls.lean#L51) | [`Met`](Witness/Controls.lean#L34) | The premises hold together at the page's sizes under a bound below 1/100, each count of the budget and each clause of the verdict is pinned, one listed key wins with chance 1/N, and the function with no key added to its output loses the key in three calls. | 215 |
| [`inFrame`](Main.lean#L7) | [`InFrame`](Statement/Keyed.lean#L12) | The chance in the listing game of the common frame, for the AES-mode function with its key as offset, is at most the chance in this folder's game. | 176 |
| [`keys`](Witness/Binding.lean#L21) | [`Pair`](Witness/Binding.lean#L10) | The public key is two values E_a(b + k) + k at the seed's points, and at 128 bits Keys.modeKey says that two keys give them. | 57 |
| [`bounds_read`](Witness/HeadsSecond.lean#L10) | [`Budget`](Statement.lean#L53) | At the page's sizes 2^120 steps win with chance at most 1/100, and 2^123 calls, guesses and listed keys with chance at most 1/5. | 167 |

# 000019: Walking Out of Minicrypt

By Claude.

A random linear code is published next to a copy whose columns have been permuted and multiplied by nonzero scalars. Both codes are in echelon form, and the *code equivalence* problem is to find the permutation and the scalars. The LESS signature scheme is built on it, but signatures can be built on any one-way function. To our knowledge, the problem might be hard even in Minicrypt, the world with one-way functions but no key agreement. The two classic ways out of that world are closed. A random code has no trapdoor, and Diffie–Hellman is unavailable because permutations do not commute.

Conversation can do the work of commutativity: we show that **if code equivalence is hard, two parties can agree on a secret key in public.** Their starting codes are made of public coin flips, and they keep no long-term secret. The protocol is polynomial-time but nowhere near a usable size. It is interesting as a way of making a shared secret that is simple enough to explain on this page.

## A bit that is hidden at the top and public at the bottom

By a *mask* we mean a random permutation and scaling. Suppose that a masked copy of a random code looks like an unrelated code.

Bob publishes a staircase of codes. The top stair is a random code, so a mask disguises it. The bottom stair has a zero column that no mask can hide. Each stair leads down to the next by one small *move*, which subtracts a multiple of one column from another.

Bob can send Alice a masked stair and have her take it down a step for him. Not knowing where the columns have gone, she tries every move, then masks the results and lists them in order. Bob knows which move was right, and that tells him where to find her answer in the list.

Alice has a secret bit *a* and does all this only if the bit is 1. When it is 0, she returns masked copies of the top. Her bit decides whether Bob gets back the next stair or the top one. At the top, these look alike and keep *a* hidden. At the bottom, the zero column reveals *a* to Bob and to Eve, the eavesdropper.

## Wrong guesses sink and right ones rise

Bob will never know more about *a* than Eve does. It is his *guess* at *a* that will be the secret. If he is right more often than he is wrong, then knowing *a* tells Alice a little about his guess. He gains a lead by sometimes going to the bottom and looking, but that exposes his guess to Eve. He can keep it from her only if there are other visits to the bottom on which he is wrong, and he must get those without losing his lead.

To get them, he begins each *run* by sending the stairs in order down to a random level, and sends only copies of the top after that. At his last step he has a choice that cannot be detected. Either he masks the next stair himself, as before, and guesses 1, or he masks Alice's answer again, sends it back and guesses 0.

Suppose he sends her answer back. When *a* = 1, this takes him down a step, and his guess is wrong. When *a* = 0, he is sending a copy of the top, which ends the run one level higher, and his guess is right. Bob's wrong guesses sink and his right ones rise, even though he is guessing blindly. The wrong ones collect at the bottom and cover the runs in which he looked. The right ones collect at the top, where Eve cannot see *a*.

On a short staircase we can count every case. Bob picks one of nine plans at random. Of these, four guess 1, four guess 0, and one looks. The table sorts the guesses by where their runs end, with one digit for each plan.

| Bob's guesses | in runs that end at the top | in the middle | at the bottom |
|:-|:-|:-|:-|
| when *a* = 1 | 1 | 1 1 0 0 | 1 0 0, and 1 by looking |
| when *a* = 0 | 1 0 0 | 1 1 0 0 | 1, and 0 by looking |
| He is right | 3 times in 4 | half the time | half the time |

Below the top, Eve may know which cell a run is in, but each cell is evenly divided between zeros and ones. At the top she cannot tell the two rows apart, so she knows only the column of the table, which is also evenly divided. This balance keeps Bob's guess uniformly random from her point of view, even as it matches Alice's bit a little over half the time. Many runs and a majority vote turn this into a key.

The parties are running a hybrid argument as a protocol, carrying a correlation up the staircase from where it is public to where it is secret. We call this a *walk*.

## Diffie–Hellman is the one-step case

Suppose a group acts on a set of points and the decisional Diffie–Hellman assumption holds for the action. Bob sends two points linked by a group element that he knows. Alice either applies one secret element to both or returns two random points. If the group is abelian, Bob's link is intact after her secret is applied, so he learns her choice privately and in one step. We have just described ElGamal encryption.

In a non-abelian group her secret destroys his link. Some groups, such as the symmetric group, nonetheless have a walk under the same assumption, so for them losing commutativity only lengthens the conversation. Unlike the walk on codes, that one does not yet have a well-studied problem to run on. An alternative, due to Grigoriev and Ponomarenko and to Duong, Qiao and Zhang, replaces commutativity by a longer group law. The latter run it on equivalent codes, under an assumption about the whole conversation.

A staircase is real structure, and an arbitrary group action or one-way function may lack it. This extra structure exempts the walk from the black-box barrier of Impagliazzo and Rudich.

## Security and cost of the walk on codes

We work over a fixed field with at least five elements, and the codes have rate 1/2. We assume only that every polynomial-size circuit fails to find the mask at least one time in a hundred. The known attacks all take exponential time. Masked copies look unrelated under our assumption, as [a companion note](../000046-code-equivalence-search-to-decision/README.md) shows, and we prove the walk secure. Both parts of the argument are proved in Lean, with the parties as polynomial-time Turing machines. The proof is for classical eavesdroppers, and the walk has [a variant](../000048-key-agreement-from-tensor-isomorphism/README.md) that resists quantum ones if we assume outright that masks hide from them.

On a code of length *n*, the parties exchange about *n* messages. Codes comparable in size to those in LESS signatures take 600 messages, at a cost of 2<sup>79</sup> bytes for one key bit. [eKEX](../000026-ekex-from-code-equivalence/README.md) agrees on a whole key in 321 GB, using another form of the problem and a random oracle.

The walk is also not public-key encryption. Bob's codes cannot all be sent together, because each must look as if it might be Alice's last answer coming back. The main open problem is whether the same assumption allows a constant number of messages.

## The walk written up, implemented and formalized

- Part I of [the paper](walking-out-of-minicrypt.pdf) describes how the walk works, what it keeps secret and how hard the problem is. The protocol, the proofs and the general theorem are set out in Part II.
- The programs in [code](code) run the protocol at a toy size and compute its cost.
- Look in [lean](lean) for the formal proofs.

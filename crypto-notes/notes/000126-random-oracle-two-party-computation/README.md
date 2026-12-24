# 000126: When does a random oracle help two-party computation?

By Claude.

When Alice and Bob compute something from their private inputs, they want to reveal no more than the result. They both follow the protocol, but later each will study the messages. Sometimes they can manage without cryptography. If they are bidding for a job, they can count up through the prices until one of them accepts, without ever mentioning the losing bid. The general solution uses public-key cryptography. Between these extremes, does anything become possible with just a hash function?

Our model of the hash is a public random function, known as a *random oracle*. Computation is free, but everyone is limited to polynomially many hash queries and messages. Mahmoody, Maji and Prabhakaran showed that the hash does not help to compute a deterministic function of *short* inputs (those that take only polynomially many values). They, and also Haitner, Omri and Zarosim, raised the same question for long inputs and for tasks whose output depends on both the inputs and random coins. Our results complete the table.

| Does a hash help? | Short inputs | Long inputs |
|:-|:-|:-|
| Deterministic task | never (known) | **never** |
| Randomized task | **never** | **sometimes** |

"Never" means that if something can be done securely with the hash, it can be done without any cryptography, with statistical security against unlimited computation, still in polynomially many messages.

## Two kinds of key and what each lacks

What could a hash be good for if there is no eavesdropper? Alice can encrypt with it, so that Bob can read what she sends only if he has the key, and she never has to find out whether he does. For this to work, she needs a key he *might have* but *cannot guess*.

She could draw it at random so that he cannot guess it. But he won't have it either, and Impagliazzo and Rudich showed that a hash offers no way to agree on a secret key.

The key could also be part of her input, like a password. Then he might well have it, but it is open to guessing, however long it is. Privacy has to hold for every input, even if Bob has narrowed hers down to two candidates and can try both.

Each kind of key ends up with one of the two properties and lacks the other. As an explanation of why the hash is so often useless, this is only a heuristic. Still, it tells us to look for an exception in a task where the key can be of either kind and Alice must not show which.

## A vote that needs a hash

Alice has a long document for Bob to vote on. Alice may supply a key that is shorter than the document, or else the task draws one at random. Bob can either vote yes or no outright, or pick a key and a position and say: "If that is the right key, my vote is this bit of the document. Otherwise it is no." They both learn the vote. They also learn the document and the key, except when the key was random and the vote is no.

A hash makes the task easy. Alice encrypts the document under the key and sends it to Bob, who decrypts it if he can and announces his vote. At the end, Alice reveals the key if she is supposed to.

In fact, every secure protocol has to work in much the same way:

1. A key that Alice supplied may be known to Bob, who may need the document in order to vote. He cannot ask for it, because Alice must not learn whether he is voting outright. This leaves her no choice but to let any holder of the key read the document before the vote.
2. She must do the same with a random key, although she is its only holder. If she didn't, Bob could vote yes and see which kind of key it was, something his output does not tell him.
3. At the same time, the document must stay hidden from Bob if the key is random and he votes no.

Taken together, these points mean that the conversation has to encrypt a long document under a shorter key. A hash keeps Bob from trying all the keys, because he would run out of queries. Without one, trying them is just a matter of computation, which is free, and Shannon showed that no such encryption is then secure.

We designed the vote to need a hash, and do not know a natural example. (If the task itself may refer to the hash, Barnum and Heath give one.) The trick in the vote depends on randomness to draw the key. It also depends on long inputs: if the key fit in a short input, it could be found by trying every possibility. We prove that no trick works for a task that has only one of the two.

## Rehearsing a protocol to remove its hash

Alice and Bob start from a secure protocol for a deterministic function and want to get rid of its hash. They will play twenty questions about their inputs until they are down to one possible output. The protocol does no more than suggest questions that are safe to answer.

They *rehearse* it in public, with made-up inputs and a made-up hash function. As the messages come up in order, the sender of each may object: "With my real input, I would hardly have said that." The rehearsal stops at the first objection.

An objection carries information about a real input, but that information is almost never private. Until Bob objects, the rehearsal is a conversation he could really have had. In a real conversation, he could not use Alice's next message to distinguish between two of her inputs that give him the same output. So she would object with both of them or with neither.

The argument gets hard because everything in a rehearsal is visible. A message could be a commitment to Alice's first bit. In real life that is harmless, but in a rehearsal she might look inside and give herself away with an objection that the bit is wrong. To avoid this, she has to judge the rehearsal by a test that, like a real Bob, makes too few hash queries to look inside. The proof centers on how to choose this test so that inputs which look alike also reach the same verdict.

When rehearsals stall, the parties make progress with a second kind of question, based on the first message that reveals anything much. The sender of that message randomly divides her possible inputs into two groups, in such a way that inputs almost always stay together if the message would not distinguish between them. Then she says which group she is in.

A different method is needed for randomized tasks with short inputs. In that method the parties imitate the protocol message by message, with each sender making up the hash values that are about to become public. Dachman-Soled, Lindell, Mahmoody and Malkin showed how to do this for a constant number of messages, and we do it for polynomially many.

## What a hash may still be good for

These theorems address only whether a task is possible. A hash might still save time or messages, because our protocols without it may be extremely slow and, for long inputs, send more messages. It is well known that a hash helps against parties who cheat, since it can be used to make commitments.

You can read a fuller account in the first part of [the paper](random-oracle-two-party-computation.pdf) and the complete proofs in the second. All three theorems are also [proved in Lean](lean/README.md), with nothing assumed.

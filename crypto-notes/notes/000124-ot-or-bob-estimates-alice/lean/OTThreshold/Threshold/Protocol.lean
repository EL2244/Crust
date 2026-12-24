import Shared.Cryptography.Definitions.Attackers
import OTThreshold.Background.Sources

/-! # The protocol Amp

Each step is described by what it does to a source. Local noise and XOR make the ratios `a / α` and `b / α` tiny,
distillation raises the correlation, the step of Crépeau and Kilian gives a weak OT, and three reductions make it strong.

The paper estimates the correlation, so as to distil to the right depth. Here the parties try every depth and let all the
resulting weak OTs vote. At a wrong depth the weak OT is still private, and its vote is no worse than a coin toss. A step
that fails says so in its output, so nothing ever aborts. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity Source
open Cryptography (Str)

variable {ι : Type}

/-! ## Making both ratios tiny -/

/-- Whether each party flips its bit, as a function of a constant number of private coins. -/
structure LocalNoise where
  coins : ℕ
  alice : Str coins → F2
  bob : Str coins → F2

def addNoise (N : LocalNoise) (S : Source F2 F2) : Source F2 F2 :=
  S.prod (coins (Str N.coins)) |>.map (fun (x, r) => x + N.alice r) fun (y, r) => y + N.bob r

/-- Each party takes the XOR of its bits in `j` samples. -/
def xorSamples (j : ℕ) (S : Source F2 F2) : Source F2 F2 :=
  S.iid (Fin j) |>.map (fun x => ∑ i, x i) fun y => ∑ i, y i

/-! ## Distillation -/

/-- A bit, or `none` if the attempt to make it has failed. -/
abbrev Attempt := Option F2

/-- The XOR of two attempts, which fails if either has failed. -/
def plus (a b : Attempt) : Attempt := Option.map₂ (· + ·) a b

/-- The samples `(i, 0)` and `(i, 1)` form a pair, and this is the XOR of a party's bits in each pair. -/
def parities (x : ι × F2 → Attempt) (i : ι) : Attempt := plus (x (i, 0)) (x (i, 1))

/-- A party's first bit in the first pair for which the announcements `a` and `b` agree. -/
def keep (x : Fin 8 × F2 → Attempt) (a b : Fin 8 → Attempt) : Attempt :=
  Fin.findSome? fun i => if plus (a i) (b i) = some 0 then x (i, 0) else none

/-- One level of distillation. Both parties announce their parities in eight pairs of samples. The announcements agree when
the two samples of a pair have the same noise, and the parties keep one sample of the first such pair. -/
def distill (S : Source Attempt Attempt) : Source Attempt Attempt :=
  S.iid (Fin 8 × F2)
    |>.talk (fun x y => (parities x, parities y))
    |>.map (fun (x, a, b) => keep x a b) fun (y, a, b) => keep y a b

/-! ## From a noisy channel to a weak OT -/

/-- The pair `j` is erased if `erased j = some 1`. If exactly one of the two pairs is erased, this is the other. -/
def unerased (erased : F2 → Attempt) : Option F2 := if plus (erased 0) (erased 1) = some 1 then erased 0 else none

/-- Bob compares his parities with those that Alice has announced. A mismatch erases the pair. -/
def goodPair (y : F2 × F2 → Attempt) (a : F2 → Attempt) : Option F2 := unerased fun j => plus (a j) (parities y j)

/-- The step of Crépeau and Kilian. Alice announces her parities in two pairs of samples, and Bob says whether exactly one
pair is erased. If so, her first bits in the two pairs are the messages, and his choice is the pair that is not erased. If
not, both parties output random bits. -/
def crepeauKilian (S : Source Attempt Attempt) : Source Sent Received :=
  (S.iid (F2 × F2)).prod (coins Sent)
    |>.talk (fun (x, _) _ => parities x)
    |>.talk (fun _ ((y, _), a) => (goodPair y a).isSome)
    |>.map (fun (((x, r), _), usable) => bif usable then fun j => (x (j, 0)).getD 0 else r)
      fun (((y, r), a), _) => (goodPair y a).elim (r 0, r 1) fun c => (c, (y (c, 0)).getD 0)

/-- The weak OT that results from `depth` levels of distillation. -/
def weakOT (depth : ℕ) (S : Source F2 F2) : Source Sent Received := crepeauKilian (distill^[depth] (S.map some some))

/-! ## Reducing the error and the two advantages -/

/-- Bob picks a new choice `c`, and tells Alice in which of the samples to swap her bits so that his choice is `c` in all. -/
def align [Finite ι] (T : ι → Source Sent Received) : Source (ι → Sent) (F2 × (ι → F2)) :=
  (pi T).prod (coins F2)
    |>.talk (fun _ (received, c) i => c + (received i).1)
    |>.map (fun ((sent, _), swap) i j => sent i (j + swap i)) fun ((received, c), _) => (c, fun i => (received i).2)

/-- The bit that occurs more often. -/
def vote [Fintype ι] (b : ι → F2) : F2 := if Fintype.card ι < 2 * (Finset.univ.filter fun i => b i = 1).card then 1 else 0

/-- Alice sends two new bits through each of the samples, and Bob decodes by majority. This lowers the error. -/
def majority [Fintype ι] (T : ι → Source Sent Received) : Source Sent Received :=
  (align T).prod (coins Sent)
    |>.talk (fun (sent, m) _ i j => m j + sent i j)
    |>.map (fun ((_, m), _) => m) fun (((c, bits), _), masked) => (c, vote fun i => masked i c + bits i)

/-- R-Reduce: the messages are XORs of the messages in `n` samples. This lowers the receiver's advantage. -/
def reduceR (n : ℕ) (T : Source Sent Received) : Source Sent Received :=
  align (fun _ : Fin n => T) |>.map (fun sent j => ∑ i, sent i j) fun (c, bits) => (c, ∑ i, bits i)

/-- S-Reduce: the choice is the XOR of the choices in `n` samples. This lowers the sender's advantage. -/
def reduceS (n : ℕ) (T : Source Sent Received) : Source Sent Received :=
  (T.iid (Fin n)).prod (coins Sent)
    |>.talk (fun (sent, m) _ => (m 0 + ∑ i, sent i 0, fun i => m 0 + m 1 + (sent i 0 + sent i 1)))
    |>.map (fun ((_, m), _) => m)
      fun ((received, _), d₀, d) => (∑ i, (received i).1, d₀ + ∑ i, ((received i).2 + (received i).1 * d i))

/-! ## The whole protocol -/

/-- Amp. It takes the XOR of `xors` noisy samples, makes `votes` weak OTs at each depth from `0` to `depth`, and applies
each of R-Reduce and S-Reduce to `copies` samples. -/
def amp (N : LocalNoise) (xors depth votes copies : ℕ) (S : Source F2 F2) : Source Sent Received :=
  reduceS copies <| reduceR copies <| majority fun i : Fin (depth + 1) × Fin votes =>
    weakOT i.1 <| xorSamples xors <| addNoise N S

end OTThreshold.Amp

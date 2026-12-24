import Vrf.Select.Statement.Select
/-! # Expansion from a digest (designs/d-symmetric/proofs.md, section 2)

A digest in D is expanded to a string in Y. L c s is the set of strings that are lucky in the context c for the digest s.
It is fixed before the expander is drawn. -/
noncomputable section
namespace Vrf.Select
open Classical Common Function
variable {Ω C D Y : Type}

/-- In some context, more than the share r of the digests expand to a lucky string. -/
def Crowded [Fintype D] (L : C → D → Set Y) (r : ℝ) (str : D → Y) : Prop :=
  ∃ c, r * Fintype.card D < (Finset.univ.filter fun s => str s ∈ L c s).card
/-- Each lucky set holds the share ε at most of all strings. -/
def Thin [Fintype Y] [Nonempty Y] (L : C → D → Set Y) (ε : ℝ) : Prop := ∀ c s, Core.mass (unif Y) (L c s) ≤ ε
/-- Chernoff's value for n trials of chance r each, at the excess δ. -/
def tail (δ r n : ℝ) : ℝ := Real.exp (-(δ ^ 2 * r * n / (2 + δ)))
/-- Counter mode: the cipher under the key s, on the blocks ctr i. -/
def counterMode {ι B : Type} (ctr : ι → B) (π : D → Equiv.Perm B) (s : D) : ι → B := fun i => π s (ctr i)

/-- **The expansion lemma, by a hash.** The expander is a random function. -/
def ExpandHash : Prop := ∀ (C D Y : Type) [Fintype C] [Fintype D] [Fintype Y] [Nonempty Y] (L : C → D → Set Y) (ε δ : ℝ),
  0 ≤ δ → 0 ≤ ε → Thin L ε → Core.mass (unif (D → Y)) {H | Crowded L ((1 + δ) * ε) H} ≤ Fintype.card C * tail δ ε (Fintype.card D)
/-- The same for an expander whose points pt s lie among other points of random oracles, as the chain lemma takes it. -/
def ExpandPoints : Prop := ∀ (C D X Y : Type) (V : X → Type) [Fintype C] [Fintype D] [Fintype X] [∀ x, Fintype (V x)]
  (ν : (x : X) → PMF (V x)) (pt : D → X) (read : (s : D) → V (pt s) → Y) (L : C → D → Set Y) (ε δ : ℝ), 0 ≤ δ → 0 ≤ ε →
  Injective pt → (∀ c s, mean (ν (pt s)) (fun v => ind (read s v ∈ L c s)) ≤ .ofReal ε) →
  Core.mass (tables ν) {g | Crowded L ((1 + δ) * ε) fun s => read s (g (pt s))} ≤ Fintype.card C * tail δ ε (Fintype.card D)
/-- **The expansion lemma, by an ideal cipher.** With l distinct blocks out of N, κ is any number with κ (1 - l²/(2N)) ≥ 1. -/
def ExpandCipher : Prop := ∀ (C D ι B : Type) [Fintype C] [Fintype D] [Fintype ι] [Fintype B] [Nonempty B] (ctr : ι → B)
  (L : C → D → Set (ι → B)) (ε δ κ : ℝ), 0 ≤ δ → 0 ≤ ε → 0 ≤ κ → Injective ctr → Thin L ε →
  1 ≤ κ * (1 - (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card B)) →
  Core.mass (unif (D → Equiv.Perm B)) {π | Crowded L ((1 + δ) * (κ * ε)) (counterMode ctr π)} ≤
    Fintype.card C * tail δ (κ * ε) (Fintype.card D)
/-- The points of the hash and the blocks of the cipher may follow the context and the digest, as under a salt. -/
def ExpandEach : Prop := ∀ (C D : Type) [Fintype C] [Fintype D] (ε δ : ℝ), 0 ≤ δ → 0 ≤ ε →
  (∀ (X Y : Type) (V : X → Type) [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x)) (pt : C → D → X)
    (read : (c : C) → (s : D) → V (pt c s) → Y) (L : C → D → Set Y), (∀ c, Injective (pt c)) →
    (∀ c s, mean (ν (pt c s)) (fun v => ind (read c s v ∈ L c s)) ≤ .ofReal ε) →
    Core.mass (tables ν) {g | ∃ c, Crowded (fun _ : Unit => L c) ((1 + δ) * ε) fun s => read c s (g (pt c s))} ≤
      Fintype.card C * tail δ ε (Fintype.card D)) ∧
  ∀ (ι B : Type) [Fintype ι] [Fintype B] [Nonempty B] (ctr : C → D → ι → B) (L : C → D → Set (ι → B)) (κ : ℝ), 0 ≤ κ →
    (∀ c s, Injective (ctr c s)) → Thin L ε → 1 ≤ κ * (1 - (Fintype.card ι : ℝ) ^ 2 / (2 * Fintype.card B)) →
    Core.mass (unif (D → Equiv.Perm B))
      {π | ∃ c, Crowded (fun _ : Unit => L c) ((1 + δ) * (κ * ε)) fun s => counterMode (ctr c s) π s} ≤
      Fintype.card C * tail δ (κ * ε) (Fintype.card D)
/-- In numbers: digests of 256 bits, ε ≥ 2^-150, at most 2^20 blocks of 128 bits. A context fails with chance
exp(-2^64). With at most 2^(2^60) contexts, all hold but for exp(-2^63). -/
def ExpandAt : Prop := ∀ (C D : Type) [Fintype C] [Fintype D] (ε : ℝ), Fintype.card D = 2 ^ 256 → 1 / 2 ^ 150 ≤ ε →
  let b := Fintype.card C * Real.exp (-2 ^ 64)
  (Real.logb 2 (Fintype.card C) ≤ 2 ^ 60 → b ≤ Real.exp (-2 ^ 63)) ∧
  (∀ (Y : Type) [Fintype Y] [Nonempty Y] (L : C → D → Set Y), Thin L ε →
    Core.mass (unif (D → Y)) {H | Crowded L ((1 + 1 / 2 ^ 19) * ε) H} ≤ b) ∧
  ∀ (ι B : Type) [Fintype ι] [Fintype B] [Nonempty B] (ctr : ι → B) (L : C → D → Set (ι → B)), Fintype.card ι ≤ 2 ^ 20 →
    Fintype.card B = 2 ^ 128 → Injective ctr → Thin L ε →
    Core.mass (unif (D → Equiv.Perm B)) {π | Crowded L ((1 + 1 / 2 ^ 19) * ε) (counterMode ctr π)} ≤ b
/-- What the lemma gives to the planting, selection and chain lemmas: under an expander that is not crowded, a uniform digest is lucky with
chance r at most, in each context. -/
def ExpandShare : Prop := ∀ (C D Y : Type) [Fintype D] [Nonempty D] (L : C → D → Set Y) (r : ℝ) (str : D → Y),
  ¬ Crowded L r str → ∀ c, mean (unif D) (fun s => ind (str s ∈ L c s)) ≤ .ofReal r
end Vrf.Select

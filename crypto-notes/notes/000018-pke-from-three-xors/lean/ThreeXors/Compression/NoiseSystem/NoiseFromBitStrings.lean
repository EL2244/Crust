import ThreeXors.Compression.Noise.BiasOfNoise
import ThreeXors.Compression.Noise.CircuitsForNoiseVector
import ThreeXors.ThinTables.Tables.SamplingThinSpaces

/-! # Sampling the noise

The paragraph "Noise" in the proof of Proposition 13.16. If the spaces of the given and hidden tables are spanned by few
large windows, then the noise can be sampled from a short string, with a small circuit for each entry
(`exists_noise_sampler`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Chart

open Pke.Keys

variable {X G : Type} [Fintype G] {A B : Chart X G} {g₀ : G} {a c d s : ℕ}

section Circuits
variable {α : Type} [Bits α] {T : α → Tables A B} {x : X → F2}

/-- If one entry of each table costs `s` gates, then one entry of the noise costs O(s) for each frame and noise
product. -/
theorem hasCirc_E {T' : α → Tables B A} (h : ∀ j, HasCirc (fun b => T b j x) s)
    (h' : ∀ j, HasCirc (fun b => T' b j x) s) :
    HasCirc (fun b => E (T b) (T' b) x)
      ((Fintype.card G + Fintype.card A.Plane + Fintype.card B.Plane) * (14 * s + 16) + 2) := by
  have := ((HasCirc.sum Finset.univ fun g _ => (h (.inl g)).mul (h' (.inl g))).add
    (hasCirc_pairs h fun l => h' (.inr (.inr (.inr l))))).add (hasCirc_pairs h' fun l => h (.inr (.inr (.inr l))))
  refine (this.congr fun b => ?_).mono ?_
  · simp only [E_eq, Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
  · have := Nat.mul_le_mul_left (Fintype.card G) (show s + s + 1 + 1 ≤ 14 * s + 16 by omega)
    rw [Finset.card_univ, len_F2, add_mul, add_mul]
    omega

end Circuits

/-- The entry of the noise at a point depends on the argument only through its entry at that point. -/
theorem block_apply (m : Table X) (ω : Coins A B × Coins B A) (x : X → F2) :
    block A B g₀ (fun _ => m x) ω x = block A B g₀ m ω x := by
  simp only [block, E_eq, pairs, Tables.lane, Tables.offset, Tables.withFrame_m, Tables.withFrame_inr,
    Finset.sum_apply, Pi.add_apply, Pi.mul_apply, ite_apply]

variable [Fintype X]

variable (A B g₀) in
/-- The function `val` is the function noise(x; ξ, b) of Definition 13.3(ii) for the pair `A`, `B`. With a uniform
string ξ of `r` bits it has the distribution of their noise, and bias at least 2^-p where the argument b is 0. -/
structure SamplesNoise (p : ℕ) {r : ℕ} (val : (X → F2) → V r → F2 → F2) : Prop where
  /-- For a uniform string, the table has the distribution of the noise. -/
  law_eq : ∀ m : Table X, law (fun ξ x => val x ξ (m x)) = law (block A B g₀ m)
  /-- For every string, the table is a value of the noise. -/
  value : ∀ (m : Table X) ξ, ∃ ω, (fun x => val x ξ (m x)) = block A B g₀ m ω
  one : ∀ x, ((unif (V r)).ex fun ξ => F2.sign (val x ξ 1)) = 0
  zero : ∀ x, 1 / 2 ^ p ≤ (unif (V r)).ex fun ξ => F2.sign (val x ξ 0)

/-- Any uniform sampler `η` for the given and hidden tables gives such a function. The bias is that of Lemma
13.11(b). -/
theorem samplesNoise_of_uniform (hA : A.Pointed g₀) (hB : B.Pointed g₀) {p r : ℕ}
    (hp : Fintype.card G + Fintype.card A.Plane + Fintype.card B.Plane ≤ p)
    {η : V r → ∀ j, ↥(Sum.elim (A.space B) (B.space A) j : Keys.Sub X)} (uniform : law η = unif _) :
    SamplesNoise A B g₀ p fun x ξ b => block A B g₀ (fun _ => b) (fun j => η ξ (.inl j), fun j => η ξ (.inr j)) x := by
  let e := Equiv.sumPiEquivProdPi fun j => ↥(Sum.elim (A.space B) (B.space A) j : Keys.Sub X)
  replace uniform : law (fun ξ => ((fun j => η ξ (.inl j), fun j => η ξ (.inr j)) : Coins A B × Coins B A)) = unif _ :=
    (law_comp uniform e).trans (law_bijective e.bijective)
  have bias (b : F2) (x : X → F2) := (congrArg (·.ex fun ω => F2.sign (block A B g₀ (fun _ => b) ω x)) uniform).trans
    (ex_sign_block hA hB (fun _ => b) x)
  refine ⟨fun m => ?_, fun m ξ => ⟨_, funext (block_apply m _)⟩, fun x => (bias 1 x).trans (ite_eq_left rfl),
    fun x => le_of_le_of_eq ?_ ((bias 0 x).trans (ite_eq_right zero_ne_one)).symm⟩
  · simp only [block_apply]
    exact law_comp uniform (block A B g₀ m)
  · gcongr
    exacts [one_le_two, by omega]

omit [Fintype X] in
/-- A bound on the number of random bits of the noise: it has at most 16 tables for each frame and noise product. -/
theorem noise_bits_le (ha : Fintype.card G + Fintype.card A.Plane + Fintype.card B.Plane ≤ 2 ^ a) (n : ℕ) :
    Fintype.card (Draw A B ⊕ Draw B A) * 2 ^ (c + n) ≤ 2 ^ (c + a + 4 + n) := by
  rw [show c + a + 4 + n = a + 4 + (c + n) by omega, pow_add 2 (a + 4), pow_add 2 a]
  refine Nat.mul_le_mul_right _ ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

/-- The cost of one entry of the noise, with `k` frames and noise products, as a power of two. -/
theorem noise_entry_size_le {k : ℕ} (ha : k ≤ 2 ^ a) : k * (14 * 2 ^ c + 16) + 2 ≤ 2 ^ (c + a + 6) := by
  have := Nat.mul_le_mul ha (show 14 * 2 ^ c + 16 ≤ 30 * 2 ^ c by have := Nat.two_pow_pos c; omega)
  have pos := Nat.two_pow_pos (c + a)
  rw [show 2 ^ a * (30 * 2 ^ c) = 30 * 2 ^ (c + a) by ring] at this
  rw [pow_add 2 (c + a)]
  omega

/-- Let each space of the noise be spanned by at most 2^c windows of at least `d` coordinates. Then the noise can be
sampled from a short string, and its entries have small circuits and the bias of Lemma 13.11(b). -/
theorem exists_noise_sampler (hA : A.Pointed g₀) (hB : B.Pointed g₀)
    (wA : ∀ j, Spanned (A.space B j) c (d ≤ ·.card)) (wB : ∀ j, Spanned (B.space A j) c (d ≤ ·.card))
    {p : ℕ} (hp : Fintype.card G + Fintype.card A.Plane + Fintype.card B.Plane ≤ p) (ha : p ≤ 2 ^ a) :
    ∃ (r : ℕ) (val : (X → F2) → V r → F2 → F2), r * 2 ^ d ≤ 2 ^ (c + a + 4 + Fintype.card X) ∧
      (∀ m : Table X, law (fun ξ x => val x ξ (m x)) = law (block A B g₀ m)) ∧
      (∀ (m : Table X) ξ, ∃ ω, (fun x => val x ξ (m x)) = block A B g₀ m ω) ∧
      (∀ x, HasCirc (fun q : V r × F2 => val x q.1 q.2) (2 ^ (c + a + 6))) ∧
      (∀ x, ((unif (V r)).ex fun ξ => F2.sign (val x ξ 1)) = 0) ∧
      ∀ x, 1 / 2 ^ p ≤ (unif (V r)).ex fun ξ => F2.sign (val x ξ 0) := by
  -- Sample all the given and hidden tables from one string, as in Lemma 13.14.
  obtain ⟨r, η, short, uniform, circ⟩ := exists_sampler_pi (S := Sum.elim (A.space B) (B.space A)) (Sum.rec wA wB)
  have h := samplesNoise_of_uniform hA hB hp uniform
  refine ⟨r, fun x ξ b => block A B g₀ (fun _ => b) (fun j => η ξ (.inl j), fun j => η ξ (.inr j)) x,
    short.trans (noise_bits_le (hp.trans ha) _), h.law_eq, h.value, fun x => ?_, h.one, h.zero⟩
  -- The entry of the argument is an input bit, and that of any other table costs 2^c gates.
  refine (hasCirc_E (fun j => ?_) fun j => (circ (.inr j) x).comp_proj IsProj.id.fst).mono
    (noise_entry_size_le (hp.trans ha))
  by_cases hj : j = .inl g₀ <;> simp only [hj, Tables.withFrame, Function.update_apply, ite_true, ite_false]
  exacts [IsProj.id.snd.hasCirc, (circ (.inl j) x).comp_proj IsProj.id.fst]

end Pke.BiasedNoise.Chart

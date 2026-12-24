import NoisyXor.Pads.Simple
import Shared.Cryptography.ExtraGates.Indist
import Shared.Probability.Uniform

/-! # Words go to the middle set, and leave a remainder

The identity of Lemma 8.7 writes a product of lookups as a simple function plus a remainder, which reads a few entries of
another matrix at shorter addresses. We apply it to all products of an entry. Then we show that the matrix which the
remainder reads can be replaced by a fresh pseudorandom one. -/

noncomputable section
namespace NoisyXor.Pads
open Complexity Cryptography Finset

/-- The identity of Lemma 8.7, for `K` pointers of `l` bits, `T` blocks of `f` bits, an address of `m` bits and `2 ^ B` terms
of each kind. -/
structure Identity (K T l f m B : ℕ) where
  address : (Fin K → Str l) → (Fin T → Str f) → Str m
  coeff : Fin (2 ^ B) → (Fin K → Str l) → (Fin T → Str f) → F2
  simple (g : Fin K → Str l → (Fin T → Str f) → F2) : ∃ W : Fin (2 ^ B) → Str m → (Fin T → Str f) → F2,
    ∀ p, IsSimple (2 ^ B) fun y => ∏ a, g a (p a) y + ∑ r, coeff r p y * W r (address p y) y

/-- An address of the next matrix names one of `ν` lists of pointers, a term of the identity, and its address. -/
abbrev ShortAddress (ν B m : ℕ) : Type := (Fin ν × Fin (2 ^ B)) × Str m

namespace Identity
variable {K T l f m B ν : ℕ} (I : Identity K T l f m B) (p : Fin ν → Fin K → Str l) (y : Fin T → Str f)

/-- The paper's `M Ξ`: what an entry with the pointers `p` and the blocks `y` reads from the row `Ξ` of the next matrix. -/
def remainder (Ξ : ShortAddress ν B m → F2) : F2 := ∑ i, I.coeff i.2 (p i.1) y * Ξ (i, I.address (p i.1) y)

theorem remainder_add (Ξ Ξ' : ShortAddress ν B m → F2) :
    I.remainder p y (fun a => Ξ a + Ξ' a) = I.remainder p y Ξ + I.remainder p y Ξ' := by
  simp only [remainder, mul_add, sum_add_distrib]

theorem remainder_sum {r : ℕ} (v : Fin r → ShortAddress ν B m → F2) (c : Fin r → F2) :
    I.remainder p y (fun a => ∑ j, v j a * c j) = ∑ j, I.remainder p y (v j) * c j := by
  simp only [remainder, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- A remainder reads only `ν * 2 ^ B` entries, so it is rarely affected by errors. -/
theorem pr_remainder_ne_zero {Ω : Type} (μ : Law Ω) {Ξ : Ω → ShortAddress ν B m → F2} {δ : ℝ}
    (rare : ∀ a, (μ.pr fun ω => Ξ ω a ≠ 0) ≤ δ) : (μ.pr fun ω => I.remainder p y (Ξ ω) ≠ 0) ≤ (ν * 2 ^ B : ℕ) * δ := by
  have union := μ.pr_exists_le_card_mul_const fun i : Fin ν × Fin (2 ^ B) => rare (i, I.address (p i.1) y)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at union
  refine (μ.pr_mono fun ω h => ?_).trans union
  obtain ⟨i, -, ne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, right_ne_zero_of_mul ne⟩

/-- A sum of products of lookups is a simple function plus a remainder. The tables `S` depend on the blocks in any way. -/
theorem exists_remainder {J : ℕ} (S : (Fin T → Str f) → Fin ν → Fin J → Fin K → Str l → F2) :
    ∃ V : (Fin T → Str f) → ShortAddress ν B m → F2, ∀ p,
      IsSimple (ν * (J * 2 ^ B)) fun y => ∑ i, ∑ ι, ∏ a, S y i ι a (p i a) + I.remainder p y (V y) := by
  choose W simple using fun i ι => I.simple fun a π y => S y i ι a π
  refine ⟨fun y a => ∑ ι, W a.1.1 ι a.1.2 a.2 y, fun p => ?_⟩
  have total := IsSimple.sum fun i => IsSimple.sum fun ι => simple i ι (p i)
  rw [Fintype.card_fin, Fintype.card_fin] at total
  refine (congrArg _ (funext fun y => ?_)).mp total
  simp only [remainder, sum_add_distrib, Fintype.sum_prod_type, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => sum_comm)

/-- A remainder has a small circuit if each of its terms has one. -/
theorem hasCirc_remainder {α : Type} [Bits α] {p : α → Fin ν → Fin K → Str l} {Ξ : α → ShortAddress ν B m → F2} {t : ℕ}
    (terms : ∀ i, HasCirc (fun x => I.coeff i.2 (p x i.1) y * Ξ x (i, I.address (p x i.1) y)) t) :
    LocalCirc (fun x => I.remainder (p x) y (Ξ x)) (ν * 2 ^ B * (t + 1)) :=
  ((HasCirc.sum univ fun i _ => terms i).mono (by simp)).localCirc

end Identity

/-- **Replacing the matrix that the remainder reads.** The matrix `θ` looks uniform given its pointers, and its remainder
reads `V`. We add the remainder of `V + Ξ`, for a fresh pseudorandom `Ξ`. The fresh matrix can be treated as uniform, and
then it hides `V`. So what we add depends only on the pointers, and `θ` hides it. -/
theorem replace_remainder {G : GateSet} {Ω Ptr X X' : Type} [Bits Ptr] [AddCommGroup X] [Bits X] [LinearBits X] [Finite X]
    [AddCommGroup X'] [Bits X'] [Finite X'] {S s t : ℕ} {ε : ℝ} {keys : Law Ω} {pointers : Ω → Ptr} {θ : Ω → X}
    {pub : Law Ptr} {fresh : Law X'} (V : Ω → X') {remainder : Ptr → X' → X}
    (old : keys.map (fun ω => (pointers ω, θ ω)) ≈[G; S, ε] pub.prod (unif X)) (new : fresh ≈[G; S, ε] unif X')
    (in_matrix : ∀ p v, LocalCirc (fun Ξ => remainder p (v + Ξ)) t) (in_pointers : ∀ Ξ, LocalCirc (remainder · Ξ) t)
    (size : s + (2 * s + 1) * (t + 1) ≤ S) :
    (keys.bind fun ω => fresh.map fun Ξ => θ ω + remainder (pointers ω) (V ω + Ξ)) ≈[G; s, ε + ε] unif X := by
  rw [← zero_add t] at size
  have fresh_is_uniform := IndistWith.bind keys fun ω =>
    new.map_local ((IsProj.const (θ ω)).localCirc.add (in_matrix (pointers ω) (V ω))) size
  have old_is_uniform := IndistWith.bind (unif X') fun Ξ =>
    old.map_local (IsProj.id.snd.localCirc.add ((in_pointers Ξ).comp_proj IsProj.id.fst)) size
  have hides_V : (keys.bind fun ω => (unif X').map fun Ξ => θ ω + remainder (pointers ω) (V ω + Ξ)) =
      (unif X').bind fun Ξ => keys.map fun ω => θ ω + remainder (pointers ω) Ξ :=
    (keys.bind_congr fun ω => law_comp (law_add_left (V ω)) fun Ξ => θ ω + remainder (pointers ω) Ξ).trans
      (keys.bind_comm (unif X') fun ω Ξ => .pure (θ ω + remainder (pointers ω) Ξ))
  have hides_remainder : ((unif X').bind fun Ξ => (pub.prod (unif X)).map fun x => x.2 + remainder x.1 Ξ) = unif X :=
    (Law.bind_congr _ fun Ξ => (pub.bind_congr fun p => law_add_right (remainder p Ξ)).trans (pub.bind_const _)).trans
      (Law.bind_const _ _)
  rw [hides_V] at fresh_is_uniform
  rw [hides_remainder] at old_is_uniform
  exact fresh_is_uniform.trans old_is_uniform

end NoisyXor.Pads

import Mod2Mod3.Scheme.Lookups
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses

/-! # (Shallow), from a pseudorandom sum of products

A sum of products of K inner products has multiplicative depth about log K. If its values are pseudorandom when one side of
the inner products is a fixed secret and the other side is public, then it is a generalized weak pseudorandom function. The
secret need not be uniform, because the evaluation points may carry its difference from a uniform key.

`HasTower f D W` says that f has multiplicative depth D and width W, and `HasProg f B` that it has an algebraic branching
program of size B. -/

namespace Mod2Mod3
open Pke Finset Function Pke.Split Pke.WeakPrfs Pke.WeakPrfs.Lin

/-! ## Depth and size -/

section
variable {α ι : Type} [Bits α] [Fintype ι] {f : ι → α → F2} {D W κ : ℕ}

private theorem hasTower_sum (h : ∀ i, HasTower (f i) D W) :
    HasTower (fun x => ∑ i, f i x) (D + 1) (Fintype.card ι * W + 1) := by
  have sum : IsAffine fun y : ι → F2 => ∑ i, y i := .sum _ fun i => (IsProj.apply i).isAffine
  simpa using (IsAffine.hasTower sum).subst (f := fun x i => f i x) fun j => h j.1

private theorem hasTower_prod (h : ∀ i, HasTower (f i) D W) (few : Fintype.card ι ≤ 2 ^ κ) :
    HasTower (fun x => ∏ i, f i x) (D + 1 + κ) (Fintype.card ι * W + (Fintype.card ι + 1) ^ 2) := by
  have prod : HasProg (fun y : ι → F2 => ∏ i, y i) (Fintype.card ι) := by
    simpa using HasProg.prod univ fun i _ => (IsProj.apply (δ := fun _ : ι => F2) i).isAffine.hasProg
  simpa using (HasProg.hasTower prod few).subst (f := fun x i => f i x) fun j => h j.1

private theorem hasProg_entry (i : ι) : HasProg (fun p : (ι → F2) × (ι → F2) => p.1 i * p.2 i) 2 :=
  HasProg.mul (IsProj.isAffine (by fun_prop)).hasProg (IsProj.isAffine (by fun_prop)).hasProg

end

variable {Ω Term Pointer : Type} [Finite Ω] [Nonempty Ω] [Fintype Term] [Fintype Pointer] {K N L T κ : ℕ}

theorem hasTower_pairing (two : 2 ≤ T) (terms : Fintype.card Term ≤ T) (factors : K ≤ T)
    (entries : Fintype.card Pointer ≤ T) (depth : K ≤ 2 ^ κ) :
    HasTower (uncurry (pairing (Term := Term) (Pointer := Pointer) (K := K))) (κ + 4) (T ^ 9) := by
  have inner (i : Term) (a : Fin K) :=
    hasTower_sum fun π : Pointer => HasProg.hasTower (j := 1) (hasProg_entry (i, a, π)) le_rfl
  refine (hasTower_sum fun i => hasTower_prod (inner i) ((Fintype.card_fin K).trans_le depth)).mono (by omega) ?_
  rw [Fintype.card_fin]
  monomial_bound two

theorem hasProg_pairing (two : 2 ≤ T) (terms : Fintype.card Term ≤ T) (factors : K ≤ T)
    (entries : Fintype.card Pointer ≤ T) :
    HasProg (uncurry (pairing (Term := Term) (Pointer := Pointer) (K := K))) (T ^ 9) := by
  refine (HasProg.sum univ fun (i : Term) _ => HasProg.prod univ fun (a : Fin K) _ =>
    HasProg.sum univ fun (π : Pointer) _ => hasProg_entry (i, a, π)).mono ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  monomial_bound two

/-! ## Security -/

/-- The secret A may have any distribution. With the key k, the evaluation point at the address α is (k + A, B α). -/
theorem hasWeakPrf_of_secret {ι : Type} [Fintype ι] {w D : ℕ} {g : (ι → F2) → (ι → F2) → F2}
    (tower : HasTower (uncurry g) D (2 ^ w)) (program : HasProg (uncurry g) (2 ^ w)) (short : 2 * Fintype.card ι ≤ 2 ^ w)
    {A : Ω → ι → F2} {B : Ω → V (4 * N + 3) → ι → F2}
    (random : (law fun ω => (B ω, fun α => g (A ω) (B ω α))) ≈[2 ^ L, 1 / 2 ^ L]
      law fun p : Ω × (V (4 * N + 3) → F2) => (B p.1, p.2)) :
    HasWeakPrf N w D L := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n := ⟨_, rfl⟩
  have e := Fintype.equivFinOfCardEq hn
  have unpack : IsAffine fun p : V n × V (n + n) => (fun i => p.1 (e i) + left p.2 (e i), fun i => right p.2 (e i)) := by
    unfold left right
    fun_prop
  let points (δ : V n) (b : V (4 * N + 3) → ι → F2) (α) : V (n + n) := Fin.append δ fun j => b α (e.symm j)
  let secret (ω : Ω) : V n := fun j => A ω (e.symm j)
  refine ⟨n, n + n, fun k x => g (fun i => k (e i) + left x (e i)) fun i => right x (e i), by omega, by omega,
    tower.comp_affine unpack, program.comp_affine unpack, Ω, ‹_›, ‹_›, fun ω k => points (k + secret ω) (B ω),
    fun ω => ?_, ?_⟩
  · have : IsProj fun δ => points δ (B ω) := .pi fun _ => .append .id (.const _)
    exact this.isShift.comp (IsShift.id.add_const (secret ω))
  -- The string δ = k + A is uniform and independent of the coins, so a test may be given it as advice.
  have advice := random.shift_advice (Φ := fun δ p => (points δ p.1, p.2)) fun δ =>
    IsProj.isShift (.prodMk (.pi fun _ => .append (.const δ) (by fun_prop)) IsProj.id.snd)
  have uniform : (law fun p : Ω × V n => (p.2 + secret p.1, p.1)) = unif (V n × Ω) :=
    law_bijective (bijective_iff_has_inverse.2 ⟨fun p => (p.2, p.1 - secret p.2), fun p => by simp, fun p => by simp⟩)
  have uniform' : (law fun p : (Ω × V n) × (V (4 * N + 3) → F2) => (p.1.2 + secret p.1.1, p.1.1, p.2)) = unif _ :=
    law_bijective (bijective_iff_has_inverse.2
      ⟨fun p => ((p.2.1, p.1 - secret p.2.1), p.2.2), fun p => by simp, fun p => by simp⟩)
  rw [← law_comp uniform, ← law_comp uniform'] at advice
  have value (ω k α) : g (fun i => k (e i) + left (points (k + secret ω) (B ω) α) (e i))
      (fun i => right (points (k + secret ω) (B ω) α) (e i)) = g (A ω) (B ω α) := by
    simp only [points, secret, left_append, right_append, Pi.add_apply, Equiv.symm_apply_apply,
      LinearBits.add_add_cancel_left]
  simp only [value]
  exact advice.mono le_rfl (by simp [lv])

/-- **Lemma 11.7.** -/
theorem shallow_of_pairing {b : ℕ} (pos : 0 < b) (terms : Fintype.card Term ≤ 2 ^ b) (factors : K ≤ 2 ^ b)
    (entries : Fintype.card Pointer ≤ 2 ^ b) {A : Ω → Term × Fin K × Pointer → F2}
    {B : Ω → V (4 * N + 3) → Term × Fin K × Pointer → F2}
    (random : (law fun ω => (B ω, fun α => pairing (A ω) (B ω α))) ≈[2 ^ L, 1 / 2 ^ L]
      law fun p : Ω × (V (4 * N + 3) → F2) => (B p.1, p.2)) :
    HasWeakPrf N (b * 9) (Nat.clog 2 K + 4) L := by
  have two : 2 ≤ 2 ^ b := Nat.pow_le_pow_right two_pos pos
  refine hasWeakPrf_of_secret ?_ ?_ ?_ random <;> rw [pow_mul]
  · exact hasTower_pairing two terms factors entries (Nat.le_pow_clog one_lt_two K)
  · exact hasProg_pairing two terms factors entries
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize 2 ^ b = T at *
    monomial_bound two

end Mod2Mod3

import Mathlib
import Shared.Probability.Basic

/-! # The pattern of collisions of a random function

On `k` points, the probability of each pattern of collisions of a random function with `r` values is a polynomial of degree at most `k`
in 1/r. Its value at 0 is that of an injective function. -/

noncomputable section
namespace Shared.Quantum
open Finset Polynomial Function

theorem exists_polynomial_ex_collisions {ι : Type} [Finite ι] (Φ : (ι → ι → Prop) → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ Nat.card ι ∧ p.eval 0 = Φ Eq ∧ ∀ (R : Type) [Finite R] [Nonempty R],
      (unif (ι → R)).ex (fun g => Φ fun a b => g a = g b) = p.eval (Nat.card R : ℝ)⁻¹ := by
  classical
  have := Fintype.ofFinite (ι → ι → Prop)
  -- The functions `Φ` with this property form a subspace.
  let V : Submodule ℝ ((ι → ι → Prop) → ℝ) :=
    { carrier := {Φ | ∃ p : ℝ[X], p.natDegree ≤ Nat.card ι ∧ p.eval 0 = Φ Eq ∧ ∀ (R : Type) [Finite R] [Nonempty R],
        (unif (ι → R)).ex (fun g => Φ fun a b => g a = g b) = p.eval (Nat.card R : ℝ)⁻¹}
      zero_mem' := ⟨0, by simp, by simp, fun R _ _ => by simp [Law.ex_const]⟩
      add_mem' := fun ⟨p, dp, zp, hp⟩ ⟨q, dq, zq, hq⟩ => ⟨p + q, natDegree_add_le_of_degree_le dp dq, by simp [zp, zq],
        fun R _ _ => by simp only [Pi.add_apply, Law.ex_add, hp R, hq R, eval_add]⟩
      smul_mem' := fun c _ ⟨p, dp, zp, hp⟩ => ⟨C c * p, (natDegree_C_mul_le c p).trans dp, by simp [zp],
        fun R _ _ => by simp only [Pi.smul_apply, smul_eq_mul, Law.ex_const_mul, hp R, eval_mul, eval_C]⟩ }
  -- The pairs in `T` all collide with probability r^(c − k), where `T` has `c` connected components.
  have above (T : ι → ι → Prop) : (fun K => if T ≤ K then 1 else 0) ∈ V := by
    have onto : Surjective (Quot.mk T) := Quot.exists_rep
    have : Finite (Quot T) := Finite.of_surjective _ onto
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.card_le_card_of_surjective _ onto)
    refine ⟨X ^ e, (natDegree_X_pow_le e).trans (by omega), ?_, fun R _ _ => ?_⟩
    · have trivial : T ≤ Eq ↔ e = 0 := by
        refine Iff.trans ?_ ((Nat.bijective_iff_surjective_and_card (Quot.mk T)).trans (by simp [onto, he]))
        exact ⟨fun h => ⟨LeftInverse.injective (g := Quot.lift id h) fun _ => rfl, onto⟩, fun h a b hT => h.1 (Quot.sound hT)⟩
      by_cases h : e = 0 <;> simp [trivial, h]
    · have count : Nat.card {g : ι → R // T ≤ fun a b => g a = g b} = Nat.card (Quot T → R) :=
        Nat.card_congr ⟨fun g => Quot.lift g.1 g.2, fun g => ⟨g ∘ Quot.mk T, fun _ _ h => congrArg g (Quot.sound h)⟩,
          fun _ => rfl, fun _ => funext (Quot.ind fun _ => rfl)⟩
      have pos : (0 : ℝ) < Nat.card R := Nat.cast_pos.2 Nat.card_pos
      refine ((unif (ι → R)).pr_eq fun g => T ≤ fun a b => g a = g b).symm.trans ?_
      rw [pr_unif', count, Nat.card_fun, Nat.card_fun, he, eval_pow, eval_X, inv_pow]
      push_cast
      rw [pow_add, ← div_div, div_self (pow_pos pos _).ne', one_div]
  -- Exactly the pairs in `T` collide: subtract the larger patterns.
  have exactly (n : ℕ) : ∀ T : ι → ι → Prop, (univ.filter (T ≤ ·)).card < n → (fun K => if K = T then 1 else 0) ∈ V := by
    induction n with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro T hT
      have split : (fun K => if K = T then (1 : ℝ) else 0) =
          (fun K => if T ≤ K then 1 else 0) - ∑ L ∈ (univ.filter (T ≤ ·)).erase T, fun K => if K = L then 1 else 0 := by
        ext K
        rw [Pi.sub_apply, Finset.sum_apply, sum_ite_eq]
        by_cases h : K = T <;> simp [h]
      rw [split]
      refine V.sub_mem (above T) (V.sum_mem fun L hL => ih L ?_)
      have le : T ≤ L := (mem_filter.1 (mem_of_mem_erase hL)).2
      have : (univ.filter (L ≤ ·)).card < (univ.filter (T ≤ ·)).card := card_lt_card
        ⟨fun K hK => mem_filter.2 ⟨mem_univ K, le.trans (mem_filter.1 hK).2⟩,
          fun h => ne_of_mem_erase hL (le_antisymm (mem_filter.1 (h (mem_filter.2 ⟨mem_univ T, le_rfl⟩))).2 le)⟩
      omega
  have expand : Φ = ∑ T, Φ T • fun K => if K = T then (1 : ℝ) else 0 := by ext K; simp [Finset.sum_apply]
  show Φ ∈ V
  rw [expand]
  exact V.sum_mem fun T _ => V.smul_mem _ (exactly _ T (Nat.lt_succ_self _))

variable {ι Z R : Type}

/-- Two functions with the same collisions differ by a permutation of the values. -/
theorem exists_perm_of_same_collisions (S : Finset ι) {c c' : ι → Z} (h : ∀ a ∈ S, ∀ b ∈ S, c a = c b ↔ c' a = c' b) :
    ∃ σ : Equiv.Perm Z, ∀ a ∈ S, σ (c a) = c' a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x S _ ih =>
    obtain ⟨σ, hσ⟩ := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    refine ⟨σ.trans (Equiv.swap (σ (c x)) (c' x)), fun a ha => ?_⟩
    have same := h a ha x (mem_insert_self x S)
    by_cases e : c a = c x
    · rw [e, same.1 e]; exact Equiv.swap_apply_left _ _
    · have value := hσ a ((mem_insert.1 ha).resolve_left fun ax => e (congrArg c ax))
      exact (Equiv.swap_apply_of_ne_of_ne (σ.injective.ne e) (value ▸ mt same.2 e)).trans value

/-- Sends each point to a chosen point on which `g` has the same value. -/
def collapseBy (g : ι → R) (x : ι) : ι := Classical.choose (⟨x, rfl⟩ : ∃ z, g z = g x)

theorem apply_collapseBy (g : ι → R) (x : ι) : g (collapseBy g x) = g x := Classical.choose_spec (⟨x, rfl⟩ : ∃ z, g z = g x)

theorem collapseBy_eq_iff (g : ι → R) (a b : ι) : collapseBy g a = collapseBy g b ↔ g a = g b :=
  ⟨fun h => by rw [← apply_collapseBy g a, h, apply_collapseBy g b], fun h => by simp only [collapseBy, h]⟩

/-- The same for a quantity that depends only on the collisions inside `S`. -/
theorem exists_polynomial_ex_collapseBy [Finite ι] (S : Finset ι) {F : (ι → ι) → ℝ}
    (hF : ∀ c c', (∀ a ∈ S, ∀ b ∈ S, c a = c b ↔ c' a = c' b) → F c = F c') :
    ∃ p : ℝ[X], p.natDegree ≤ S.card ∧ p.eval 0 = F id ∧ ∀ (R : Type) [Finite R] [Nonempty R],
      (unif (ι → R)).ex (fun g => F (collapseBy g)) = p.eval (Nat.card R : ℝ)⁻¹ := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (S → S → Prop) → ℝ, ∀ c, F c = Φ fun a b => c a = c b := by
    refine ⟨fun K => if h : ∃ c : ι → ι, ∀ a b : S, K a b ↔ c a = c b then F h.choose else 0, fun c => ?_⟩
    have h : ∃ c' : ι → ι, ∀ a b : S, c a = c b ↔ c' a = c' b := ⟨c, fun _ _ => Iff.rfl⟩
    beta_reduce
    rw [dite_eq_left h]
    exact hF _ _ fun a ha b hb => h.choose_spec ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨p, degree, zero, value⟩ := exists_polynomial_ex_collisions Φ
  refine ⟨p, by simpa using degree, ?_, fun R _ _ => ?_⟩
  · rw [zero, hΦ]
    exact congrArg Φ (funext fun a => funext fun b => propext Subtype.ext_iff)
  · have restrict := Law.pi_map_comp (fun _ : ι => unif R) (Subtype.val_injective (p := (· ∈ S)))
    simp only [hΦ, collapseBy_eq_iff]
    rw [← value R, unif_fun, unif_fun]
    exact congrArg (·.ex fun g => Φ fun a b => g a = g b) restrict

end Shared.Quantum

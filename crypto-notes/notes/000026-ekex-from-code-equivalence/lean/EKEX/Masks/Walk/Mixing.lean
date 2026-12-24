import EKEX.Masks.Walk.Steps
import EKEX.Masks.Walk.Renewal

/-! # The walk reaches an independent code

We follow the walk on self-dual codes from `Z`. The level of a code is the dimension that it shares with `Z`. Almost every step
lowers it, and all codes of level 0 look alike from `Z`. -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {U Z : Code p I} {h k : ℕ} {ψ : Code p I → ℝ}

theorem next_eq_walk : next (fun U : Code p I => law fun x => step x U) = walk := rfl

theorem falls_step (self : Z.dual = Z) :
    Falls (fun U : Code p I => law fun x => step x U) (fun U => U.dual = U) fun U => Fintype.card I - dim (Z ⊔ U) := by
  refine ⟨fun U a V m => ?_, fun U a ne => ?_⟩
  · obtain ⟨x, rfl⟩ := mem_support_law.1 m
    obtain ⟨y, le⟩ := exists_le_step x U
    have := dim_mono ((sup_le_sup_left le Z).trans (sup_assoc _ _ _).ge)
    have := dim_sup_line_le (Z ⊔ step x U) y
    exact ⟨dual_step a, by omega⟩
  · refine ((unif (I → ZMod p)).pr_mono (E' := (· ∈ Z ⊔ U)) fun x le => by_contra fun new => ?_).trans ?_
    · simp only [sup_step self a new, dim_sup_line new] at le
      omega
    · rw [pr_mem_code]
      exact (p_pow_div_le (k := 1) (by omega)).trans_eq (by norm_num)

theorem stationary_step (half : 2 * h = Fintype.card I) :
    ((randomCode p I h).bind fun U => law fun x => step x U) = randomCode p I h := by
  refine eq_randomCode (fun V m => ?_) fun g => Law.ext' fun φ => ?_
  · obtain ⟨U, mU, m⟩ := Law.mem_support_bind.1 m
    obtain ⟨x, rfl⟩ := mem_support_law.1 m
    have self := dual_step (x := x) (dual_eq_self ((mem_support_randomCode half.le).1 mU) half)
    have size := dim_add_dim_dual (step x U)
    rw [self] at size
    exact ⟨self.ge, by omega⟩
  · exact (Law.ex_congr _ fun U => (walk_smul g φ 1 U).symm).trans (ex_randomCode_smul g (walk φ))

/-- The lazy walk is a walk with a random number of steps. -/
theorem exists_steps (s : ℕ) : ∃ steps : Law ℕ, (∀ t ∈ steps.support, t ≤ s) ∧ ∀ ψ : Code p I → ℝ,
    (lazily fun U : Code p I => law fun x => step x U)^[s] ψ = fun U => steps.ex fun t => walk^[t] ψ U := by
  induction s with
  | zero => exact ⟨.pure 0, fun t m => by rw [Law.support_pure] at m; simp_all, fun _ => rfl⟩
  | succ s ih =>
    obtain ⟨steps, few, same⟩ := ih
    refine ⟨steps.bind fun t => law fun b : Bool => t + b.toNat, fun t m => ?_, fun ψ => funext fun U => ?_⟩
    · obtain ⟨t, mt, m⟩ := Law.mem_support_bind.1 m
      obtain ⟨b, rfl⟩ := mem_support_law.1 m
      exact Nat.add_le_add (few t mt) b.toNat_le
    · rw [Function.iterate_succ_apply', same, lazily, next, Law.ex_comm, ← Law.ex_add, ← Law.ex_div_const, Law.ex_bind]
      refine Law.ex_congr _ fun t => ?_
      rw [ex_law (fun b : Bool => _), ex_unif_bool, Bool.toNat_true, Function.iterate_succ_apply']
      rfl

/-- **Mixing.** After a random number of steps, at most 8/7 of the codimension and 256 more, the code is nearly uniform. -/
theorem walk_mixes (even : 2 * h ≤ Fintype.card I) (large : 65 ≤ h) (long : Fintype.card I ≤ h + 7 * k) (short : k ≤ 2 ^ 12) :
    ∃ steps : Law ℕ, (∀ t ∈ steps.support, t ≤ 256) ∧ ∀ (U : Code p I) (ψ : Code p I → ℝ), SelfOrthogonal h U → InUnit ψ →
      |(steps.ex fun t => walk^[8 * k + t] ψ U) - (randomCode p I h).ex ψ| ≤ 1 / 2 ^ 27 := by
  obtain ⟨e, size⟩ := Nat.le.dest even
  obtain ⟨steps, few, lazy⟩ := exists_steps (p := p) (I := Fin e ⊕ I) 256
  refine ⟨steps, few, fun U ψ s bounded => ?_⟩
  obtain ⟨Z, self, onto, rfl⟩ := exists_selfDual s large size
  have half : 2 * (h + e) = Fintype.card (Fin e ⊕ I) := by simp; omega
  have unit := average_mem (W := Z) (f := fun V : Code p (Fin e ⊕ I) => ψ (shortened V)) fun _ => bounded _
  have invariant (n : ℕ) : Invariant Z ((lazily fun U : Code p _ => law fun x => step x U)^[n]
      (average Z fun V : Code p (Fin e ⊕ I) => ψ (shortened V))) := by
    induction n with
    | zero => exact invariant_average _ _
    | succ n ih =>
      intro g a V
      rw [Function.iterate_succ_apply', lazily, lazily, next_eq_walk, ih g a V]
      congr 2
      exact (walk_smul g _ 1 V).trans (congrFun (congrArg walk (funext (ih g a))) V)
  have mixed := (falls_step self).mixes (F := average Z fun V : Code p (Fin e ⊕ I) => ψ (shortened V)) (a := Z) (k := k)
    (fun a b => by linarith [(unit a).2, (unit b).1])
    (fun n a b ha hb la lb => eq_of_sup_eq (invariant n) self hb ha (by
      have top {V : Code p (Fin e ⊕ I)} (zero : Fintype.card (Fin e ⊕ I) - V.dim = 0) : V = ⊤ :=
        eq_of_dim_le le_top (by have := dim_add_dim_dual (⊤ : Code p (Fin e ⊕ I)); omega)
      rw [top la, top lb]))
    (fun V m => dual_eq_self ((mem_support_randomCode half.le).1 m) half) (stationary_step half) 256 self (by
      have := dim_add_dim_dual Z
      rw [self] at this
      rw [sup_idem]; omega)
  rw [lazy, next_eq_walk, walk_ex, (stable_randomCode _ _).ex_average] at mixed
  simp only [← Function.iterate_add_apply, walk_average (W := Z) (U := Z) fun _ a => a.smul_of_le le_rfl] at mixed
  have shadow : |steps.ex fun t => walk^[8 * k + t] ψ (shortened Z) - walk^[8 * k + t] (fun V => ψ (shortened V)) Z| ≤ 2 ^ 16 * tiny :=
    (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun t m => (walk_shortened bounded (by simp; omega) _ self onto).trans
      (mul_le_mul_of_nonneg_right (by have := few t m; exact_mod_cast (by omega : 8 * k + t ≤ 2 ^ 16)) tiny_pos.le))
  have near := (close_shortened (p := p) (J := Fin e) (I := I) (H := h + e) (h := h) (by simp) (by simp; omega) large).abs_ex_sub_le
    (fun V => (bounded V).1) fun V => (bounded V).2
  rw [Law.ex_sub] at shadow
  rw [Law.ex_map] at near
  have small : tiny ≤ 1 / 2 ^ 200 := by norm_num [tiny, negligible]
  have decay : (0.92 : ℝ) ^ 256 * 9 ≤ 0.9 / 2 ^ 27 := by norm_num
  replace mixed := mixed.trans decay
  rw [abs_le] at mixed shadow near ⊢
  constructor <;> linarith only [mixed.1, mixed.2, shadow.1, shadow.2, near.1, near.2, small]

end EKEX.Masks

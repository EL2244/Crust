import Statements
import StaggeredTestRows
import StaggeredLayers
/-! Controls on the staggered rows, their checker and the hypotheses of the rejecting form. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto LastRound IsGenerator)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {x : ι → B} {U : ι → W → B} {Dom : Finset B}
/-- Each layer of `group5` gives the conclusion of the staggered test. -/
theorem layers_conclude : ∀ ρ ∈ group5, Fintype.card B = ρ.1.Q → Fintype.card ι ≤ ρ.1.n → finrank B K = ρ.1.e →
    NamesStaggered ρ.1.d x U (univ : Finset K) ρ.1.A ρ.1.r (ρ.1.c' - 1) ρ.1.c' ρ.1.e'
      (2 ^ (-(ρ.1.b₁ / 10 : ℝ))) (2 ^ (-(ρ.1.b₂ / 10 : ℝ))) (2 ^ (-(ρ.1.b₃ / 10 : ℝ))) :=
  fun ρ h => row_staggered (staggered_layers_hold ρ h)
theorem side : ∀ ρ ∈ group5, 2 ^ 34 ≤ ρ.2.2.1 ∧ ρ.2.2.1 < 2 ^ 45 ∧ ρ.1.n ≤ 2 ^ ρ.1.L ∧ ρ.2.1 < ρ.1.A ∧ ρ.2.1 ≤ ρ.1.n := by
  decide +kernel
/-- The integer inequality is the last round for distinct points. -/
theorem inequality_is_last_round : ∀ ρ ∈ group5, #Dom = ρ.1.n → LastRound (fun x : powersetCard ρ.2.1 (univ : Finset Dom) => (x.1 : Set Dom))
    (ρ.1.A - 1) (2 ^ 64 / (ρ.2.2.1 * 2 ^ ρ.2.2.2)) := fun ρ h e T hT => by
  refine (PolyMultLevels.lastRound_distinct ρ.2.1 _ T hT).trans ?_
  obtain ⟨a, -, -, -, b⟩ := side ρ h
  have t : (0 : ℝ) < ρ.2.2.1 := by exact_mod_cast lt_of_lt_of_le (by norm_num) a
  rw [e, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos b) (by positivity), ← mul_assoc, mul_comm (2 ^ 64 : ℝ)]
  exact_mod_cast (staggered_points ρ h).2
/-- One bit more fails in every layer. -/
theorem one_bit_more_fails : ∀ ρ ∈ group5, ¬ (ρ.1.A - 1).choose ρ.2.1 * ρ.2.2.1 * 2 ^ (ρ.2.2.2 + 1) ≤ ρ.1.n.choose ρ.2.1 * 2 ^ 64 := by
  simp only [← PolyMultLevels.ch_eq]
  decide +kernel
/-- Holds can fail. -/
theorem holds_can_fail : ¬ RowStaggered.Holds { lay1 with b₃ := 1170 } := by
  rintro ⟨-, cls, -, -, -, h⟩
  have m : ∀ (s : Finset (ℕ × ℕ)) f, 0 ≤ mx s f := fun s f => (le_fold_max _).2 (.inl le_rfl)
  unfold epsStaggeredB at h
  have h2 := (le_add_of_nonneg_right (m _ _)).trans ((le_add_of_nonneg_right (by positivity)).trans h)
  simp only [RowStaggered.ε', lay1] at h2
  rw [show (-(((1170 : ℕ) : ℝ) / 10)) = -((117 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast] at h2
  norm_num at h2
/-- The checker refuses a sample shorter by 7, and one more bit in the other two errors. -/
theorem checker_refuses : [StaggerCheckTables.fin (StaggerCheckTables.top { lay1 with e := 174 } StaggerCheckTables.lay1_h StaggerCheckTables.lay1_t) 1150, StaggerCheckTables.fin (StaggerCheckTables.sa lay1 StaggerCheckTables.lay1_h) 1160,
    StaggerCheckTables.fin (StaggerCheckTables.sb lay1 StaggerCheckTables.lay1_h) 1160, StaggerCheckTables.fin (StaggerCheckTables.top { lay46 with e := 341 } StaggerCheckTables.lay46_h StaggerCheckTables.lay46_t) 1150] = [false, false, false, false] := by
  decide +kernel
/-- Short samples drawn from all of K, kept on the sets: the hypothesis h1 of compiled_rejecting follows. -/
theorem short_samples_kept {ℓ w' d s As r r₀ c' : ℕ} {O : Finset W} {a b : ℝ} (𝒮 : Short B K W ℓ w') (h : Names d x U 𝒮.psi s As r r₀ c' O a b) :
    Names (R := fun o : {o : Fin ℓ → K × K // ∀ l, (o l).1 ∈ 𝒮.A l} => AEval B (Fin ℓ → K) fun l => (o.1 l).1) d x U
      (fun o i => AEval.of B (Fin ℓ → K) _ fun l => 𝒮.lam i * (o.1 l).2 ^ 𝒮.a i) s As r r₀ c' O a b := by
  let e : {o : Fin ℓ → K × K // ∀ l, (o l).1 ∈ 𝒮.A l} ≃ 𝒮.Coins :=
    ⟨fun o l => (⟨(o.1 l).1, o.2 l⟩, (o.1 l).2), fun c => ⟨fun l => ((c l).1.1, (c l).2), fun l => (c l).1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  unfold Names NamesFit at h ⊢
  rw [← PolyMultLevels.Pr_equiv e] at h
  exact h
theorem rbr_true {Out : Type} (π : Proto Out) : π.RBR fun _ => True := by
  induction π with
  | done => trivial
  | send _ _ ih => exact ih
  | coin ε _ _ ih => exact ⟨fun _ => False, (PolyMultLevels.Pr_false fun _ => id).trans_le ε.2, fun c _ => ih c⟩
/-- The hypothesis rej holds for any protocol that carries the verdict on the sample into its checks. -/
theorem verdict_carried {Out : Type} (π : Proto Out) (ok : Out → Prop) (g : Prop) (h : ¬ g) :
    (π.bind fun o => .done (o, g)).RBR fun o' : Out × Prop => ¬ (ok o'.1 ∧ o'.2) :=
  (Proto.rbr_bind _ _).2 ((rbr_true π).mono fun o _ => show ¬ (ok o ∧ g) from fun k => h k.2)
end ProjQuotientTest
#print axioms ProjQuotientTest.layers_conclude
#print axioms ProjQuotientTest.inequality_is_last_round
#print axioms ProjQuotientTest.short_samples_kept

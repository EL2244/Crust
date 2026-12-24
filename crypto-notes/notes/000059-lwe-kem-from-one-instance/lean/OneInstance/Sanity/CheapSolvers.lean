import OneInstance.Sanity.Locality
import OneInstance.Solver.Solver
import Shared.Cryptography.Spaces
import Shared.Probability.Concentration.Binomial

/-!
# Very cheap programs do not solve LWE

Such a program's guess for the first entry of the secret ignores some columns of the matrix. Unless the secret vanishes on
all of these, the right-hand side is uniform as far as the guess can tell, and so the guess is independent of the secret.
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Matrix

/-- The best program of a distribution does at least as well as the distribution. -/
theorem Parameters.hard_programs_iff (P : Parameters) (W : ℕ) :
    P.Hard programs W ↔ ∀ g, HasProgram g W → (P.lwe.planted.pr fun p => g p.1 = p.2) < 1 / 2 := by
  have average (μ : Law (System Zq (Fin P.r₀) (Fin P.n₀) → Fin P.n₀ → Zq)) :
      P.solves (fun x => μ.map (· x)) = μ.ex fun g => P.lwe.planted.pr fun p => g p.1 = p.2 := Law.ex_comm _ μ _
  constructor
  · intro hard g cheap
    exact (average (.pure g)).symm.trans_lt (hard _ ⟨.pure g, by simpa [Law.support_pure] using cheap, fun _ => rfl⟩)
  · rintro hard S ⟨μ, cheap, same⟩
    obtain ⟨g, mem⟩ := μ.support_nonempty
    rw [funext same, average, ← μ.ex_const (1 / 2)]
    exact μ.ex_lt_ex (fun g mem => (hard g (cheap g mem)).le) ⟨g, mem, hard g (cheap g mem)⟩

/-- If an event ignores a column at which the secret is not zero, then the right-hand side might as well be uniform. -/
theorem pr_of_ignored_column {F rows columns : Type} [Field F] [Fintype F] [Fintype rows] [Fintype columns]
    (E : System F rows columns → Prop) {j : columns}
    (ignored : ∀ A A' b, (∀ i k, k ≠ j → A i k = A' i k) → (E (A, b) ↔ E (A', b))) {s : columns → F} (nonzero : s j ≠ 0)
    (e : rows → F) : ((unif (Matrix rows columns F)).pr fun A => E (A, A *ᵥ s + e)) = ((unif _).prod (unif _)).pr E := by
  classical
  have shift (v : rows → F) : ((unif (Matrix rows columns F)).pr fun A => E (A, A *ᵥ s + e + v))
      = (unif (Matrix rows columns F)).pr fun A => E (A, A *ᵥ s + e) := by
    let D : Matrix rows columns F := updateCol 0 j fun i => v i / s j
    have adds : D *ᵥ s = v := by ext i; simp [D, updateCol_apply, mulVec, dotProduct, nonzero]
    rw [← pr_unif_comp (law_add_right D) fun A => E (A, A *ᵥ s + e)]
    refine Law.pr_congr _ fun A => ?_
    rw [add_mulVec, adds, add_right_comm]
    exact ignored _ _ _ fun i k other => by simp [D, other]
  calc _ = ((unif (Matrix rows columns F)).prod (unif (rows → F))).pr fun p => E (p.1, p.1 *ᵥ s + e + p.2) := by
        simp only [Law.pr_prod', shift, Law.ex_const]
    _ = _ := by
        rw [Law.pr_prod, Law.pr_prod]
        exact Law.ex_congr _ fun A => pr_unif_comp (law_add_left (A *ᵥ s + e)) fun b => E (A, b)

/-- No value of a small entry has probability above 3/8. -/
theorem centredBinomial_mass_le {η : ℕ} (size : η = 2 ∨ η = 3) (a : Zq) : (centredBinomial η).mass a ≤ 3 / 8 := by
  have mass := mass_binomial (p := 1 / 2) (by norm_num) (by norm_num) (2 * η)
  have never {k : ℕ} (large : 2 * η < k) : (binomial (2 * η) (1 / 2)).mass k = 0 := by
    rw [mass, Nat.choose_eq_zero_of_lt large, Nat.cast_zero, zero_mul]
  calc _ ≤ (binomial (2 * η) (1 / 2)).mass (a + η).val := by
        rw [centredBinomial, Law.mass_map]
        refine Law.pr_mono_support _ fun heads mem same => ?_
        have : heads ≤ 2 * η := not_lt.1 fun large => Law.mem_support.1 mem (never large)
        rw [← same, sub_add_cancel, ZMod.val_natCast]
        omega
    _ ≤ 3 / 8 := by
        generalize (a + η).val = k
        obtain large | small := lt_or_ge (2 * η) k
        · rw [never large]; norm_num
        · rw [mass]
          rcases size with rfl | rfl <;> interval_cases k <;> norm_num [Nat.choose]

/-- A guess for one entry of the secret that ignores three columns is wrong more often than right. -/
theorem Parameters.pr_guess_le (P : Parameters) (size : P.η = 2 ∨ P.η = 3) (first : Fin P.n₀)
    {g : System Zq (Fin P.r₀) (Fin P.n₀) → Zq} {I : Finset (Idx (System Zq (Fin P.r₀) (Fin P.n₀)))}
    (few : I.card + 3 ≤ P.n₀) (depends : DependsOnBits g I) :
    (P.lwe.planted.pr fun p => g p.1 = p.2 first) ≤ 0.43 := by
  classical
  let column : Idx (System Zq (Fin P.r₀) (Fin P.n₀)) → Fin P.n₀ := Sum.elim (fun i => i.2.1) fun _ => first
  let ignored := (I.image column)ᶜ
  have many : 3 ≤ ignored.card := by
    have : (I.image column).card ≤ I.card := Finset.card_image_le
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let blind : Law (System Zq (Fin P.r₀) (Fin P.n₀)) := (unif _).prod (unif _)
  -- For each secret and noise, the guess is blind unless the secret vanishes on the ignored columns.
  have each (s e) : ((unif (Matrix (Fin P.r₀) (Fin P.n₀) Zq)).pr fun A => g (A, A *ᵥ s + e) = s first)
      ≤ (blind.pr fun x => s first = g x) + if ∀ j ∈ ignored, s j = 0 then 1 else 0 := by
    split_ifs with vanishes
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
    obtain ⟨j, unseen, nonzero⟩ : ∃ j ∈ ignored, s j ≠ 0 := by simpa only [not_forall, exists_prop] using vanishes
    rw [add_zero, ← pr_of_ignored_column (fun x => s first = g x) (fun A A' b agree => ?_) nonzero e]
    · exact Law.pr_mono _ fun A right => right.symm
    refine Eq.congr_right (depends (A, b) (A', b) ?_)
    rintro (⟨i, k, digit⟩ | _) mem
    · exact congrArg (bit digit) (agree i k fun same => Finset.mem_compl.1 unseen (Finset.mem_image.2 ⟨_, mem, same⟩))
    · rfl
  have lucky : (P.lwe.secret.ex fun s => blind.pr fun x => s first = g x) ≤ 3 / 8 :=
    (Law.ex_comm _ blind _).trans_le <| blind.ex_le_const fun x =>
      (Law.pr_pi_apply (fun _ => centredBinomial P.η) first (· = g x)).trans_le (centredBinomial_mass_le size _)
  have vanishes : (P.lwe.secret.pr fun s => ∀ j ∈ ignored, s j = 0) ≤ (3 / 8) ^ 3 :=
    calc _ = (centredBinomial P.η).mass 0 ^ ignored.card :=
          (Law.pr_pi_forall_mem (fun _ => centredBinomial P.η) ignored fun _ => (· = 0)).trans (Finset.prod_const _)
      _ ≤ (centredBinomial P.η).mass 0 ^ 3 := pow_le_pow_of_le_one (Law.mass_nonneg _ _) (Law.mass_le_one _ _) many
      _ ≤ _ := pow_le_pow_left₀ (Law.mass_nonneg _ _) (centredBinomial_mass_le size 0) 3
  calc _ = P.lwe.secret.ex fun s => P.lwe.error.ex fun e => P.lwe.matrix.pr fun A => g (A, A *ᵥ s + e) = s first :=
        (Law.ex_comm P.lwe.matrix P.lwe.secret _).trans (Law.ex_congr _ fun s => Law.ex_comm P.lwe.matrix P.lwe.error _)
    _ ≤ _ := Law.ex_mono _ fun s => Law.ex_le_const _ (each s)
    _ ≤ 0.43 := by rw [Law.ex_add, ← Law.pr_eq]; linarith

/-- LWE is hard, with no assumption, at any cost at which a program must ignore three columns. -/
theorem Parameters.hard_of_cheap (P : Parameters) (size : P.η = 2 ∨ P.η = 3) {W : ℕ} (cheap : 2 * W + len Zq + 3 ≤ P.n₀) :
    P.Hard programs W := by
  refine (P.hard_programs_iff W).2 fun g program => ?_
  let first : Fin P.n₀ := ⟨0, by omega⟩
  obtain ⟨I, few, depends⟩ := program.dependsOnBits (IsProj.apply (δ := fun _ : Fin P.n₀ => Zq) first)
  exact ((Law.pr_mono _ fun p right => congrFun right first).trans
    (P.pr_guess_le size first (by omega) depends)).trans_lt (by norm_num)

end OneInstance

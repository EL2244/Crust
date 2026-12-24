import Superlinear.Levels.Layer

/-! # Products of predictors (Lemma 18.4, Step 2 and the last line)

A predictor comes with its own word length and its own number of cells. But the inner product of two lists is the sum of
the inner products of their parts. So the product of the guesses for the parts is a guess for the whole, and its
correlation is the product of theirs. Cutting each word into pieces gives a predictor for longer words, and cutting the
positions into groups gives a predictor for more cells. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
open Cells
variable {ι ι' ω ω' Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The mean of a product over independent parts of a uniform sample. -/
theorem ex_prod_parts {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (parts : X ≃ (Λ → Y))
    (f : Λ → Y → ℝ) : (unif X).ex (fun x => ∏ l, f l (parts x l)) = ∏ l, (unif Y).ex (f l) :=
  (ex_unif_equiv parts fun y => ∏ l, f l (y l)).trans (ex_unif_prod (Ω := fun _ : Λ => Y) f)

omit [DecidableEq Λ] in
theorem abs_prod_le_one {f : Λ → ℝ} (h : ∀ l, |f l| ≤ 1) : |∏ l, f l| ≤ 1 :=
  (abs_prod _ _).trans_le (prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => h l)

/-- A list, cut into one list for each group `l` of positions. -/
def byGroups {β : Type} (name : Λ × ι' ≃ ι) : (ι → β) ≃ (Λ → ι' → β) :=
  (name.symm.arrowCongr (Equiv.refl β)).trans (Equiv.curry _ _ _)

omit [DecidableEq Λ] in
/-- A map that keeps each position in its group is a bijection if it is one on each group, and conversely. -/
theorem bijective_iff_groups (name : Λ × ι' ≃ ι) {π : ι → ι} {πs : Λ → ι' → ι'}
    (within : ∀ p, π (name p) = name (p.1, πs p.1 p.2)) : Function.Bijective π ↔ ∀ l, Function.Bijective (πs l) := by
  -- This is what the lemmas on `moves` say about empty words.
  have same := (moves_conj name within (fun _ => ()) fun _ => ()).trans
    (tensor_moves πs (fun _ _ => ()) fun _ _ => ()).symm
  simp only [moves, implies_true, and_true, prod_ind] at same
  rw [← not_iff_not, ← ind_eq_zero, same, ind_eq_zero]

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Strings ω] [Fintype ω] [Strings ω'] [Fintype ω']

/-- Correlations multiply, for any way of cutting the lists into parts under which the true signs multiply. -/
theorem correlation_prod (parts : (ι → ω) ≃ (Λ → ι' → ω')) {σ : ι → ι} {σs : Λ → ι' → ι'}
    (signs : ∀ Y Z, character (fun p => Y (σ p)) Z = ∏ l, character (fun p => parts Y l (σs l p)) (parts Z l))
    (e : Λ → (ι' → ω') → (ι' → ω') → ℝ) :
    correlation (fun Y Z => ∏ l, e l (parts Y l) (parts Z l)) σ = ∏ l, correlation (e l) (σs l) := by
  simp only [correlation, score, signs, ← prod_mul_distrib, ← ex_prod_parts parts]

/-! ## Longer words -/

/-- The guess for words that consist of one piece for each element of `Λ`. -/
def longerWords (Λ : Type) [Fintype Λ] (e : (ι → ω) → (ι → ω) → ℝ) (Y Z : ι → Λ → ω) : ℝ :=
  ∏ l, e (fun i => Y i l) fun i => Z i l

theorem correlation_longerWords (e : (ι → ω) → (ι → ω) → ℝ) (σ : ι → ι) :
    correlation (longerWords Λ e) σ = correlation e σ ^ Fintype.card Λ := by
  rw [← card_univ, ← prod_const]
  refine correlation_prod (Equiv.piComm fun (_ : ι) (_ : Λ) => ω) (σs := fun _ => σ) (fun Y Z => ?_) fun _ => e
  simp only [character_pi]
  exact prod_comm

/-! ## More cells -/

variable {A : Type} [Strings A] [Fintype A] {μ : ℕ}

/-- The guess for positions that consist of one group for each element of `Λ`. -/
def moreCells (name : Λ × ι' ≃ ι) (e : (ι' → A) → (ι' → ω) → (ι' → ω) → ℝ) (α : ι → A) (Y Z : ι → ω) : ℝ :=
  ∏ l, e (byGroups name α l) (byGroups name Y l) (byGroups name Z l)

/-- Suppose that the cells `C` are copies of the cells `C'`, one copy in each group. Then a predictor for `C'` gives one
for `C`. The labels of different groups are independent, so the mean correlations multiply too. -/
theorem IsPredictor.moreCells {C : Cells ι A} {C' : Cells ι' A} {e : (ι' → A) → (ι' → ω) → (ι' → ω) → ℝ}
    (predictor : IsPredictor C' e μ) (name : Λ × ι' ≃ ι)
    (named : ∀ p a, C.move (name p) a = name (p.1, C'.move p.2 a)) :
    IsPredictor C (moreCells name e) (μ * Fintype.card Λ) := by
  have within (α : ι → A) (p : Λ × ι') : C.goal α (name p) = name (p.1, C'.goal (byGroups name α p.1) p.2) := named p _
  have valid_iff (α : ι → A) : Function.Bijective (C.goal α) ↔ ∀ l, Function.Bijective (C'.goal (byGroups name α l)) :=
    bijective_iff_groups name (within α)
  -- If the labels are not valid, the copy in some group answers 0.
  have silent {α : ι → A} (h : ¬Function.Bijective (C.goal α)) : ∃ l, ∀ Y Z, e (byGroups name α l) Y Z = 0 :=
    (not_forall.1 (mt (valid_iff α).2 h)).imp fun _ h Y Z => predictor.invalid _ Y Z h
  have invalid (α : ι → A) (Y Z : ι → ω) (h : ¬Function.Bijective (C.goal α)) : Recursion.moreCells name e α Y Z = 0 :=
    (silent h).elim fun l zero => prod_eq_zero (mem_univ l) (zero _ _)
  have product (α : ι → A) : correlation (Recursion.moreCells name e α) (origin (C.goal α)) =
      ∏ l, correlation (e (byGroups name α l)) (origin (C'.goal (byGroups name α l))) := by
    by_cases valid : Function.Bijective (C.goal α)
    · have sameGroup (l : Λ) (p : ι') :
          origin (C.goal α) (name (l, p)) = name (l, origin (C'.goal (byGroups name α l)) p) :=
        valid.1 (by rw [apply_origin valid, within, apply_origin ((valid_iff α).1 valid l)])
      refine correlation_prod (byGroups name) (fun Y Z => ?_) fun l => e (byGroups name α l)
      simp only [character_pi]
      rw [← name.prod_comp, Fintype.prod_prod_type]
      simp only [sameGroup]
      rfl
    · obtain ⟨l, zero⟩ := silent valid
      rw [correlation_eq_zero fun Y Z => invalid α Y Z valid, prod_eq_zero (mem_univ l) (correlation_eq_zero zero _)]
  refine ⟨fun α Y Z => abs_prod_le_one fun l => predictor.bounded _ _ _, invalid, ?_⟩
  simp only [product, abs_prod]
  rw [ex_prod_parts (byGroups name) fun _ α => |correlation (e α) (origin (C'.goal α))|, prod_const, card_univ, pow_mul,
    ← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) predictor.mean _

/-- A program that predicts for the cells `T` gives one for any `k` times as many cells, however they lie. The `k`
copies count towards its batch. -/
theorem Predicts.many {O : Oracle} {N c : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (predicts : Predicts O N (arrays T A) ω c μ) (C : Cells ι A) (k : ℕ) (pos : 0 < k)
    (size : Fintype.card ι = k * Fintype.card T * Fintype.card A) (batch : N ∣ k) :
    Predicts O 1 C ω (k * c) (μ * k) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, pos⟩⟩
  obtain ⟨e, runs, predictor⟩ := predicts
  obtain ⟨name, named⟩ :
      ∃ name : Fin k × T × A ≃ ι, ∀ p a, C.move (name p) a = name (p.1, (arrays T A).move p.2 a) := by
    obtain ⟨name, named⟩ := C.exists_names (Fin k × T) (by simpa using size)
    exact ⟨(Equiv.prodAssoc _ _ _).symm.trans name, fun _ _ => named _ _⟩
  have input : HasCirc (fun (x : (ι → A) × (ι → ω) × (ι → ω)) l =>
    (fun i => x.1 (name (l, i)), fun i => x.2.1 (name (l, i)), fun i => x.2.2 (name (l, i)))) 0 := by gates
  have copies := runs.each (N' := 1) (Fin k) (by simpa using batch)
  have program := copies.substitute input (Circ.const (α := Unit) fun _ => ()) fun _ _ _ => rfl
  refine ⟨moreCells name e, program.finish (fun _ _ => rfl) (by simp), ?_⟩
  simpa only [Fintype.card_fin] using predictor.moreCells name named

end Superlinear.Recursion

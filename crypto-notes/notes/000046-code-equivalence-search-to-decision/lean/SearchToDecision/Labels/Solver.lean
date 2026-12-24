import SearchToDecision.Labels.Shortlist
import SearchToDecision.Circuits.Elimination
import SearchToDecision.Circuits.Tests
import SearchToDecision.Circuits.Samples

/-!
# Shortlists give a weak solver

For each pair of columns, a circuit sets up the linear system of `Labels/Shortlist` and tests it by Gaussian elimination. So to
get a weak solver, it is enough to produce a shortlist for a quarter of the codes. Lemmas 7.1, 8.1(b) and 11.2 all get their
solvers in this way.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

section
variable {F α ε υ ρ ι : Type} [Field F] [Fintype ρ] [Fintype ι] {g : ℕ}

/-- The left sides of the equations in `CanMatch`, as functions of the entries `v` of `S` and `Z`. -/
def matchEquations (g : ℕ) (L : ι → ι → Bool) (Y₁ Y₂ : Matrix ρ ι F) (j : ι) (v : (ρ × ρ) ⊕ (ι × ι) → F) : (ρ × ι) ⊕ ρ → F
  | .inl (r, c) => if Crowded g L c then 0 else
      ((of fun r r' => v (.inl (r, r'))) * Y₂ : Matrix ρ ι F) r c - (Y₁ * restrictTo L (of fun i c => v (.inr (i, c)))) r c
  | .inr r => ((of fun r r' => v (.inl (r, r'))) * Y₂ : Matrix ρ ι F) r j

theorem isLinearMap_matchEquations (g : ℕ) (L : ι → ι → Bool) (Y₁ Y₂ : Matrix ρ ι F) (j : ι) :
    IsLinearMap F (matchEquations g L Y₁ Y₂ j) := by
  have entry (Z : Matrix ι ι F) (i c) : restrictTo L Z i c = Z i c * if L i c then 1 else 0 := by simp [restrictTo]
  refine ⟨fun v w => funext ?_, fun a v => funext ?_⟩
  · rintro (⟨r, c⟩ | r) <;>
      simp only [matchEquations, Matrix.mul_apply, entry, of_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    split_ifs
    exacts [(add_zero _).symm, add_sub_add_comm ..]
  · rintro (⟨r, c⟩ | r) <;>
      simp only [matchEquations, Matrix.mul_apply, entry, of_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ a,
        ← Finset.mul_sum]
    split_ifs
    exacts [(mul_zero _).symm, (mul_sub ..).symm]

theorem canMatch_iff_exists (L : ι → ι → Bool) (Y₁ Y₂ : Matrix ρ ι F) (i j : ι) :
    CanMatch g L Y₁ Y₂ i j ↔ ∃ v, matchEquations g L Y₁ Y₂ j v = Sum.elim (fun _ => 0) fun r => Y₁ r i := by
  constructor
  · rintro ⟨S, Z, equations, matched⟩
    refine ⟨Sum.elim (fun x => S x.1 x.2) fun x => Z x.1 x.2, funext ?_⟩
    rintro (⟨r, c⟩ | r)
    · exact ite_eq_left_iff.2 fun uncrowded => sub_eq_zero.2 (equations r c uncrowded)
    · exact matched r
  · rintro ⟨v, solves⟩
    exact ⟨of fun r r' => v (.inl (r, r')), of fun i c => v (.inr (i, c)),
      fun r c uncrowded => sub_eq_zero.1 (ite_eq_left_iff.1 (congrFun solves (.inl (r, c))) uncrowded),
      fun r => congrFun solves (.inr r)⟩

variable [Fintype F] [Bits F] [Bits α] {M : Machine F}

/-- A circuit tests whether a linear system has a solution, by trying the one that a generalized inverse gives. -/
theorem Machine.Decides.solvable [Fintype ε] [Fintype υ] [M.Fits ε] [M.Fits υ] [M.Fits Unit] {Φ : α → (υ → F) → ε → F}
    {t : α → ε → F} (linear : ∀ x, IsLinearMap F (Φ x)) (hΦ : ∀ v e, M.Poly (fun x => Φ x v e) 20)
    (ht : ∀ e, M.Poly (fun x => t x e) 0) : M.Decides (fun x => ∃ v, Φ x v = t x) 30 := by
  classical
  let A (x : α) : Matrix ε υ F := LinearMap.toMatrix' ((linear x).mk' _)
  have represents (x v) : A x *ᵥ v = Φ x v := LinearMap.toMatrix'_mulVec _ v
  have hA : M.Poly A 22 := .of_entries fun e u => hΦ (Pi.single u 1) e
  have hb : M.Poly (fun x => replicateCol Unit (t x)) 2 := .of_entries fun e _ => ht e
  refine Decides.congr ((hA.mul (hA.generalizedInverse.mul hb)).matrix_eq hb).mono fun x => ?_
  rw [← replicateCol_mulVec, ← replicateCol_mulVec, replicateCol_inj]
  refine ⟨fun ⟨v, solves⟩ => ?_, fun solves => ⟨_, (represents x _).symm.trans solves⟩⟩
  rw [← solves, ← represents, mulVec_mulVec, mulVec_mulVec, mul_generalizedInverse_mul]

variable [M.Fits ρ] [M.Fits ι] [M.Fits Unit] [M.Fits ((ρ × ι) ⊕ ρ)] [M.Fits ((ρ × ρ) ⊕ (ι × ι))]

theorem Machine.decides_canMatch (g : ℕ) (i j : ι) :
    M.Decides (fun x : (Matrix ρ ι F × Matrix ρ ι F) × (ι → ι → Bool) => CanMatch g x.2 x.1.1 x.1.2 i j) 30 := by
  have input : M.Poly (fun x : (Matrix ρ ι F × Matrix ρ ι F) × (ι → ι → Bool) => x) 0 := .id
  have listed (i j : ι) := ((input.snd.apply i).apply j).isTrue
  have rivals (j j' : ι) : M.Decides (fun x : (Matrix ρ ι F × Matrix ρ ι F) × _ => Rivals x.2 j j') 7 :=
    .any fun i => (listed i j).and (listed i j')
  have crowded (j : ι) : M.Decides (fun x : (Matrix ρ ι F × Matrix ρ ι F) × _ => Crowded g x.2 j) 9 := .le_card (rivals j) _
  have restricted (Z : Matrix ι ι F) : M.Poly (fun x : (Matrix ρ ι F × Matrix ρ ι F) × _ => restrictTo x.2 Z) 10 :=
    .of_entries fun i j => (listed i j).ite (.const (Z i j)) (.const 0)
  have image (S : Matrix ρ ρ F) := (Poly.const S).mul input.fst.snd
  refine .congr (.solvable (fun x => isLinearMap_matchEquations g x.2 x.1.1 x.1.2 j) (fun v => ?_) ?_)
    fun x => canMatch_iff_exists x.2 x.1.1 x.1.2 i j
  · rintro (⟨r, c⟩ | r)
    · exact ((crowded c).ite (.const 0) (.op (· - ·) ((image _).entry r c) ((input.fst.fst.mul (restricted _)).entry r c))).mono
    · exact ((image _).entry r j).mono
  · rintro (_ | r)
    exacts [.const 0, input.fst.fst.entry r i]

end

section
variable {F ρ ι : Type} [Field F] [Fintype F] [Bits F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {M : Machine F} {δ s s' p p' : ℝ}

variable (ρ ι) in
/-- For a quarter of the codes, a randomized circuit of cost `s` outputs a shortlist with probability `p`, whatever the secret
map and the generator matrices are. -/
def Machine.Shortlists (M : Machine F) (δ s p : ℝ) : Prop :=
  ∃ κ : Matrix ρ ι F × Matrix ρ ι F → Law (ι → ι → Bool), M.Samples κ s ∧
    1 / 4 ≤ ℙ[Y : Matrix ρ ι F, ∀ (g : MonomialMap F ι) (S S' : Matrix ρ ρ F), IsUnit S → IsUnit S' →
      p ≤ (κ (S * Y, S' * Y * g.matrix)).pr (IsShortlist δ g.perm)]

omit [DecidableEq ι] in
/-- To bound the number of rivals, it is enough to find a rare relation that holds between their partners. -/
theorem IsShortlist.of_relation {π : Equiv.Perm ι} {L : ι → ι → Bool} (R : ι → ι → Prop) (rare : ℙ[x : ι × ι, R x.1 x.2] ≤ δ)
    (contains : ∀ j, L (π j) j) (related : ∀ i j j', L i j → L i j' → R (π j) (π j')) : IsShortlist δ π L :=
  ⟨contains, le_trans (Law.pr_mono _ fun x ⟨i, first, second⟩ => related i x.1 x.2 first second)
    ((pr_unif_equiv (π.prodCongr π) fun x => R x.1 x.2).trans_le rare)⟩

theorem Machine.Shortlists.mono (lists : M.Shortlists ρ ι δ s p) (cost : s ≤ s') (chance : p' ≤ p) : M.Shortlists ρ ι δ s' p' :=
  let ⟨κ, samples, many⟩ := lists
  ⟨κ, samples.mono cost, many.trans (Law.pr_mono _ fun _ works g S S' unit unit' => chance.trans (works g S S' unit unit'))⟩

theorem Machine.Shortlists.finds [DecidableEq F] [M.Fits ρ] [M.Fits ι] [M.Fits Unit] [M.Fits ((ρ × ι) ⊕ ρ)]
    [M.Fits ((ρ × ρ) ⊕ (ι × ι))] {g : ℕ} (lists : M.Shortlists ρ ι (1 / g ^ 2) s p) (pos : 0 < g)
    (rigid : ℙ[Y : Matrix ρ ι F, ¬Rigid g Y] ≤ 1 / 8) : M.Finds ρ ι (s + 1) p (1 / 8) := by
  classical
  obtain ⟨κ, samples, many⟩ := lists
  let solve (x : Matrix ρ ι F × Matrix ρ ι F) (L : ι → ι → Bool) (i j : ι) : Bool := decide (CanMatch g L x.1 x.2 i j)
  refine ⟨_, samples.map solve (Poly.pi fun i => Poly.pi fun j => (decides_canMatch g i j).poly).computes, ?_⟩
  suffices 1 / 4 ≤ ℙ[Y, WorksOn (fun x => (κ x).map (solve x)) p Y] + ℙ[Y : Matrix ρ ι F, ¬Rigid g Y] by
    linarith only [this, rigid]
  refine many.trans (Law.pr_le_add _ fun Y works => or_iff_not_imp_right.2 fun hY h S S' unit unit' => ?_)
  refine (works h S S' unit unit').trans ((Law.pr_mono _ fun L short => ?_).trans_eq (Law.pr_map ..).symm)
  exact funext₂ fun i j => decide_eq_decide.2 ((not_not.1 hY).canMatch_iff pos short unit unit')

end

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- **Lemma 8.1(a).** There is a constant `δ` such that shortlists with a fraction `δ` of rivals give the permutation. -/
theorem finds_of_shortlists :
    ∃ δ > 0, ∀ᶠ X in large F A, ∀ s p, X.Shortlists X.Row X.Col δ s p → X.Finds X.Row X.Col (s + 1) p (1 / 8) := by
  classical
  obtain ⟨g, pos, rigid⟩ := large_rigid F A
  refine ⟨1 / g ^ 2, by positivity, ?_⟩
  filter_upwards [rigid, large_isLarge F A 2, large_dimension F A 0] with X rigid hX dimension s p lists
  have k_le : X.k ≤ X.N := dimension.2
  have N_le : X.N ≤ X.N * X.N := Nat.le_mul_self _
  have width : 2 * (X.N * X.N) ≤ X.width := sq X.N ▸ hX.width_ge
  have : X.Fits Unit := ⟨by linarith [Fintype.card_unit, hX.length_ge]⟩
  have : X.Fits ((X.Row × X.Col) ⊕ X.Row) :=
    ⟨by rw [Fintype.card_sum, Fintype.card_prod]; linarith [Nat.mul_le_mul_right X.N k_le]⟩
  have : X.Fits ((X.Row × X.Row) ⊕ (X.Col × X.Col)) :=
    ⟨by rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]; linarith [Nat.mul_le_mul k_le k_le]⟩
  exact lists.finds pos rigid

/-- Unless there is a weak solver, no circuit with polynomial overhead makes such shortlists. -/
theorem no_shortlists : ∃ δ > 0, ∀ c : ℕ, ∀ᶠ X in hard F A, ¬X.Shortlists X.Row X.Col δ (X.N ^ c * X.s) (1 / X.N ^ c) := by
  obtain ⟨δ, pos, finds⟩ := finds_of_shortlists F A
  refine ⟨δ, pos, fun c => ?_⟩
  filter_upwards [of_large finds, hard_not_finds F A (c + 1), of_large (large_le_length F A 2), of_large (large_one_le_s F A)]
    with X finds none two one lists
  have one_le := X.one_le_length
  refine none ((finds _ _ lists).mono ?_ (by gcongr; omega) le_rfl)
  calc X.N ^ c * X.s + 1 ≤ X.N ^ c * X.s + X.N ^ c * X.s := by bound
    _ = X.N ^ c * 2 * X.s := by ring
    _ ≤ X.N ^ (c + 1) * X.s := by grw [two, pow_succ]

end SearchToDecision

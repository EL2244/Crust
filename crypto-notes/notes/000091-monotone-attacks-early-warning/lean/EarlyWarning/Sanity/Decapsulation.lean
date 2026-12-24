import EarlyWarning.Correctness.ReedSolomon
import EarlyWarning.Programs.Scheme
import EarlyWarning.Sanity.BerlekampWelch

/-!
# A routine that finds the polynomial that fits

It runs the Berlekamp–Welch algorithm for each possible number of errors, and keeps the first result that fits.
-/

noncomputable section
namespace EarlyWarning.BerlekampWelch
open Matrix

theorem card_pairs : Fintype.card (Fin J × Fin J) = 225 := by rw [Fintype.card_prod, Fintype.card_fin, J_eq]

/-- The entries that are not erased. -/
def kept (z : Entries) : Finset (Fin J × Fin J) := {x | (z x.1 x.2).val < M}

/-- Those of them at which `P` differs from `z`. -/
def wrong (P : Secret) (z : Entries) : Finset (Fin J × Fin J) := {x ∈ kept z | encode P x.1 x.2 ≠ z x.1 x.2}

theorem fits_iff {P : Secret} {z : Entries} : Fits P z ↔ 2 * (wrong P z).card + K ≤ (kept z).card := Iff.rfl

scoped instance (P : Secret) (z : Entries) : Decidable (Fits P z) := Classical.propDecidable _

theorem card_kept_le (z : Entries) : (kept z).card ≤ 225 := (Finset.card_le_univ _).trans card_pairs.le

/-! ## The algorithm -/

def evaluationPoint (x : Fin J × Fin J) : ZMod M := (x.1 * J + x.2 : ℕ)

/-- The result of the Berlekamp–Welch algorithm, if there are `e` errors. -/
def candidate (e : ℕ) (z : Entries) : Secret :=
  message evaluationPoint K e (fun x => if (z x.1 x.2).val < M then 1 else 0) fun x => (z x.1 x.2).val

theorem candidate_eq {P : Secret} {z : Entries} (fits : Fits P z) : candidate (wrong P z).card z = P := by
  refine message_eq (kept := kept z) (by simp [kept]) (fun x mem right => ?_) evaluationPoint_injective (fits_iff.1 fits)
  have : encode P x.1 x.2 = z x.1 x.2 := not_not.1 fun h => right (Finset.mem_filter.2 ⟨mem, h⟩)
  rw [← this, encode, val_natCast_val, ZMod.natCast_zmod_val, powers_mulVec, evaluationPoint]

/-- Keep `P` if it fits, and otherwise try `e` errors. A polynomial that fits has at most `(225 - K) / 2 < 105` errors. -/
def improve (z : Entries) (P : Secret) (e : Fin 105) : Secret := if Fits P z then P else candidate e z

def decode (z : Entries) : Secret := Finset.univ.toList.foldl (improve z) 0

theorem fits_decode {P : Secret} {z : Entries} (fits : Fits P z) : Fits (decode z) z := by
  have first (l : List (Fin 105)) (P₀) (h : Fits P₀ z ∨ ∃ e ∈ l, Fits (candidate e z) z) : Fits (l.foldl (improve z) P₀) z := by
    induction l generalizing P₀ with
    | nil => simpa using h
    | cons e l ih =>
      refine ih _ ?_
      simp only [List.mem_cons, exists_eq_or_imp] at h
      rw [improve]
      split_ifs with already
      exacts [.inl already, h.resolve_left already]
  have few : (wrong P z).card < 105 := by linarith [fits_iff.1 fits, card_kept_le z, K_eq]
  rw [decode]
  exact first _ _ (.inr ⟨⟨_, few⟩, Finset.mem_toList.2 (Finset.mem_univ _), by rwa [candidate_eq fits]⟩)

/-! ## Its running time -/

/-- 2 for a correct entry, 1 for an erased one and 0 for an incorrect one. -/
def score (a z : 𝔽) : ℕ := if z.val < M then if a = z then 2 else 0 else 1

/-- The scores can be added up in the field, since their sum is less than `q`. -/
theorem fits_iff_score (P : Secret) (z : Entries) :
    Fits P z ↔ K + 225 ≤ (∑ x : Fin J × Fin J, (score (encode P x.1 x.2) (z x.1 x.2) : 𝔽)).val := by
  have count : ∑ x : Fin J × Fin J, score (encode P x.1 x.2) (z x.1 x.2) + 2 * (wrong P z).card = (kept z).card + 225 := by
    rw [← card_pairs, Fintype.card_eq_sum_ones, wrong, kept, Finset.filter_filter, Finset.card_filter, Finset.card_filter,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold score; split_ifs <;> first | rfl | tauto
  have := card_kept_le z
  have := q_eq
  rw [← Nat.cast_sum, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), fits_iff]
  omega

theorem computes_fits : Computes (fun x : Entries × Secret => decide (Fits x.2 x.1)) (2 ^ 28) := by
  have one : Computes (fun x : 𝔽 × 𝔽 => (score x.1 x.2 : 𝔽)) _ :=
    (((Computes.table fun z : 𝔽 => decide (z.val < M)).comp_wiring fun x : 𝔽 × 𝔽 => x.2).ite
      ((IsWiring.id.fst.computes.decideEq IsWiring.id.snd.computes).ite (.wiring fun _ => 2) (.wiring fun _ => 0))
      (.wiring fun _ => 1)).congr fun x => by unfold score; split_ifs <;> simp
  have total := Computes.sum (.pi fun p : Fin J × Fin J => one.comp_wiring fun x : Entries × Entries => (x.1 p.1 p.2, x.2 p.1 p.2))
  have test := (Computes.table fun total : 𝔽 => decide (K + 225 ≤ total.val)).comp
    (total.comp ((computes_encode.comp_wiring fun x : Entries × Secret => x.2).pair IsWiring.id.fst.computes))
  refine (test.congr fun x => decide_eq_decide.2 (fits_iff_score x.2 x.1).symm).mono ?_
  simp only [card_pairs, card_field, size_zmod, size_bool]
  norm_num [q_eq]

/-- One element of the small field for each pair `(i, j)`. -/
abbrev Symbols := Fin J × Fin J → ZMod M

theorem computes_product : Computes (fun (x : Symbols × Symbols) i => x.1 i * x.2 i) 450 :=
  (Computes.pi fun i => (IsWiring.id.fst.eval i).computes.mul (IsWiring.id.snd.eval i).computes).mono (by rw [card_pairs]; norm_num)

theorem computes_solveMasked (κ : Type) [Fintype κ] [DecidableEq κ] (few : Fintype.card κ ≤ 224) :
    Computes (fun x : Symbols × Matrix (Fin J × Fin J) κ (ZMod M) × Symbols => solveMasked x.1 x.2.1 x.2.2) (2 ^ 29) := by
  have input : IsWiring fun x : Symbols × Matrix (Fin J × Fin J) κ (ZMod M) × Symbols => x := .id
  have left := Computes.matrix (f := fun x : Symbols × Matrix (Fin J × Fin J) κ (ZMod M) × Symbols => of fun i j => x.1 i * x.2.1 i j)
    fun i j => (input.fst.eval i).computes.mul (input.snd.fst.entry i j).computes
  have solved := computes_solveLinear.comp (left.pair (computes_product.comp_wiring _ (input.fst.prodMk input.snd.snd)))
  refine (solved.congr fun x => by rw [solveMasked]).mono ?_
  replace few : (Fintype.card κ : ℝ) ≤ 224 := by exact_mod_cast few
  have square := mul_le_mul_of_nonneg_left few (Nat.cast_nonneg (Fintype.card κ))
  rw [card_pairs, show (M : ℝ) = 757 by norm_num [M_eq]]
  norm_num only
  linarith

theorem computes_locator {e : ℕ} (few : e < 105) :
    Computes (fun x : Symbols × Symbols => locator evaluationPoint K e x.1 x.2) (2 ^ 29 + 2 ^ 18) := by
  have input : IsWiring fun x : Symbols × Symbols => x := .id
  have matrix : Computes (fun x : Symbols × Symbols => keyEquations evaluationPoint K e x.2) _ := .matrix (T := 0 + 0 + 2) fun
    | i, .inl d => (input.snd.eval i).computes.mul (IsWiring.const (-powers evaluationPoint e i d)).computes
    | i, .inr d => (IsWiring.const (powers evaluationPoint (e + K) i d)).computes.mono (by norm_num)
  have target := computes_product.comp_wiring _ (input.snd.prodMk (.const fun i => evaluationPoint i ^ e))
  have solved := (computes_solveMasked (Fin e ⊕ Fin (e + K)) (by simp; linarith [K_eq])).comp
    (input.fst.computes.pair (matrix.pair target))
  have values := (IsWiring.const fun i => evaluationPoint i ^ e).computes.vectorAdd
    ((IsWiring.const (powers evaluationPoint e)).computes.mulVec (solved.wiring_comp fun x d => x (.inl d)))
  refine (values.congr fun x => by rw [locator, Function.comp_def]).mono ?_
  have : (e : ℝ) < 105 := by exact_mod_cast few
  simp only [card_pairs, Fintype.card_sum, Fintype.card_fin]
  norm_num [K_eq]
  linarith

theorem computes_candidate {e : ℕ} (few : e < 105) : Computes (candidate e) (3 * 2 ^ 29) := by
  have input : IsWiring fun x : Symbols × Symbols => x := .id
  have mask := computes_product.comp (input.fst.computes.pair (computes_locator few))
  have solved := (computes_solveMasked (Fin K) (by rw [Fintype.card_fin, K_eq]; norm_num)).comp
    (mask.pair ((IsWiring.const (powers evaluationPoint K)).prodMk input.snd).computes)
  have entrywise (f : 𝔽 → ZMod M) := Computes.pi fun p : Fin J × Fin J => (Computes.table f).comp_wiring fun z : Entries => z p.1 p.2
  have result := solved.comp ((entrywise fun z => if z.val < M then 1 else 0).pair (entrywise fun z => z.val))
  refine (result.congr fun z => by rw [candidate, message]).mono ?_
  simp only [card_pairs, card_field, size_zmod]
  norm_num [q_eq]

theorem computes_decode : Computes decode (0.8 * 2 ^ 38) := by
  have step (e : Fin 105) : Computes (fun x : Entries × Secret => improve x.1 x.2 e) _ :=
    (computes_fits.ite IsWiring.id.snd.computes ((computes_candidate e.2).comp_wiring fun x : Entries × Secret => x.1)).congr
      fun x => by rw [improve]
  refine ((Computes.foldl step (IsWiring.const 0).computes Finset.univ.toList).congr fun z => by rw [decode]).mono ?_
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin, size_secret]
  norm_num

end EarlyWarning.BerlekampWelch

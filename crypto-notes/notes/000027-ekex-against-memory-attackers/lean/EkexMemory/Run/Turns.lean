import EkexMemory.Run.Forms
import EkexMemory.Run.Hides
import EKEX.Masks.Negation
import EKEX.Run.RoundHybrids

/-! # Bob's mask hides which forms he negated

First we let the shuffle move the eight permanently marked coordinates. It then absorbs Bob's exchanges, and the signs of his four
pairs can be changed one pair at a time. Finally we fix the eight coordinates again. -/

noncomputable section
namespace EkexMemory
open Matrix EKEX Finset

section
open Masks
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {O : Observers} {T ρ : ℝ} {h q : ℕ} {pair : Fin q × Bool ↪ I} {A : Finset I}
  {r : Code p I → Code p I → ℝ} (place : Fin 4 × Bool ↪ I)

/-- The coordinates of the pairs `k` with `s k`. -/
def pairsOf (s : Fin 4 → Bool) : Finset I := ({k | s k.1} : Finset (Fin 4 × Bool)).map place

theorem pairsOf_subset (s) : pairsOf place s ⊆ univ.map place := map_subset_map.2 (subset_univ _)

theorem place_mem_pairsOf {s k} : place k ∈ pairsOf place s ↔ s k.1 := by rw [pairsOf, mem_map']; simp

variable (short : Fintype.card I ≤ 2 ^ 14) (test : PairTest O T ρ pair r) (marked : ∀ k, pair k ∈ A) (apart : Disjoint (univ.map place) A)
include short test marked apart

theorem test_pairsOf (s) : PairTest O (T + overhead) ρ pair (negating (pairsOf place s) r) :=
  test.negating short fun k mem => disjoint_left.1 apart (pairsOf_subset place s mem) (marked k)

/-- Once the shuffle moves them, the signs of the pairs do not matter. -/
theorem eight_signs {τ ε : ℝ} (hard : O.Unmatchable p (T + overhead + overhead + overhead + overhead) (Fintype.card I) h #A q τ ε)
    (s s') : |onCopies h A (negating (pairsOf place s) r) - onCopies h A (negating (pairsOf place s') r)| ≤ 8 * (τ * ρ + ε) := by
  let f (s) := onCopies h A (negating (pairsOf place s) r)
  have outside (k) : place k ∉ A := disjoint_left.1 apart (mem_map_of_mem _ (mem_univ k))
  have one (s s' : Fin 4 → Bool) (k) (same : ∀ l, l ≠ k → s' l = s l) : |f s - f s'| ≤ 2 * (τ * ρ + ε) := by
    have two := two_signs short (test_pairsOf place short test marked apart s) le_rfl marked hard (outside (k, false))
      (outside (k, true)) (by simp)
    by_cases equal : s' k = s k
    · rw [show s' = s from funext fun l => if e : l = k then e ▸ equal else same l e, sub_self, abs_zero]
      exact (abs_nonneg _).trans two
    have signs (i : I) : decide (i ∈ pairsOf place s') =
        (decide (i ∈ ({place (k, false), place (k, true)} : Finset I)) ^^ decide (i ∈ pairsOf place s)) := by
      by_cases mem : i ∈ univ.map place
      · obtain ⟨⟨l, c⟩, -, rfl⟩ := mem_map.1 mem
        by_cases e : l = k
        · cases c <;> simp [place_mem_pairsOf, e, Bool.eq_not_of_ne equal]
        · simp [place_mem_pairsOf, e, same l e]
      · have ne (k) : i ≠ place k := fun e => mem (e ▸ mem_map_of_mem _ (mem_univ k))
        simp [ne, fun s => notMem_mono (pairsOf_subset place s) mem]
    rwa [show negating {place (k, false), place (k, true)} (negating (pairsOf place s) r) = negating (pairsOf place s') r from
      funext fun U => funext fun V => congrArg (r U) (Submodule.ext fun x => by
        simp only [mem_negateOn, signs, Run.sign_xor, mul_assoc])] at two
  have many (K : Finset (Fin 4)) : |f s - f fun k => if k ∈ K then s' k else s k| ≤ #K * (2 * (τ * ρ + ε)) := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert k K new ih =>
      rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul]
      exact (abs_sub_le ..).trans (add_le_add ih (one _ _ k fun l ne => by simp [ne]))
  have := many univ
  simp only [mem_univ, ite_true, card_univ, Fintype.card_fin, Nat.cast_ofNat] at this
  exact this.trans_eq (by ring)

/-- Any two signed permutations of the pairs look alike under a shuffle that fixes them. -/
theorem turns_alike {τ ε : ℕ → ℝ} (hard : ∀ i < 8,
      O.Unmatchable p (T + overhead + overhead + overhead + overhead) (Fintype.card I) h (#A + i) q (τ i) (ε i))
    (s s') {σ σ' : Equiv.Perm I} (fix : ∀ i ∈ A, σ i = i) (fix' : ∀ i ∈ A, σ' i = i) :
    |onCopies h (univ.map place ∪ A) (fun U V => negating (pairsOf place s) r U (V.restrict σ)) -
      onCopies h (univ.map place ∪ A) (fun U V => negating (pairsOf place s') r U (V.restrict σ'))| ≤
        2 * (∑ i ∈ range 8, τ i + 4 * τ 0) * ρ + 2 * (∑ i ∈ range 8, ε i + 4 * ε 0) := by
  have unmarked (s) {σ : Equiv.Perm I} (fix : ∀ i ∈ A, σ i = i) :
      |onCopies h (univ.map place ∪ A) (fun U V => negating (pairsOf place s) r U (V.restrict σ)) -
        onCopies h A (negating (pairsOf place s) r)| ≤ (∑ i ∈ range 8, τ i) * ρ + ∑ i ∈ range 8, ε i := by
    have inner := test_pairsOf place short test marked apart s
    have cheap : Cheap fun x : Code p I × Code p I => Law.pure (x.1, x.2.restrict σ) := by clear * - short; cheap
    have outer : PairTest O (T + overhead + overhead) ρ pair fun U V => negating (pairsOf place s) r U (V.restrict σ) :=
      ⟨bias_after inner.bias cheap, fun _ _ _ _ => inner.range .., fun _ _ _ _ left right => inner.reads _ _ _ _ left (by
        simp only [keptBy_restrict fun k => fix _ (marked k), right])⟩
    have eight : #(univ.map place) = 8 := card_map _
    have := unmark_all short (outer.mono (le_add_of_nonneg_right overhead_nonneg)) marked _ apart (eight ▸ hard)
    rwa [eight, show (onCopies h A fun U V => negating (pairsOf place s) r U (V.restrict σ)) = onCopies h A (negating (pairsOf place s) r) by
      simp only [onCopies, restrict_mul]
      exact ex_shuffle_right fix fun π => (randomCode p I h).ex fun U => negating (pairsOf place s) r U (U.restrict π)] at this
  have before := abs_le.1 (unmarked s fix)
  have signs := abs_le.1 (eight_signs place short test marked apart (hard 0 (by omega)) s s')
  have after := abs_le.1 (unmarked s' fix')
  rw [abs_le]
  constructor <;> linarith [before.1, before.2, signs.1, signs.2, after.1, after.2]

end

open Run Schedule
variable {P : Parameters} {r : ℕ} {O : Observers} {T τ ε : ℝ}

/-- A signed permutation of the value, on all coordinates of Bob's code. -/
def widened (P : Parameters) (r : ℕ) (g : Signed (Fin 8)) : Signed (P.schedule.Wide r) :=
  after _ (after _ (g.1.sumCongr (.refl _), Sum.elim g.2 fun _ => false))

theorem wideTurn_reflections (s) : P.schedule.wideTurn r (reflections s) = signed (widened P r (turning s)) := by
  refine LinearMap.ext fun z => funext ?_
  rintro (k | k | i | j)
  exacts [(one_mul _).symm, (one_mul _).symm, congrFun (reflections_eq_signed s fun j => z (.inr (.inr (.inl j)))) i, (one_mul _).symm]

/-- A code and a shuffled copy with `g` applied to it, as far as the pairs keep them. -/
def signedPair {I : Type} [Coordinates I] {q : ℕ} (μ : Law (Code 53 I)) (A : Finset I) (pair : Fin q × Bool ↪ I) (g : Signed I) :=
  μ.bind fun U => (shuffle A).map fun π => (keptBy pair U, keptBy pair (Run.flip g.2 ((U.restrict π).restrict g.1)))

variable (valid : P.schedule.Valid) (lt : r < P.last)
include valid lt

/-- What is hidden on the hull of Bob's code is hidden on the code. -/
theorem hidesTurn_of_hull {s s'} (hidden : O.Indist T τ ε
    (signedPair (randomCode 53 _ (P.schedule.hullDim r + P.schedule.added r)) (P.schedule.wideMarked r) (P.schedule.addedPair r) (widened P r (turning s)))
    (signedPair (randomCode 53 _ (P.schedule.hullDim r + P.schedule.added r)) (P.schedule.wideMarked r) (P.schedule.addedPair r) (widened P r (turning s')))) :
    P.schedule.HidesTurn r O (T - overhead) τ ε (reflections s) (reflections s') := by
  simp only [HidesTurn, turnedPair, wideTurn_reflections, push_signed]
  generalize widened P r (turning s) = g, widened P r (turning s') = g' at hidden ⊢
  replace lt : r < P.schedule.last := lt
  generalize P.schedule = S at *
  have steps := valid.2.2 r lt
  have sized := valid.2.1 r lt.le
  have card : Fintype.card (S.Wide r) = S.length r + S.added r := by
    rw [Fintype.card_congr steps.order]; simp [Schedule.length, add_comm]
  have law : S.wideLaw r 53 = (randomCode 53 _ (S.hullDim r + S.added r)).map (ofHull (S.excess r + S.added r)) := by
    have := sized.2.1
    rw [wideLaw, codeLaw, card]
    congr 2
    unfold hullDim added at *; omega
  simp only [law, Law.map_bind, ofHull]
  split_ifs with low
  · exact weaken hidden (by linarith [overhead_pos]) le_rfl le_rfl
  by_cases none : S.pairs r = 0
  · -- Above rate ½ there are no pairs, and the observer takes duals.
    have all (Y : Code 53 (S.Wide r)) : keptBy (S.addedPair r) Y = Y :=
      Submodule.ext fun x => mem_keptBy.trans (and_iff_left fun k => absurd k.2 (by unfold addedPairs; omega))
    simpa only [signedPair, all, Law.bind_bind, Law.map_bind, dual_flip, dual_restrict, Law.bind_pure_comp, Law.bind_map, Law.map_map] using
      prepared hidden (valid.cheap_duals lt) (sub_add_cancel T _).le
  · -- At rate ½ the code is its own dual.
    have zero : S.excess r + S.added r = 0 := by have := steps.2.2.1; unfold added at *; omega
    have size : 2 * (S.hullDim r + S.added r) = Fintype.card (S.Wide r) := by unfold Sized hullDim at *; omega
    rw [(codeLaw_of_nonpos (p := 53) (I := S.Wide r) (x := 0) (h := S.hullDim r + S.added r) (by omega) le_rfl).symm.trans
      (codeLaw_of_nonneg (h := S.hullDim r + S.added r) (by omega) le_rfl)] at hidden
    exact weaken hidden (by linarith [overhead_pos]) le_rfl le_rfl

/-- **Bob's mask.** -/
theorem hidesTurn {β : Bounds} (hides : P.Hides O T β) (s s') :
    P.schedule.HidesTurn r O (T - 5 * overhead - overhead) (2 * (β.bob r).1) (2 * (β.bob r).2) (reflections s) (reflections s') := by
  refine hidesTurn_of_hull valid lt fun φ ρ bias range => ?_
  have steps := valid.2.2 r lt
  have card : Fintype.card (P.schedule.Wide r) = P.schedule.length r + P.schedule.added r := by
    rw [Fintype.card_congr steps.order]; simp [Schedule.length, add_comm]
  have short : Fintype.card (P.schedule.Wide r) ≤ 2 ^ 14 := by have := (valid.2.1 r lt.le).2.2; have := steps.2.2.2; omega
  let place : Fin 4 × Bool ↪ P.schedule.Wide r := ⟨fun k => .inr (.inr (.inl (inPair k))), fun _ _ h => by simpa using h⟩
  let A : Finset (P.schedule.Wide r) := univ.disjSum (univ.disjSum (disjSum ∅ (P.schedule.joining r)))
  have joining : #(P.schedule.joining r) = P.schedule.joined r := Fin.card_filter_val_lt.trans (min_eq_right (Nat.sub_le ..))
  have others : #A = P.schedule.added r + P.schedule.setAside r := by have := steps.2.1; simp [A, joining]; omega
  have placed (k) : place k = .inr (.inr (.inl (inPair k))) := rfl
  clear_value place
  have value : univ.map place = disjSum ∅ (disjSum ∅ (univ.disjSum ∅)) := by
    ext (_ | _ | i | _) <;> simp [-Prod.exists, placed]
    exact inPair.surjective i
  have all : P.schedule.wideMarked r = univ.map place ∪ A := by rw [value]; ext (_ | _ | _ | _) <;> simp [A, wideMarked]
  have signs (s) (Y : Code 53 _) : Run.flip (widened P r (turning s)).2 Y = negateOn (pairsOf place fun k => s (inPair (k, false))) Y := by
    rw [negateOn_eq]
    refine congrArg (Run.flip · Y) (funext ?_)
    rintro (_ | _ | i | _)
    case inr.inr.inl =>
      obtain ⟨k, rfl⟩ := inPair.surjective i
      conv_rhs => rw [← placed]
      simp [place_mem_pairsOf, widened, after, signsAfter, turning]
    all_goals simp [widened, after, signsAfter, pairsOf, placed]
  have fix (g) : ∀ i ∈ A, (widened P r g).1 i = i := by
    rintro (_ | _ | _ | _) mem
    exacts [rfl, rfl, by simp [A] at mem, rfl]
  have test : Masks.PairTest O (T - 5 * overhead + overhead) ρ (P.schedule.addedPair r)
      fun U V : Code 53 _ => φ (keptBy (P.schedule.addedPair r) U, keptBy (P.schedule.addedPair r) V) :=
    ⟨Masks.bias_after bias (Masks.cheap_keeping short _), fun _ _ _ _ => range _ _, fun _ _ _ _ left right => by rw [left, right]⟩
  have := turns_alike (A := A) (h := P.schedule.hullDim r + P.schedule.added r) place short test (fun k => by simp [A, addedPair])
    (by rw [value, disjoint_left]; rintro (_ | _ | _ | _) <;> simp [A]) (τ := fun i => (β.mark r i).1) (ε := fun i => (β.mark r i).2)
    (by rw [card, others, show T - 5 * overhead + overhead + overhead + overhead + overhead + overhead = T by ring]; exact hides.mark r lt)
    (fun k => s (inPair (k, false))) (fun k => s' (inPair (k, false))) (fix (turning s)) (fix (turning s'))
  simp only [signedPair, all, signs, Law.ex_bind, Law.ex_map, Law.ex_comm (randomCode ..) (shuffle _), Bounds.bob, Prod.fst_add,
    Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact this

end EkexMemory

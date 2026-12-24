import MaxCutOneWay.Definitions.Function
import MerklePuzzles.Cost.Sums

/-!
# The pairs of parts

The number `k` of parts grows with the instance, so an algorithm has to compute which pair of parts an array belongs to.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Finset

section
variable {k : ℕ}

theorem strictMono_nthPair : StrictMono fun t : Fin (k.choose 2) => toLex (nthPair t) := fun _ _ lt => by
  simpa only [nthPair, toLex_ofLex, OrderEmbedding.lt_iff_lt] using lt

theorem exists_nthPair {p : Fin k × Fin k} : (∃ t, nthPair t = p) ↔ p.1 < p.2 := by
  simp only [← toLex_inj (b := p), nthPair, toLex_ofLex, ← Set.mem_range, range_orderEmbOfFin]
  simp

theorem nthPair_lt (t : Fin (k.choose 2)) : (nthPair t).1 < (nthPair t).2 := exists_nthPair.1 ⟨t, rfl⟩

/-- Every pair `p < p'` has exactly one number. -/
theorem sum_nthPair {V : Type} [AddCommMonoid V] (g : Fin k × Fin k → V) :
    ∑ t, g (nthPair t) = ∑ p : Fin k × Fin k, if p.1 < p.2 then g p else 0 :=
  Fintype.sum_of_injective nthPair (.of_comp (f := toLex) strictMono_nthPair.injective) _ _
    (fun _ other => ite_eq_right (mt exists_nthPair.2 other)) fun t => (ite_eq_left (nthPair_lt t)).symm

/-- The pair with the number `t` is the one that has `t` pairs before it. -/
theorem eq_nthPair_iff (t : Fin (k.choose 2)) (p : Fin k × Fin k) :
    p = nthPair t ↔ p.1 < p.2 ∧ #{p' : Fin k × Fin k | p'.1 < p'.2 ∧ toLex p' < toLex p} = t := by
  have before (t : Fin (k.choose 2)) : #{p' : Fin k × Fin k | p'.1 < p'.2 ∧ toLex p' < toLex (nthPair t)} = t := by
    simp only [card_filter, ite_and, ← sum_nthPair, strictMono_nthPair.lt_iff_lt]
    rw [← card_filter, filter_gt_eq_Iio, Fin.card_Iio]
  refine ⟨by rintro rfl; exact ⟨nthPair_lt t, before t⟩, fun ⟨lt, number⟩ => ?_⟩
  obtain ⟨t', rfl⟩ := exists_nthPair.2 lt
  rw [Fin.ext ((before t').symm.trans number)]

instance [two : Fact (2 ≤ k)] : NeZero (k.choose 2) := ⟨(Nat.choose_pos two.out).ne'⟩

end

variable [Scale] {k : ℕ → ℕ}

instance [Small k] : Small fun N => (k N).choose 2 := .of_le (fun N => k N ^ 2) fun _ => Nat.choose_le_pow ..

variable [Model] [Param k] {X : ℕ → Type} [∀ N, Stored (X N)]

instance : Param fun N => (k N).choose 2 :=
  .of_eq (fun N => k N * (k N - 1) / 2) fun _ => (Nat.choose_two_right _).symm

/-- There are few pairs, so we can try them all. -/
@[locality] theorem local_nthPair [Small k] {t : ∀ N, X N → Fin ((k N).choose 2)} (h : Local t) :
    Local fun N x => nthPair (t N x) := by
  have pick (g : ∀ N, Fin (k N) × Fin (k N) → ℕ) (hg : Local g) : Local fun N x => g N (nthPair (t N x)) :=
    .formula (fun N x => ∑ p, if p = nthPair (t N x) then g N p else 0) (by simp)
      (by simp only [eq_nthPair_iff, Prod.Lex.toLex_lt_toLex]; locality)
  exact ((pick (fun _ p => p.1.val) (by locality)).pair (pick (fun _ p => p.2.val) (by locality))).recode fun _ _ => rfl

end MaxCutOneWay

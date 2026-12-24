import ThreeXors.Pads.FewerFactors.ExpansionOverMovedPoints
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps

/-! # A product as a polynomial in translates

Lemma 18.22. Disjoint windows are arranged in rounds, and the factor `l` of a product is translated in a pattern `R l`
of windows that identifies it. Each round halves the number of factors that are not yet such translates. In the end the
product is a polynomial of bounded degree in translates, plus a short sum of cylinder intersections
(`exists_prodSum_add_mem_vals_pow`). -/

open scoped Classical

noncomputable section
namespace Pke.Halving.Bx
open Finset Pke.Keys Pke.BiasedNoise.Node

variable {X A L : Type} {r : ℕ}

/-- `d` is a translation vector of the round `q` with the pattern `S` (Section 18.5). It is supported in `G` and
vanishes on the windows of earlier rounds. In the round `q` it is nonzero on exactly the windows in `S`. -/
structure MoveIn (G : Finset X) (H : Fin r × A → Finset X) (S : Finset A) (q : Fin r) (d : X → F2) : Prop where
  support : ∀ c, d c ≠ 0 → c ∈ G
  below : ∀ q' < q, ∀ a, ∀ c ∈ H (q', a), d c = 0
  round : ∀ a, a ∈ S ↔ ∃ c ∈ H (q, a), d c ≠ 0

/-- The paper's 𝓜_n. It is spanned by 1 and by the translates of each factor `h l` by the vectors with the pattern `R l`
in a round before `n`. -/
def vals (G : Finset X) (H : Fin r × A → Finset X) (R : L → Finset A) (h : L → Table X) (n : ℕ) : Keys.Sub X :=
  Submodule.span F2 (insert 1 {T | ∃ l d, ∃ q : Fin r, q < n ∧ MoveIn G H (R l) q d ∧ T = fun x => h l (x + d)})

section
variable {G : Finset X} {H : Fin r × A → Finset X} {R : L → Finset A} {h : L → Table X}

/-- Adding a vector of a later round changes neither the round nor the pattern. -/
theorem MoveIn.add {S S' : Finset A} {q q' : Fin r} {d d' : X → F2} (hd : MoveIn G H S q d)
    (hd' : MoveIn G H S' q' d') (lt : q < q') : MoveIn G H S q (d' + d) where
  support c hc := by
    by_cases e : d c = 0
    · exact hd'.support c (by simpa [e] using hc)
    · exact hd.support c e
  below p hp a c hc := by rw [Pi.add_apply, hd.below p hp a c hc, hd'.below p (hp.trans lt) a c hc, add_zero]
  round a := (hd.round a).trans (exists_congr fun c => and_congr_right fun hc => by
    rw [Pi.add_apply, hd'.below q lt a c hc, zero_add])

theorem one_le_vals {n : ℕ} : 1 ≤ vals G H R h n :=
  Submodule.one_le.2 (Submodule.subset_span (Set.mem_insert ..))

theorem vals_mono {n n' : ℕ} (hn : n ≤ n') : vals G H R h n ≤ vals G H R h n' :=
  Submodule.span_mono (Set.insert_subset_insert fun _ ⟨l, d, q, lt, hd⟩ => ⟨l, d, q, lt.trans_le hn, hd⟩)

theorem vals_pow_mono {n n' e e' : ℕ} (hn : n ≤ n') (he : e ≤ e') : vals G H R h n ^ e ≤ vals G H R h n' ^ e' :=
  (pow_le_pow_left' (vals_mono hn) e).trans (pow_le_pow_right' one_le_vals he)

/-- The powers of `vals` are graded, so they can hold the coefficients in the halving argument. -/
theorem graded (n : ℕ) : Graded fun e (σ : Table X) => σ ∈ vals G H R h n ^ e where
  const e a := by
    rcases F2.eq_zero_or_one a with rfl | rfl
    · exact zero_mem _
    · exact Submodule.one_le.1 (one_le_pow_of_one_le' one_le_vals e)
  add a b := add_mem a b
  mul a b := by rw [pow_add]; exact Submodule.mul_mem_mul a b
  mono a le := vals_pow_mono le_rfl le a

/-- Translation of tables by `d`, as a homomorphism of algebras. -/
def translateTable (d : X → F2) : Table X →ₐ[F2] Table X := AlgHom.pi fun x => Pi.evalAlgHom F2 (fun _ => F2) (x + d)

/-- A translation of the round `q` preserves the span of the translates from earlier rounds. -/
theorem map_translateTable_vals_le {S : Finset A} {q : Fin r} {d : X → F2} (hd : MoveIn G H S q d) :
    (vals G H R h q).map (translateTable d).toLinearMap ≤ vals G H R h q := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ (rfl | ⟨l, d', q', lt, hd', rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert ..)
  · exact Submodule.subset_span (.inr ⟨l, d + d', q', lt, hd'.add hd lt, funext fun x => congrArg _ (add_assoc ..)⟩)

variable [Fintype X] [DecidableEq X]

/-- The paper's Δ: the sum of the translates of `T` by all exact translation vectors of the round `q` with the pattern
`S`. -/
def away (H : Fin r × A → Finset X) (q : Fin r) (S : Finset A) (T : Table X) : Table X :=
  ∑ d ∈ moves H ({q} ×ˢ S), translateTable d T

variable (hG : ∀ j, H j ⊆ G) (hH : ∀ j j', j ≠ j' → Disjoint (H j) (H j'))
include hH

/-- Lemma 18.21: a table differs from the sum of its translates by at most one cylinder intersection for each window of
the round. -/
theorem prodSum_away_add [Fintype A] (q : Fin r) (S : Finset A) (T : Table X) :
    ProdSum H (Fintype.card A) (away H q S T + T) := by
  obtain ⟨U, free, e⟩ := exists_eq_sum_moves hH ({q} ×ˢ S) T
  have sum : away H q S T + T = ∑ j ∈ {q} ×ˢ S, U j := by
    funext x
    have sign (y : F2) : (-1 : ℤ) ^ #(({q} : Finset (Fin r)) ×ˢ S) • y = y := by
      rcases neg_one_pow_eq_or ℤ #(({q} : Finset (Fin r)) ×ˢ S) with s | s <;>
        simp only [s, one_smul, neg_smul, CharTwo.neg_eq]
    rw [Pi.add_apply, e x, sign, away, Finset.sum_apply, Finset.sum_apply]
    exact (add_comm ..).trans (add_add_cancel_right _ _)
  exact sum ▸ (ProdSum.sum _ fun j _ => .of_mem_Bl (free_const.1 (free j))).mono (by simpa using card_le_univ S)

include hG

/-- An exact translation vector is a translation vector. -/
theorem moveIn_of_mem_moves {q : Fin r} {S : Finset A} {d : X → F2} (hd : d ∈ moves H ({q} ×ˢ S)) :
    MoveIn G H S q d := by
  obtain ⟨supp, touch⟩ := mem_moves.1 hd
  have mem {c j} (hc : c ∈ H j) (ne : d c ≠ 0) : j.1 = q ∧ j.2 ∈ S := by
    obtain ⟨j', hj', hc'⟩ := supp c ne
    obtain rfl : j = j' := by_contra fun ne => disjoint_left.1 (hH _ _ ne) hc hc'
    simpa only [mem_product, mem_singleton] using hj'
  refine ⟨fun c hc => ?_, fun q' lt a c hc => by_contra fun ne => lt.ne (mem hc ne).1, fun a =>
    ⟨fun ha => touch (q, a) (by simpa using ha), fun ⟨c, hc, ne⟩ => (mem hc ne).2⟩⟩
  obtain ⟨j, -, hj⟩ := supp c hc
  exact hG j hj

/-- Equation (18.3): translating in a new round turns one more factor into translates, and raises the degree by one. -/
theorem away_mul_mem {q : Fin r} {e : ℕ} {σ w : Table X} (hσ : σ ∈ vals G H R h q ^ e)
    (hw : w ∈ vals G H R h q) (l : L) :
    away H q (R l) (σ * (w + h l)) ∈ vals G H R h (q + 1) ^ (e + 1) := by
  refine sum_mem fun d hd => ?_
  have hd := moveIn_of_mem_moves hG hH hd
  rw [map_mul, map_add, pow_succ]
  refine Submodule.mul_mem_mul (vals_pow_mono (Nat.le_succ _) le_rfl ?_)
    (add_mem (vals_mono (Nat.le_succ _) (map_translateTable_vals_le hd ⟨w, hw, rfl⟩))
      (Submodule.subset_span (.inr ⟨l, d, q, Nat.lt_succ_self _, hd, rfl⟩)))
  exact pow_le_pow_left' (map_translateTable_vals_le hd) e (Submodule.map_pow _ (translateTable d) e ▸ ⟨σ, hσ, rfl⟩)

end

/-- The paper's e_q: the degree of the coefficients after `q` rounds of halving, for a product of `k` factors. -/
def deg (k : ℕ) : ℕ → ℕ
  | 0 => k
  | q + 1 => deg k q + k * (deg k q + 1)

theorem deg_add_one_eq_pow (k : ℕ) : ∀ q, deg k q + 1 = (k + 1) ^ (q + 1)
  | 0 => by rw [deg, zero_add, pow_one]
  | q + 1 => by rw [deg, pow_succ, ← deg_add_one_eq_pow k q]; ring

/-- A form of Lemma 18.22. A product of fewer than `2 ^ Q` tables is a polynomial in their translates plus a bounded
number of cylinder intersections. The round 0 writes each factor as translates plus a blind sum, and each of the other
`Q` rounds halves the degree in the blind sums. -/
theorem exists_prodSum_add_mem_vals_pow (S0 : ExpansionBeforeHalving) (Ha : OneHalving) (Ro : RepeatedHalving)
    [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A] [Fintype L] {Q : ℕ} (hQ : Fintype.card L < 2 ^ Q)
    {G : Finset X} {H : Fin (Q + 1) × A → Finset X} (hG : ∀ j, H j ⊆ G) (hH : ∀ j j', j ≠ j' → Disjoint (H j) (H j'))
    (R : L → Finset A) (h : L → Table X) :
    ∃ B, ProdSum H (Q * (2 ^ Fintype.card L * (4 * Fintype.card A) ^ Fintype.card L)) B ∧
      ∏ l, h l + B ∈ vals G H R h (Q + 1) ^ deg (Fintype.card L) Q := by
  -- The round 0: the factor h l is its sum of translates v l plus the blind sum v l + h l.
  let o : Fin (Q + 1) := ⟨0, Q.succ_pos⟩
  let v (l : L) : Table X := away H o (R l) (h l)
  have hv (l : L) : v l ∈ vals G H R h 1 ^ 1 := by
    have := away_mul_mem hG hH (R := R) (q := o) (e := 0) (σ := 1) (h := h) (Submodule.one_le.1 le_rfl) (zero_mem _) l
    rwa [one_mul, zero_add (h l)] at this
  have hv' (l : L) : v l ∈ vals G H R h 1 := by have := hv l; rwa [pow_one] at this
  -- So the product is a polynomial in the blind sums.
  have start := S0 X _ L H (fun l => v l + h l) v _ (graded (G := G) (H := H) (R := R) (h := h) 1) hv fun y => ∏ l, y l
  have e : (fun x => ∏ l, (v l x + (v l + h l) x)) = ∏ l, h l := funext fun x => by
    rw [Finset.prod_apply]
    exact prod_congr rfl fun l _ => add_add_cancel_left _ _
  rw [← e]
  -- In each further round, the tables z for halving are the sums of the translates of σ (v l + h l).
  exact Ro X _ L H (fun l => v l + h l) (fun q σ => σ ∈ vals G H R h (q + 1) ^ deg (Fintype.card L) q) Q _
    (fun _ => zero_mem _) (fun _ _ _ => add_mem) (fun q lt σ hσ d M hM =>
      Ha X _ L H (fun l => v l + h l) (fun l => away H ⟨q + 1, Nat.succ_lt_succ lt⟩ (R l) (σ * (v l + h l))) _
        (graded (G := G) (H := H) (R := R) (h := h) (q + 1 + 1)) σ (deg (Fintype.card L) q) (deg (Fintype.card L) q + 1)
        (Fintype.card A) d M (vals_pow_mono (Nat.le_succ _) le_rfl hσ)
        (fun l => away_mul_mem hG hH (q := ⟨q + 1, Nat.succ_lt_succ lt⟩) hσ (vals_mono (Nat.le_add_left 1 q) (hv' l)) l)
        Fintype.card_pos (fun l => prodSum_away_add hH o (R l) (h l)) (fun l => prodSum_away_add hH _ (R l) _) hM)
    hQ _ start

end Pke.Halving.Bx

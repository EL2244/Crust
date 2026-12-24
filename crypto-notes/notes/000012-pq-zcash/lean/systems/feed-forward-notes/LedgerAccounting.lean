import FeedForward
open Finset QueryDatabase
namespace FeedForward
/-- Pure accounting. Inputs of transactions at index ≥ t are the potential claims at time t. -/
theorem ledger {I O : Type*} [Fintype I] [Fintype O] (ti : I → ℕ) (tO : O → ℕ) (vi : I → ℕ) (vo : O → ℕ)
    (iss ex : ℕ → ℕ) (row : I → O) (t : ℕ) (hinj : row.Injective) (hv : ∀ i, vi i = vo (row i))
    (hlt : ∀ i, tO (row i) < t)
    (bal : ∀ k < t, ∑ o with tO o = k, vo o + ex k = ∑ i with ti i = k, vi i + iss k) :
    ∑ i with t ≤ ti i, vi i + ∑ k ∈ range t, ex k ≤ ∑ k ∈ range t, iss k := by
  classical
  have h1 := sum_congr rfl fun k (hk : k ∈ range t) => bal k (mem_range.mp hk)
  rw [sum_add_distrib, sum_add_distrib, sum_fiberwise_eq_sum_filter, sum_fiberwise_eq_sum_filter] at h1
  have h2 : ∑ i, vi i ≤ ∑ o with tO o ∈ range t, vo o := by
    simp only [hv]
    rw [← sum_image (f := vo) (hinj.injOn)]
    apply sum_le_sum_of_subset
    intro o ho
    obtain ⟨i, -, rfl⟩ := mem_image.mp ho
    simp [hlt]
  rw [← sum_filter_add_sum_filter_not univ (fun i => ti i ∈ range t)] at h2
  have h3 : ∑ i with t ≤ ti i, vi i = ∑ i with ¬ ti i ∈ range t, vi i := by simp
  omega

variable {Y X : Type*} [DecidableEq Y] [Fintype X] {H Dg F U : Type*} [AddCommGroup F]
/-- An extracted ledger at time t, relative to the trace l. Row o was made at time tO o, with the challenge z o at
the input dg o, the creation line b o and the public data (z, Z, c). Input i has time ti i, nullifier nf i, pair
a i, and a real row or the zero row. The inputs with t ≤ ti i are the claims. -/
structure Extracted (s : Setting Y X H Dg F U) {Cc : Type*} (val : Cc → U → ℕ)
    (l : List (Y × X)) (nI nO t : ℕ) where
  (ti : Fin nI → ℕ) (tO : Fin nO → ℕ) (iss ex : ℕ → ℕ)
  (dg : Fin nO → Dg) (z : Fin nO → X) (b : Fin nO → F × U) (Z : Fin nO → F) (c : Fin nO → Cc)
  (out_cand : ∀ o, Rec s.q1 s.C' l (dg o) (z o) (b o))
  (out_eq : ∀ o, Z o = (b o).1 + s.φ (b o).2 (z o))
  (nf : Fin nI → H) (x : Fin nI → X) (a : Fin nI → F × U) (vi : Fin nI → ℕ) (row : Fin nI → Option (Fin nO))
  (in_cand : ∀ i, Rec s.qX s.C l (nf i) (x i) (a i))
  (in_pad : ∀ i, row i = none → (a i).1 + s.xF (x i) = 0)
  (in_row : ∀ i o, row i = some o → tO o < t ∧ Z o = (a i).1 + s.xF (x i) + s.φ (a i).2 (z o) ∧
    vi i = val (c o) (a i).2)
  (nf_inj : nf.Injective)
  (bal : ∀ k < t, ∑ o with tO o = k, val (c o) (b o).2 + ex k = ∑ i with ti i = k, vi i + iss k)

variable {s : Setting Y X H Dg F U} {Cc : Type*} {val : Cc → U → ℕ}
/-- Every input and claim has a real row and that row's creation line, no row is used twice, and the claims and
exits sum to at most the issuance. -/
def Extracted.Good {l nI nO t} (E : Extracted s val l nI nO t) : Prop :=
  (∀ i, ∃ o, E.row i = some o ∧ ((E.a i).1 + s.xF (E.x i), (E.a i).2) = E.b o) ∧ E.row.Injective ∧
  ∑ i with t ≤ E.ti i, E.vi i + ∑ k ∈ range t, E.ex k ≤ ∑ k ∈ range t, E.iss k

/-- Lemma 3. -/
theorem accounting {l nI nO t} (E : Extracted s val l nI nO t) (h : ¬ s.Coincidence l) : E.Good := by
  obtain ⟨h1, h2, h3⟩ : ¬ s.Pad l ∧ ¬ s.Share l ∧ ¬ s.Meet l := by simpa [Setting.Coincidence, not_or] using h
  have A : ∀ i, ∃ o, E.row i = some o ∧ ((E.a i).1 + s.xF (E.x i), (E.a i).2) = E.b o := by
    intro i
    cases h : E.row i with
    | none => exact absurd ⟨_, _, _, E.in_cand i, E.in_pad i h⟩ h1
    | some o =>
      refine ⟨o, rfl, by_contra fun n => h3 ⟨_, _, _, _, _, _, E.in_cand i, E.out_cand o, n, ?_⟩⟩
      rw [← (E.in_row i o h).2.1, E.out_eq]
  choose r hr hb using id A
  have B : r.Injective := by
    intro i j e
    refine E.nf_inj (by_contra fun n => h2 ⟨_, _, _, _, _, _, n, E.in_cand i, E.in_cand j, ?_⟩)
    exact congrArg Prod.fst ((hb i).trans (e ▸ (hb j).symm))
  refine ⟨A, fun i j e => B (by rwa [hr, hr, Option.some_inj] at e), ?_⟩
  refine ledger E.ti E.tO E.vi (fun o => val (E.c o) (E.b o).2) E.iss E.ex r t B (fun i => ?_)
    (fun i => (E.in_row i _ (hr i)).1) E.bal
  rw [(E.in_row i _ (hr i)).2.2, ← hb i]

/-- Theorem 1. Fail is the event that the output is not extracted, and a winner's extracted ledger has claims
above the pool. -/
theorem supply [Fintype Y] (Q : ℕ) (T : DT Y X) (hQ : T.depthLE Q) (ep : ℝ) (Win Fail : List (Y × X) → Prop)
    (hF : PrLe T Fail ep)
    (hW : ∀ l, Win l → ¬ Fail l → ∃ nI nO t, ∃ E : Extracted s val l nI nO t,
      ∑ k ∈ range t, E.iss k < ∑ i with t ≤ E.ti i, E.vi i + ∑ k ∈ range t, E.ex k) :
    PrLe T Win (ep + s.γ * Q * (Q + 1) / 2 * s.e) := by
  have a := s.coincidence_bound Q T hQ
  rw [prLe_iff] at *
  refine (hF.or a).mono (fun G h => (em _).imp id fun n => by_contra fun c => ?_) le_rfl
  obtain ⟨_, _, _, E, hE⟩ := hW _ h n
  exact absurd (accounting E c).2.2 (not_le.mpr hE)
end FeedForward
#print axioms FeedForward.accounting
#print axioms FeedForward.supply

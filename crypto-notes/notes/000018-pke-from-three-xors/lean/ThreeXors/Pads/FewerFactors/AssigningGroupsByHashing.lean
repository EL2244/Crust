import ThreeXors.Pads.FewerFactors.ValuesAtMovedPoints
import ThreeXors.ThinTables.Tables.CriterionForBlindness

/-! # Probes

The random choice in the proof of Lemma 18.23, with hash values of 16 symbols where the paper has bits. A column carries
a probe (`Tags`), which has a hash function and an expected value for each window. The windows at which these disagree
show how the point has been translated, and so to which factor the column should go (`Given`). A random probe gets this
right for several translations at once, with a probability that does not depend on the sizes of the windows
(`le_pr_given`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Node

open Finset Pke.Keys

/-- The values of a uniform function at two distinct places coincide with probability one over the number
of values. -/
theorem _root_.Pke.pr_apply_eq_apply {α β : Type} [Finite α] [Fintype β] [AddCommGroup β] {a a' : α} (h : a ≠ a') :
    ((unif (α → β)).pr fun s => s a = s a') = 1 / Fintype.card β := by
  classical
  have uniform := law_of_surjective (Pi.evalAddMonoidHom (fun _ : α => β) a - Pi.evalAddMonoidHom (fun _ => β) a')
    fun b => ⟨Pi.single a b, by simp [h.symm]⟩
  simpa [sub_eq_zero] using pr_eq_of_unif uniform 0

end Pke.BiasedNoise.Node
end

noncomputable section
namespace Pke.Halving.Bx
open Finset Pke.Keys Pke.BiasedNoise Pke.BiasedNoise.Node

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] {r : ℕ} {G : Finset X}
  {H : Fin r × A → Finset X} {R R' : Finset A} {u : ℕ} {x x' d : X → F2}

/-- A probe: a hash function and an expected value for each window, where the windows come in `r` rounds and are indexed
by `A` within a round. -/
abbrev Tags (r : ℕ) (X A : Type) : Type := (Fin r × A → (X → F2) → Fin 16) × (Fin r × A → Fin 16)

/-- The hash of the coordinates of `x` in the window `j`. -/
def tagOf (H : Fin r × A → Finset X) (s : Fin r × A → (X → F2) → Fin 16) (x : X → F2) (j : Fin r × A) : Fin 16 :=
  s j (zeroOn (H j)ᶜ x)

/-- The mismatch set of a probe in the round `q`: the windows on which the hash of `x` is not the expected value. -/
def differ (H : Fin r × A → Finset X) (σ : Tags r X A) (x : X → F2) (q : Fin r) : Finset A :=
  {a | tagOf H σ.1 x (q, a) ≠ σ.2 (q, a)}

/-- At `x` the probe points to the factor with the pattern `R`: its first nonempty mismatch set lies in `R` and has at
least `u` elements. -/
def Given (H : Fin r × A → Finset X) (R : Finset A) (u : ℕ) (σ : Tags r X A) (x : X → F2) : Prop :=
  ∃ q, (∀ q' < q, differ H σ x q' = ∅) ∧ differ H σ x q ⊆ R ∧ u ≤ #(differ H σ x q)

omit [Fintype A] [DecidableEq A] in
/-- A hash reads only its own window. -/
theorem tagOf_congr {j : Fin r × A} (e : ∀ c ∈ H j, x c = x' c) (s) : tagOf H s x j = tagOf H s x' j :=
  congrArg (s j) <| funext fun c => by
    by_cases hc : c ∈ H j <;> simp [zeroOn, hc, e]

omit [DecidableEq A] in
/-- Where a probe points depends only on the coordinates in `G`. -/
theorem given_congr (hG : ∀ j, H j ⊆ G) (e : ∀ c ∈ G, x c = x' c) {σ : Tags r X A} :
    Given H R u σ x ↔ Given H R u σ x' := by
  simp only [Given, differ, fun j => tagOf_congr (H := H) (j := j) fun c hc => e c (hG j hc)]

/-- A probe can point to two patterns only if they share `u` windows. This makes the sets of the rule disjoint. -/
theorem Given.le_card_inter (hu : 0 < u) {σ : Tags r X A} (h : Given H R u σ x) (h' : Given H R' u σ x) :
    u ≤ #(R ∩ R') := by
  obtain ⟨q, low, sub, big⟩ := h
  obtain ⟨q', low', sub', big'⟩ := h'
  obtain lt | rfl | lt := lt_trichotomy q q'
  · simp [low' q lt, hu.ne'] at big
  · exact big.trans (card_le_card (subset_inter sub sub'))
  · simp [low q' lt, hu.ne'] at big'

/-- Let a random probe expect the hashes of `x`. After a translation with the pattern `R` it points to `R`, except with
probability `4 ^ (-u)`. -/
theorem rare_not_given (hd : ∃ q, MoveIn G H R q d) (hR : #R = 2 * u) (x : X → F2) :
    Rare (2 * u) fun s => ¬Given H R u (s, tagOf H s x) (x + d) := by
  obtain ⟨q, -, low, round⟩ := hd
  let ι : A ↪ Fin r × A := .sectR q A
  -- On each window of R the two hashes agree with probability 1/16, so they rarely agree on half of them.
  have few := pr_le_card_filter_le (s := R.map ι) ((card_map ι).trans hR).le
    (E := fun j (s : (X → F2) → Fin 16) => s (zeroOn (H j)ᶜ (x + d)) = s (zeroOn (H j)ᶜ x)) fun j hj => by
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hj
      obtain ⟨c, hc, ne⟩ := (round a).1 ha
      refine (pr_apply_eq_apply fun e => ne ?_).trans_le (by norm_num)
      have hc' : c ∈ H (q, a) := hc
      have e' := congrFun e c
      simp only [zeroOn, ι, Function.Embedding.coeFn_mk] at e'
      rw [piecewise_eq_of_notMem _ _ _ (by simpa using hc'), piecewise_eq_of_notMem _ _ _ (by simpa using hc')] at e'
      simpa using e'
  -- But the mismatches in this round all lie in R, and there are none earlier. So the probe fails only if there are too
  -- few.
  refine (Law.pr_mono _ fun s hs => ?_).trans (few.trans_eq (by norm_num [pow_mul]))
  have same {j} (h : ∀ c ∈ H j, d c = 0) : tagOf H s (x + d) j = tagOf H s x j :=
    tagOf_congr (fun c hc => by simp [h c hc]) s
  have sub : differ H (s, tagOf H s x) (x + d) q ⊆ R := fun a ha =>
    (round a).2 (by_contra fun h => (mem_filter.1 ha).2 (same (by simpa using h)))
  have small : #(differ H (s, tagOf H s x) (x + d) q) < u := not_le.1 fun big =>
    hs ⟨q, fun q' lt => filter_eq_empty_iff.2 fun a _ h => h (same (low q' lt a)), sub, big⟩
  rw [filter_map, card_map]
  have rest : R \ differ H (s, tagOf H s x) (x + d) q ⊆
      {a ∈ R | s (q, a) (zeroOn (H (q, a))ᶜ (x + d)) = s (q, a) (zeroOn (H (q, a))ᶜ x)} := fun a ha =>
    mem_filter.2 ⟨(mem_sdiff.1 ha).1, by_contra fun ne => (mem_sdiff.1 ha).2 (mem_filter.2 ⟨mem_univ a, ne⟩)⟩
  have := le_card_sdiff (differ H (s, tagOf H s x) (x + d) q) R
  exact le_trans (by omega) (card_le_card rest)

/-- A random probe satisfies a demand, which is a point `x` and a list `t` of at most `δ` translations, if it points to
the pattern of each of them at the translated point. This has at least half the probability that the probe expects the
hashes of `x`. -/
theorem le_pr_given {κ : Type} {R : κ → Finset A} (hR : ∀ p, #(R p) = 2 * u) (d : κ → X → F2) {δ : ℕ}
    (hδ : 2 * δ ≤ 4 ^ u) (hu : 0 < u) (x : X → F2) (t : Fin δ → Option κ) :
    1 / ((2 ^ (4 * (r * Fintype.card A) + 1) : ℕ) : ℝ) ≤ (unif (Tags r X A)).pr fun σ =>
      ∀ i, ∀ p ∈ t i, (∃ q, MoveIn G H (R p) q (d p)) → Given H (R p) u σ (x + d p) := by
  let good (σ : Tags r X A) := ∀ i, ∀ p ∈ t i, (∃ q, MoveIn G H (R p) q (d p)) → Given H (R p) u σ (x + d p)
  -- A union bound over the entries of the list, for a probe that expects the hashes of x.
  have bad : Rare 1 fun s => ¬good (s, tagOf H s x) := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hu.ne'
    have item (i) : Rare (1 + (2 * v + 1)) fun s =>
        ∃ p ∈ t i, (∃ q, MoveIn G H (R p) q (d p)) ∧ ¬Given H (R p) (v + 1) (s, tagOf H s x) (x + d p) := by
      obtain _ | p := t i
      · exact rare_of_forall_not _ (by simp)
      by_cases hp : ∃ q, MoveIn G H (R p) q (d p)
      · refine ((rare_not_given hp (hR _) x).of_le (by omega)).mono fun s hs => ?_
        obtain ⟨p', hp', -, no⟩ := hs
        obtain rfl : p = p' := Option.some.inj hp'
        exact no
      · refine rare_of_forall_not _ fun s hs => ?_
        obtain ⟨p', hp', mv, -⟩ := hs
        obtain rfl : p = p' := Option.some.inj hp'
        exact hp mv
    refine (Rare.exists_mem univ ?_ fun i _ => item i).mono fun s hs => ?_
    · rw [card_fin, pow_succ, pow_mul, show 2 ^ 2 = 4 from rfl]
      omega
    · exact by_contra fun no => hs fun i p hp mv => by_contra fun ng => no ⟨i, mem_univ i, p, hp, mv, ng⟩
  classical
  have half : 1 / 2 ≤ (unif _).pr fun s => good (s, tagOf H s x) := by
    rw [Rare, Law.pr_not] at bad
    linarith
  -- The expected values are uniform, and independent of the hash functions.
  have card : (Fintype.card (Fin r × A → Fin 16) : ℝ) = 2 ^ (4 * (r * Fintype.card A)) := by
    rw [pow_mul, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num
  calc 1 / ((2 ^ (4 * (r * Fintype.card A) + 1) : ℕ) : ℝ) = 1 / 2 ^ (4 * (r * Fintype.card A)) * (1 / 2) := by
        generalize 4 * (r * Fintype.card A) = y
        push_cast
        ring
    _ ≤ 1 / 2 ^ (4 * (r * Fintype.card A)) * (unif _).pr fun s => good (s, tagOf H s x) := by gcongr
    _ ≤ (unif (Tags r X A)).pr good := by
        rw [pr_unif_prod, Law.pr_eq, ← Law.ex_const_mul]
        refine Law.ex_mono _ fun s => ?_
        split_ifs with hs
        · rw [mul_one, ← card, ← pr_unif_eq (tagOf H s x)]
          exact Law.pr_mono _ fun μ e => e ▸ hs
        · exact (mul_zero _).trans_le (Law.pr_nonneg ..)

end Pke.Halving.Bx

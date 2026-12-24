import QuantumEntropy.Spares
import QuantumEntropy.Gluing
import QuantumEntropy.Systems.Entropy

/-!
# The construction (Section 6)

There are three steps. **Flatten** the state Ω on systems reserved for the purpose, which gives θ. Apply the **equality test** C,
which makes the reserved systems interchangeable with the originals. **Glue** Cθ to its mirror image along two spares of
each label in B, which gives ξ. The entropies of ξ then have the three properties of Section 3.3.

The paper glues θ first, which gives ζ, and then applies the test to both halves. We do that only for (Agreement). For the other
two properties we move the bounds from θ to Cθ and glue afterwards.

The paper carries the construction out twice, in Section 6 and with fewer systems in Section 7.2. Here it is done once,
for any `Layout`.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {V : Type} [Fintype V] [DecidableEq V] {s : V → ℕ} {B : Finset V} {𝓦 : Finset (Finset V)}

local notation "q" => (Fintype.card V : ℝ)

/-- The indices of the set A_s B_{s+2}, where A is the complement of `B`. -/
def wholeIndex (s : V → ℕ) (B : Finset V) (v : V) : ℕ := if v ∈ B then s v + 2 else s v

/-- A way to reserve systems J_W for each set `W` of labels in `𝓦`. They are among the tested systems and are not tied to
glued ones. Together with B_{s+2} and A_s B_{s+2}, any two of the sets J_W are nested or disjoint. -/
structure Layout (s : V → ℕ) (B : Finset V) (𝓦 : Finset (Finset V)) where
  slot : Finset V → V → ℕ
  tested : ∀ W ∈ 𝓦, ∀ v ∈ W, 1 ≤ slot W v ∧ slot W v ≤ s v ∧ (v ∈ B → slot W v < s v)
  laminar : Laminar (insert (names B (s · + 2)) (insert (names univ (wholeIndex s B)) (𝓦.image fun W => names W (slot W))))
  /-- Each label in `B` is imitated on its own, which (6.5) needs. -/
  singleton_mem : ∀ v ∈ B, {v} ∈ 𝓦

/-- The paper's Γ: the two spares of each label in `B` that are glued. -/
def Naming.glued (n : Naming α s) (B : Finset V) : Finset α := n.row B (s · + 1) ∪ n.row B (s · + 2)

theorem Naming.disjoint_tested_glued (n : Naming α s) (B : Finset V) : Disjoint (univ.biUnion n.tested) (n.glued B) := by
  unfold glued
  indices n

/-- The set `J` has the labels `W`, and consists of originals and of first spares of labels in `B`. -/
structure Naming.Shows (n : Naming α s) (B : Finset V) (J : Finset α) (W : Finset V) : Prop where
  only : ∀ x ∈ J, n.label x ∈ W ∧ (n.index x = 1 ∨ n.index x = 2 ∧ n.label x ∈ B)
  all : ∀ v ∈ W, n.sys v 1 ∈ J ∨ n.sys v 2 ∈ J

/-- **The three properties that make a second sample** (Section 3.3), of a table `S` of entropies of the doubled systems. The set
`sides (n.glued B) univ` is the paper's mirror half U′, together with the used-up systems. (Marginals) is claimed only
for the sets that are needed later. -/
structure ThreeProperties (n : Naming α s) (B : Finset V) (𝓦 : Finset (Finset V)) (S : Finset (α × Bool) → ℝ)
    (h : Finset V → ℝ) (err : ℝ) : Prop where
  marginals : ∀ W ∈ 𝓦, ∀ J, n.Shows B J W → |S (sides J ∅) - h W| ≤ err ∧ |S (sides ∅ J) - h W| ≤ err
  independence : S (sides (n.glued B) univ) ≤ h B + err ∧ h univ - err ≤ S (sides (n.row Bᶜ (fun _ => 1) ∪ n.glued B) univ)
  agreement : ∀ v ∈ B, S (sides {n.sys v 1} {n.sys v 1}) ≤ h {v} + err

namespace Setting
variable [Nonempty V] {n : Naming α s} (σ : Setting d n)

/-! ## Rounding up the losses -/

theorem card_mul_le (W : Finset V) : W.card * σ.η ≤ q * σ.η :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ W)) σ.η_nonneg

theorem η_le : σ.η ≤ q * σ.η := le_mul_of_one_le_left σ.η_nonneg (Nat.one_le_cast.2 Fintype.card_pos)

theorem row_bounds {W : Finset V} {ι : V → ℕ} (range : InRange s W ι) :
    σ.h W - 2 * q * σ.η ≤ σ.S (n.row W ι) - σ.δ ∧ σ.S (n.row W ι) + σ.δ ≤ σ.h W + 2 * q * σ.η := by
  have close := abs_le.1 (σ.abs_row_sub_le range)
  have few : W.card * σ.ε ≤ q * σ.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ W)) σ.ε_nonneg
  have some : σ.δ ≤ q * σ.δ := le_mul_of_one_le_left σ.δ_nonneg (Nat.one_le_cast.2 Fintype.card_pos)
  rw [σ.η_eq]
  constructor <;> linarith [σ.δ_nonneg, close.1, close.2]

/-! ## Flattening -/

/-- What is known about the paper's θ: it is flat on the reserved sets, it obeys (6.3), and gluing it gives Lemma 6.1(iii). -/
structure IsFlattened (L : Layout s B 𝓦) (θ : Ket (Config d)) : Prop where
  reserved : ∀ W ∈ 𝓦, Flat θ (n.row W (L.slot W)) (σ.h W) (2 * q * σ.η)
  glued : MinEntropyGE θ (n.glued B) (σ.h B - 3 * q * σ.η)
  whole : MinEntropyGE θ (n.row Bᶜ s ∪ n.glued B) (σ.h univ - 3 * q * σ.η)
  agree : ∀ v ∈ B,
    MaxEntropyLE (glue θ (n.glued B)) (sides {n.sys v (s v)} {n.sys v (s v)}) (σ.h {v} - σ.h B + 7 * q * σ.η)

/-- Flatten the sets J_W, B_{s+2} and A_s B_{s+2}. -/
theorem exists_flat (L : Layout s B 𝓦) : ∃ G, Gentle σ.Ω G ((𝓦.card + 2) * σ.e) ∧
    (∀ W ∈ 𝓦, Flat (G *ᵥ σ.Ω) (n.row W (L.slot W)) (σ.h W) (2 * q * σ.η)) ∧
    Flat (G *ᵥ σ.Ω) (n.row B (s · + 2)) (σ.h B) (2 * q * σ.η) ∧
    Flat (G *ᵥ σ.Ω) (n.row univ (wholeIndex s B)) (σ.h univ) (2 * q * σ.η) := by
  obtain ⟨G, gentle, flat⟩ := σ.typical.exists_flat (n.laminar_named L.laminar)
  simp only [forall_mem_image, forall_mem_insert] at flat
  have widen {W ι} (range : InRange s W ι) (flat : Flat (G *ᵥ σ.Ω) (n.row W ι) (σ.S (n.row W ι)) σ.δ) :
      Flat (G *ᵥ σ.Ω) (n.row W ι) (σ.h W) (2 * q * σ.η) :=
    ⟨flat.min.mono (σ.row_bounds range).1, flat.max.mono (σ.row_bounds range).2⟩
  refine ⟨G, gentle.mono (mul_le_mul_of_nonneg_right ?_ σ.e_nonneg),
    fun W hW => widen (n.inRange fun v hv _ => by have := L.tested W hW v hv; omega) (flat.2.2 hW), widen n.inRange flat.1,
    widen (n.inRange fun v _ _ => by unfold wholeIndex; split_ifs <;> omega) flat.2.1⟩
  exact_mod_cast card_image_le.trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))))

/-- Tie v_s to the glued system v_{s+1}, for each `v` in `B`. -/
theorem exists_ties (B : Finset V) :
    ∃ F, Ties σ.Ω B (fun v => n.sys v (s v + 1)) (fun v => n.sys v (s v)) F (fun v => σ.h {v}) σ.η σ.e := by
  choose F tie using fun v =>
    have := n.three_le v
    σ.exists_tie (v := v) (i := s v + 1) (j := s v) (by omega) (by omega) (by omega)
  exact ⟨F, fun v _ => tie v, fun v _ w _ => by clear tie; indices n⟩

/-- **The vector θ**, much as in (6.1): first the typical projectors of the layout, then the ties. -/
theorem exists_flattened (L : Layout s B 𝓦) :
    ∃ G, Gentle σ.Ω G ((𝓦.card + 2) * σ.e + q * (3 * σ.e)) ∧ σ.IsFlattened L (G *ᵥ σ.Ω) := by
  obtain ⟨G, gentle, reserved, far, whole⟩ := σ.exists_flat L
  obtain ⟨F, ties⟩ := σ.exists_ties B
  -- The glued ends of the ties can be joined to a flat set at little cost.
  have join {B' : Finset V} (sub : B' ⊆ B) {Z : Finset α} {k : ℝ} (flat : Flat (G *ᵥ σ.Ω) Z k (2 * q * σ.η))
      (outside : Disjoint (n.row B' (s · + 1) ∪ n.row B' s) Z) :
      MinEntropyGE (tensorOver B' F *ᵥ G *ᵥ σ.Ω) (n.row B' (s · + 1) ∪ Z) (k - 3 * q * σ.η) := by
    rw [n.row_eq_image (ι := s) n.inRange] at outside
    rw [n.row_eq_image (ι := (s · + 1)) n.inRange] at outside ⊢
    exact ((ties.subset sub).minEntropyGE_union outside flat.min).mono (by linarith [σ.card_mul_le B'])
  refine ⟨tensorOver B F * G, (ties.gentle.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ B))
    (mul_nonneg zero_le_three σ.e_nonneg))).mul gentle, ?_⟩
  rw [← mulVec_mulVec]
  refine ⟨fun W hW => ?_, join subset_rfl far (by indices n), ?_, fun v hv => ?_⟩
  · refine (reserved W hW).mulVec ties.actsOn ties.gentle.small (.inr ?_)
    have := L.tested W hW
    indices n
  · rw [show n.row Bᶜ s ∪ n.glued B = n.row B (s · + 1) ∪ n.row univ (wholeIndex s B) by
      unfold Naming.glued wholeIndex; indices n]
    exact join subset_rfl whole (by unfold wholeIndex; indices n)
  · have tie := (ties.tie v hv).symm
    have short := ((ties.subset (sdiff_subset (t := {v}))).gentle.mul gentle).norm_le_one σ.typical.unit
    have split : n.glued B = {n.sys v (s v + 1)} ∪ (n.row (B \ {v}) (s · + 1) ∪ n.row B (s · + 2)) := by
      rw [← n.row_singleton (ι := (s · + 1)) n.inRange, Naming.glued]
      indices n
    rw [← mulVec_mulVec] at short
    rw [ties.onDisjoint.split (singleton_subset_iff.2 hv), tensorOver_singleton, ← mulVec_mulVec, split]
    exact (maxEntropyLE_glue_tie (by indices n) (by indices n) tie.actsOn tie.allows_left tie.allows_both
      (join sdiff_subset far (by indices n)) short).mono (by linarith [σ.η_le])

/-! ## Testing and gluing -/

variable {σ} {C G : Op (Config d)} {k e₁ e₂ : ℝ}

/-- **Lemma 6.2.** The glued vector has squared length at least about 2^(−h(B)), as the test lets enough of the state through. -/
theorem le_norm_glue (test : IsEqualityTest σ.Ω univ n.tested C k e₁) (gentle : Gentle σ.Ω G e₂)
    (small : e₂ + σ.e + e₁ ≤ 1 / 2) (B : Finset V) :
    1 ≤ 2 ^ (σ.h B + 2 * k + 4 * q * σ.η) * ‖glue (C *ᵥ G *ᵥ σ.Ω) (n.glued B)‖₂ ^ 2 := by
  have entropy : σ.S (n.glued B) + σ.δ ≤ σ.h B + 3 * q * σ.η := by
    have added := σ.basic.union_le (X := n.row B (s · + 1)) (J := n.row B (s · + 2)) σ.ε_nonneg fun x hx _ =>
      ⟨n.sys (n.label x) (s (n.label x) + 2), by indices n,
        σ.copies _ _ (by indices n) (n.label_sys _ _).symm (by indices n) (by indices n)⟩
    have few : (n.row B (s · + 1)).card * σ.ε ≤ q * σ.η := mul_le_mul
      (Nat.cast_le.2 ((n.card_row_le n.inRange).trans (card_le_univ B))) (by linarith [σ.η_eq, σ.δ_nonneg]) σ.ε_nonneg
      (Nat.cast_nonneg _)
    unfold Naming.glued
    linarith [(σ.row_bounds (W := B) (ι := (s · + 2)) n.inRange).2]
  have apart : Disjoint (univ.biUnion n.tested) (n.glued B) := n.disjoint_tested_glued B
  obtain ⟨P, hP⟩ := σ.typical.typical (n.glued B)
  obtain ⟨R, _, norm, undo⟩ := test.letsThrough
  -- R P C θ is close to Ω.
  have half : 1 / 2 ≤ R.opNorm * ‖P *ᵥ C *ᵥ G *ᵥ σ.Ω‖₂ := by
    have near := (abs_le.1 ((abs_norm₂_sub_le _ _).trans (undo.mul (hP.gentle.mul gentle)).near)).1
    simp only [← mulVec_mulVec, test.actsOn.mulVec_comm hP.actsOn apart, σ.typical.unit.norm₂_eq] at near
    linarith [l2Norm_mulVec_le R (P *ᵥ C *ᵥ G *ᵥ σ.Ω)]
  have collision := ((hP.allows σ.typical.unit).mono entropy).le_norm_glue hP.actsOn hP.isProjection (C *ᵥ G *ᵥ σ.Ω)
  generalize ‖glue (C *ᵥ G *ᵥ σ.Ω) (n.glued B)‖₂ = length at collision ⊢
  have key : 2 ^ (-σ.η) ≤ (2 ^ k) ^ 2 * (2 ^ (σ.h B + 3 * q * σ.η) * length ^ 2) :=
    calc 2 ^ (-σ.η) ≤ σ.e ^ 4 := σ.large
      _ ≤ (R.opNorm * ‖P *ᵥ C *ᵥ G *ᵥ σ.Ω‖₂) ^ 4 :=
        pow_le_pow_left₀ σ.e_nonneg (by linarith [undo.nonneg, gentle.nonneg]) 4
      _ = (R.opNorm ^ 2) ^ 2 * (‖P *ᵥ C *ᵥ G *ᵥ σ.Ω‖₂ ^ 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) norm 2) collision (sq_nonneg _) (sq_nonneg _)
  replace key := mul_le_mul_of_nonneg_left key (two_rpow_pos σ.η).le
  simp only [sq ((2 : ℝ) ^ k), ← mul_assoc, two_rpow_mul, add_neg_cancel, Real.rpow_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (two_rpow_le (by linarith [σ.η_le])) (sq_nonneg _))

namespace IsFlattened
variable {L : Layout s B 𝓦} {θ : Ket (Config d)} (flat : σ.IsFlattened L θ) (test : IsEqualityTest σ.Ω univ n.tested C k e₁)
include flat test

private theorem glued_tested : MinEntropyGE (C *ᵥ θ) (n.glued B) (σ.h B - 3 * q * σ.η) :=
  flat.glued.mulVec test.actsOn test.small (.inr (n.disjoint_tested_glued B))

/-- **(Marginals).** The test moves the flatness from the reserved systems to `J`, and gluing preserves it. -/
theorem marginals {W : Finset V} (hW : W ∈ 𝓦) {J : Finset α} (shows : n.Shows B J W) :
    MinEntropyGE (glue (C *ᵥ θ) (n.glued B)) (sides J ∅) (σ.h W + σ.h B - 5 * q * σ.η) ∧
      MaxEntropyLE (glue (C *ᵥ θ) (n.glued B)) (sides J ∅) (σ.h W - σ.h B + 5 * q * σ.η) := by
  have only := shows.only
  have slots := L.tested W hW
  have swap (v : V) : Interchangeable (n.tested v) (n.row W (L.slot W)) J := by
    by_cases hv : v ∈ W
    · refine .inr ⟨⟨n.sys v (L.slot W v), by indices n⟩, ?_, ?_⟩
      · rcases shows.all v hv with mem | mem <;> exact ⟨_, by indices n, mem⟩
      · by_cases last : L.slot W v = s v
        exacts [⟨n.sys v 2, by indices n⟩, ⟨n.sys v (s v), by indices n⟩]
    · exact .inl (by indices n)
  have moved := test.schmidt_le (by indices n) (fun v _ => swap v) θ
  have apart : Disjoint J (n.glued B) := by unfold Naming.glued; indices n
  exact ⟨(((flat.reserved W hW).min.of_le moved.1).glue (glued_tested flat test) apart).mono (by linarith),
    (((flat.reserved W hW).max.of_le moved.2).glue (glued_tested flat test) apart).mono (by linarith)⟩

/-- **(Independence)**, the lower bound. The test moves A_s to A₁, and the mirror half inherits the min-entropy of Γ. -/
theorem independence : MinEntropyGE (glue (C *ᵥ θ) (n.glued B)) (sides (n.row Bᶜ (fun _ => 1) ∪ n.glued B) univ)
    (σ.h univ + σ.h B - 6 * q * σ.η) := by
  have swap (v : V) : Interchangeable (n.tested v) (n.row Bᶜ s ∪ n.glued B) (n.row Bᶜ (fun _ => 1) ∪ n.glued B) := by
    unfold Naming.glued
    by_cases hv : v ∈ B
    · exact .inl (by indices n)
    · exact .inr ⟨⟨n.sys v (s v), by indices n⟩, ⟨n.sys v 1, by indices n⟩, n.sys v 2, by indices n⟩
  have moved := flat.whole.of_le (test.schmidt_le (by indices n) (fun v _ => swap v) θ).1
  have glued := (moved.compl.glue (glued_tested flat test) (by sets)).compl
  rw [compl_sides, compl_compl, compl_empty] at glued
  exact glued.mono (by linarith)

/-- **(Agreement).** The test and its mirror image move the bound from v_s v_s′ to v₁ v₁′. -/
theorem agreement {v : V} (hv : v ∈ B) :
    MaxEntropyLE (glue (C *ᵥ θ) (n.glued B)) (sides {n.sys v 1} {n.sys v 1}) (σ.h {v} - σ.h B + 7 * q * σ.η) := by
  refine (flat.agree v hv).of_le
    ((test.moves _ _ (by indices n) fun w _ => ?_).sumSchmidt_glue_le (test.actsOn.compl (n.disjoint_tested_glued B)) θ)
  by_cases same : w = v
  · exact .inr ⟨⟨n.sys v (s v), by indices n⟩, ⟨n.sys v 1, by indices n⟩, n.sys v 2, by indices n⟩
  · exact .inl (by indices n)

end IsFlattened

/-- **Lemma 6.3.** Flatten, test, glue and normalize: the resulting state has the three properties. -/
theorem exists_threeProperties (σ : Setting d n) (L : Layout s B 𝓦) {t : ℕ} (largest : ∀ v, s v ≤ t)
    (small : (𝓦.card + 3 + q * (9 * t + 5)) * σ.e ≤ 1 / 2) :
    ∃ ω : State (α × Bool), ThreeProperties n B 𝓦 ω.entropy σ.h (q * (16 * t + 33) * σ.η) := by
  -- Flatten.
  obtain ⟨G, gentle, flat⟩ := σ.exists_flattened L
  let θ := G *ᵥ σ.Ω
  -- Test for equality.
  obtain ⟨C, test⟩ := σ.exists_equalityTest largest
  let ψ := C *ᵥ θ
  -- Glue.
  let ξ := glue ψ (n.glued B)
  -- Normalize. This costs about h(B) bits, which cancel against the same term in each bound on ξ.
  obtain ⟨ω, lower, upper⟩ := exists_normalized (ξ := ξ) (le_norm_glue test gentle (by linarith) B)
  have nonneg := σ.η_nonneg.trans σ.η_le
  refine ⟨ω, fun W hW J shows => ?marginals, ⟨?independence_upper, ?independence_lower⟩, fun v hv => ?agreement⟩
  case marginals =>
    obtain ⟨min, max⟩ := flat.marginals test hW shows
    have mirror := schmidt_glue_mirror ψ (n.glued B) J
    exact ⟨abs_le.2 ⟨by linarith [lower min], by linarith [upper max]⟩,
      abs_le.2 ⟨by linarith [lower (min.of_le mirror.1.le)], by linarith [upper (max.of_le mirror.2.le)]⟩⟩
  case independence_upper =>
    have short := (opNorm_le_one_iff.1 test.small _).trans (gentle.norm_le_one σ.typical.unit)
    have bound := upper (maxEntropyLE_glue_half short).compl
    rw [compl_sides, compl_compl, compl_empty] at bound
    linarith
  case independence_lower => linarith [lower (flat.independence test)]
  case agreement => linarith [upper (flat.agreement test hv)]

end Setting
end QuantumEntropy

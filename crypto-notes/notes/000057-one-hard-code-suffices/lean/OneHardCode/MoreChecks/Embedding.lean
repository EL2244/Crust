import OneHardCode.MoreChecks.MaskedList
import OneHardCode.MoreChecks.Problems

/-!
# From a structured matrix back to a uniform one

The list of the file `MaskedList` has a sparse error under which all masks cancel. Its syndrome is `P` times the syndrome of the
short instance, so it looks uniform.

The paper embeds in several stages, and needs uniform blocks in the structured error, so that the terms of the new error do not
cancel each other. Here a round has a single stage, and the list has one copy of `Z` for each group of the short instance, so
that no two terms of the new error meet.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {M R Γ I J K B₁ B₂ B₃ Q : Type} [Fintype M] [Fintype R] [Fintype Γ] [Fintype I] [Fintype J] [Fintype K]
  [Fintype B₁] [Fintype B₂] [Fintype B₃] [Fintype Q] {ε : ℝ} {u h n : ℕ}

namespace Embedding
variable {μ : Law ((J → Matrix M B₂ F2) × (Γ × I → J → Matrix B₂ B₁ F2))} {π : Law (Matrix M R F2)} {ν : Law (K → Matrix B₃ B₂ F2)}

/-! ## The new syndrome looks uniform -/

/-- The syndrome of the new list. In group `i` the old error is `W i`, at the position `ξ i`. -/
def syndrome (ξ : Γ → I) (W : Γ → Matrix B₁ Q F2) (Ω : Γ × I → J → Matrix B₂ B₁ F2) (S : Γ × J → K → Matrix B₃ B₂ F2)
    (H : Parts M (Γ × J) K (Γ × I) B₁ B₂ B₃) : Matrix M Q F2 :=
  ∑ i, (∑ j, (dot (H.1 (i, j)) (S (i, j)) + H.2.1 (i, j)) * Ω (i, ξ i) j + H.2.2 (i, ξ i)) * W i

/-- What the reduction adds to the short matrix, so that the terms `P * Q` of the masks cancel. -/
def shift (Ω : Γ × I → J → Matrix B₂ B₁ F2) (Q' : Γ × J → Matrix R B₂ F2) (y : Γ × I) : Matrix R B₁ F2 :=
  dot (fun j => Q' (y.1, j)) (Ω y)

/-- **All masks cancel.** -/
theorem masks_cancel [DecidableEq I] (ξ : Γ → I) (W : Γ → Matrix B₁ Q F2) (Ω) (S : Γ × J → K → Matrix B₃ B₂ F2)
    (Z : J → Matrix M B₂ F2) (c : Coins M R (Γ × J) K B₂ B₃) (H : Γ × I → Matrix R B₁ F2) :
    syndrome ξ W Ω S (list Prod.snd Z (fun y => dot Z (Ω y)) S c (H + shift Ω c.2.2)) =
      c.1 * dot H fun x => (if x.2 = ξ x.1 then 1 else 0 : F2) • W x.1 := by
  rw [dot, Fintype.sum_prod_type, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_smul]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Matrix.mul_assoc]
  congr 1
  simp only [list, shift, Pi.add_apply, Matrix.mul_add, mul_dot, Matrix.add_mul, Finset.sum_add_distrib]
  rw [dot, dot]
  cancel_pairs

theorem resample {ι α X : Type} [Fintype ι] [DecidableEq ι] (κ : Law α) (S : Finset ι) (f : (ι → α) → Law X) :
    (κ.iid ι).bind f = (κ.iid ι).bind fun c₀ => (κ.iid ι).bind fun c => f fun i => if i ∈ S then c₀ i else c i :=
  (congrArg (·.bind f) (Law.pi_resample (fun _ => κ) (· ∈ S))).symm.trans
    (Law.bind_comm (κ.iid ι) (κ.iid ι) fun c c₀ => f fun i => if i ∈ S then c₀ i else c i)

/-- The list looks uniform to a circuit `F` that knows only those errors which enter the syndrome. -/
theorem near_given_errors (structured : SurvivesOpening ε μ dot) (sparse : ∀ p ∈ μ.support, ∀ y, BlockSparse h (p.2 y))
    (masks : TallMasks (Γ × J) π ν (card Γ * h * card B₂ + (card Γ * card B₁ + card Q)) ε) (ξ : Γ → I) {X : Type} [AddCommGroup X]
    (F : (Γ × I → J → Matrix B₂ B₁ F2) → (Γ × J → K → Matrix B₃ B₂ F2) → Parts M (Γ × J) K (Γ × I) B₁ B₂ B₃ × Matrix M Q F2 → X)
    (cheap : ∀ S, Ands (fun x : _ × _ => F x.1 S x.2) n)
    (knows : ∀ (Ω Ω' : Γ × I → J → Matrix B₂ B₁ F2) (S S' : Γ × J → K → Matrix B₃ B₂ F2), (∀ i, Ω' (i, ξ i) = Ω (i, ξ i)) →
      (∀ i j, Ω (i, ξ i) j ≠ 0 → S' (i, j) = S (i, j)) → F Ω' S' = F Ω S) :
    (μ.bind fun p => (ν.iid (Γ × J)).bind fun S => (experiment π Prod.snd p.1 Q (fun y => dot p.1 (p.2 y)) S).map (F p.2 S))
      ∼[(n + 1) * ε + (n + 1) * ε] μ.bind fun p => (ν.iid (Γ × J)).bind fun S => law (F p.2 S) := by
  classical
  let active : Finset (Γ × I) := Finset.univ.image fun i => (i, ξ i)
  let used (Ω : Γ × I → J → Matrix B₂ B₁ F2) : Finset (Γ × J) :=
    Finset.univ.biUnion fun i => (activeBlocks (Ω (i, ξ i))).image fun j => (i, j)
  refine Near.trans (ν := μ.bind fun p => (ν.iid (Γ × J)).bind fun S => (unif (Γ × I → Matrix M B₁ F2)).bind fun U =>
    (experiment π Prod.snd p.1 Q (fun y => if y ∈ active then dot p.1 (p.2 y) else U y) S).map (F p.2 S)) ?syndromes ?masks
  case syndromes =>
    -- Open the active errors. The other structured syndromes become uniform.
    have same (Ω : Γ × I → J → Matrix B₂ B₁ F2) (S) : F (fun y => if y ∈ active then Ω y else 0) S = F Ω S :=
      knows _ _ _ _ (fun i => ite_eq_left (by simp [active])) fun _ _ _ => rfl
    have step (S) (c : Coins M R (Γ × J) K B₂ B₃) (x : (Γ × I → Matrix R B₁ F2) × Matrix R Q F2) :=
      (structured (· ∈ active)).map_ands ((cheap S).pre
        (fun v : _ × _ × _ => (v.2.1, list Prod.snd v.1 v.2.2 S c x.1, c.1 * x.2)) (by unfold list; affine))
    unfold experiment
    generalize π.prod _ = coins
    refine (Near.bind (ν.iid (Γ × J)) fun S _ => Near.bind coins fun c _ => Near.bind (unif _) fun x _ => step S c x).congr ?_ ?_ <;>
      reorder using simp only [opening, decide_eq_true_eq, same, ite_self]
  case masks =>
    -- Fix the errors of the few masks that the active errors use. The other masks become uniform.
    refine Near.bind μ fun p hp => ?_
    have few : (used p.2).card ≤ card Γ * h := Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
      let ⟨S, few, zero⟩ := (sparse p hp (i, ξ i)).2
      Finset.card_image_le.trans
        ((Finset.card_le_card fun j hj => not_imp_comm.1 (zero j) (by simpa [activeBlocks] using hj)).trans few)
    have same (S₀ S : Γ × J → K → Matrix B₃ B₂ F2) : F p.2 (fun g => if g ∈ used p.2 then S₀ g else S g) = F p.2 S₀ :=
      knows _ _ _ _ (fun _ => rfl) fun i j ne => ite_eq_left (by simpa [used, activeBlocks] using ne)
    refine (Near.bind (ν.iid (Γ × J)) fun S₀ _ => (experiment_near Prod.snd p.1 (used p.2) active (fun y => dot p.1 (p.2 y)) S₀
      fun A _ fits => masks A (fits.trans ?_)).map_ands ((cheap S₀).pre (Prod.mk p.2) (.pair (.const _) (.refl _)))).congr
      (Eq.trans ?_ (resample ν (used p.2) _).symm) rfl
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ few) (Nat.add_le_add_right (Nat.mul_le_mul_right _ Finset.card_image_le) _)
    · simp only [same]
      rfl

/-- For a uniform list, the new syndrome looks uniform. -/
theorem fresh [DecidableEq I] {β : Law ((Γ → I) × (Γ → Matrix B₁ Q F2))}
    (base : Hard R (β.map fun p (x : Γ × I) => (if x.2 = p.1 x.1 then 1 else 0 : F2) • p.2 x.1) ε)
    (structured : SurvivesOpening ε μ dot) (sparse : ∀ p ∈ μ.support, ∀ y, BlockSparse h (p.2 y))
    (masks : TallMasks (Γ × J) π ν (card Γ * h * card B₂ + (card Γ * card B₁ + card Q)) ε)
    (size : dim (Γ × I → J → Matrix B₂ B₁ F2) * dim (Parts M (Γ × J) K (Γ × I) B₁ B₂ B₃ × Matrix M Q F2) ≤ n) :
    Fresh ((4 * n + 5) * ε) (β.prod (μ.prod (ν.iid (Γ × J)))) fun p => syndrome (M := M) p.1.1 p.1.2 p.2.1.2 p.2.2 := by
  -- The uniform list becomes the masked list, the short syndrome becomes uniform, and the list becomes uniform again.
  have real := Near.bind β fun p _ => near_given_errors structured sparse masks p.1 (fun Ω S x => (x.1, syndrome p.1 p.2 Ω S x.1))
    (fun S => (Ands.biaffine (fun Ω (x : _ × Matrix M Q F2) => (x.1, syndrome (M := M) p.1 p.2 Ω S x.1))
      (by unfold syndrome; affine) (by unfold syndrome; affine [add_dot])).mono size)
    fun Ω Ω' S S' hΩ hS => funext fun x => congrArg (Prod.mk _) <| Finset.sum_congr rfl fun i _ => by
      refine congrArg (fun X => (X + x.1.2.2 (i, p.1 i)) * p.2 i) (Finset.sum_congr rfl fun j _ => ?_)
      by_cases zero : Ω (i, p.1 i) j = 0
      · simp only [hΩ, zero, Matrix.mul_zero]
      · rw [hΩ, hS i j zero]
  have reduction := Near.bind μ fun z _ => Near.bind (ν.iid (Γ × J)) fun S _ =>
    Near.process base (π.prod (unif ((Γ × J → K → Matrix M B₃ F2) × (Γ × J → Matrix R B₂ F2))))
      (fun c x => (list Prod.snd z.1 (fun y => dot z.1 (z.2 y)) S c (x.1 + shift z.2 c.2.2), c.1 * x.2)) (by unfold list; affine)
  obtain ⟨p₀⟩ := β.nonempty
  have ideal := near_given_errors (n := n) structured sparse masks p₀.1 (fun _ _ x => x) (fun _ => .of_affine (AffineIn.refl _).snd)
    fun _ _ _ _ _ _ => rfl
  simp only [Law.bind_const, law_id] at ideal
  refine Near.mono (((real.symm.congr ?_ rfl).trans (reduction.congr ?_ ?_)).trans ideal) (by linarith)
  · exact each% β fun p _ => each% μ fun z _ => each% (ν.iid (Γ × J)) fun S _ => law_fst fun H => (H, syndrome p.1 p.2 z.2 S H)
  · unfold experiment
    refine each% β fun p _ => each% μ fun z _ => each% (ν.iid (Γ × J)) fun S _ => each% (π.prod _) fun c _ => ?_
    let L := list Prod.snd z.1 (fun y => dot z.1 (z.2 y)) S c
    refine Eq.trans (law_congr fun H => ?_)
      ((law_shift (shift z.2 c.2.2) _).trans (law_fst fun E => (L E, syndrome p.1 p.2 z.2 S (L E))).symm)
    exact congrArg (Prod.mk _) (masks_cancel _ _ _ _ _ _ _).symm
  · unfold experiment
    refine each% μ fun z _ => each% (ν.iid (Γ × J)) fun S _ => each% (π.prod _) fun c _ => ?_
    refine Eq.trans (law_congr fun x => ?_) (law_shift (shift z.2 c.2.2, 0) _)
    simp only [Prod.fst_add, Prod.snd_add, add_zero]

/-! ## The new error is sparse -/

/-- The new error in one group. The matrices `X₁` and `X₂` bring all blocks to one size. -/
def error [DecidableEq I] (X₁ : Matrix B₃ B₁ F2) (X₂ : Matrix B₃ B₂ F2) (ξ : I) (W : Matrix B₁ Q F2) (Ω : J → Matrix B₂ B₁ F2)
    (S : J → K → Matrix B₃ B₂ F2) : J × Option K ⊕ I → Matrix B₃ Q F2 :=
  Sum.elim (fun x => x.2.elim X₂ (S x.1) * Ω x.1 * W) fun i => if i = ξ then X₁ * W else 0

theorem error_sparse [DecidableEq I] {X₁ : Matrix B₃ B₁ F2} {X₂ : Matrix B₃ B₂ F2} {W : Matrix B₁ Q F2} {Ω : J → Matrix B₂ B₁ F2}
    {S : J → K → Matrix B₃ B₂ F2} (one₁ : OneToOne X₁) (one₂ : OneToOne X₂) (ξ : I) (hW : ZeroOrActive W) (hΩ : BlockSparse h Ω)
    (hS : ∀ j, BlockSparse u (S j)) : BlockSparse (h * (u + 1) + 1) (error X₁ X₂ ξ W Ω S) := by
  classical
  obtain ⟨cleanΩ, A, few, zero⟩ := hΩ
  choose cleanS A' few' zero' using hS
  refine ⟨?_, insert (.inr ξ) (A.biUnion fun j => insert (.inl (j, none)) ((A' j).image fun k => .inl (j, some k))), ?_, ?_⟩
  · rintro (⟨j, _ | k⟩ | v)
    · exact (ZeroOrActive.mul (.inr one₂) (cleanΩ j)).mul hW
    · exact ((cleanS j k).mul (cleanΩ j)).mul hW
    · simp only [error, Sum.elim_inr]
      split_ifs
      exacts [.mul (.inr one₁) hW, .inl rfl]
  · grw [Finset.card_insert_le, Finset.card_biUnion_le_card_mul _ _ (u + 1) fun j _ => ?_, few]
    grw [Finset.card_insert_le, Finset.card_image_le, few' j]
  · rintro (⟨j, k⟩ | v) outside
    · by_cases hj : j ∈ A
      · rcases k with _ | k
        · simp [hj] at outside
        · simp [error, zero' j k (by simpa [hj] using outside)]
      · simp [error, zero j hj]
    · exact ite_eq_right (by simpa using outside)

end Embedding

open Embedding in
/-- **The embedding** (Lemma 17.9). The new instance has the rows of the structured one, and its blocks are those of the short one
and of the masks. -/
theorem StructuredDecoding.embed [DecidableEq I] {π : Law (Matrix M R F2)} {ν : Law (K → Matrix B₃ B₂ F2)}
    (structured : StructuredDecoding (Γ × I) M J B₂ B₁ h ε) (base : HardSums R Γ B₁ Q (fun ξ i : I => if i = ξ then 1 else 0) ε)
    (masks : TallMasks (Γ × J) π ν (card Γ * h * card B₂ + (card Γ * card B₁ + card Q)) ε)
    (sparse' : ∀ S ∈ ν.support, BlockSparse u S) (fits₁ : card B₁ ≤ card B₃) (fits₂ : card B₂ ≤ card B₃)
    (size : dim (Γ × I → J → Matrix B₂ B₁ F2) * dim (Parts M (Γ × J) K (Γ × I) B₁ B₂ B₃ × Matrix M Q F2) ≤ n) :
    HardErrors M (Γ × (J × Option K ⊕ I)) B₃ Q (card Γ * (h * (u + 1) + 1)) ((4 * n + 5) * ε) := by
  obtain ⟨μ, sparse, structured⟩ := structured
  obtain ⟨β, clean, base⟩ := base
  obtain ⟨X₁, one₁⟩ := exists_oneToOne fits₁
  obtain ⟨X₂, one₂⟩ := exists_oneToOne fits₂
  refine ⟨(β.prod (μ.prod (ν.iid (Γ × J)))).map fun p x =>
    error X₁ X₂ (p.1.1 x.1) (p.1.2 x.1) (p.2.1.2 (x.1, p.1.1 x.1)) (fun j => p.2.2 (x.1, j)) x.2, fun _ hp => ?_, ?_⟩
  · rw [Law.mem_support_map] at hp
    obtain ⟨⟨⟨ξ, W⟩, z, S⟩, hp, rfl⟩ := hp
    simp only [Law.mem_support_prod, Law.mem_support_pi] at hp
    exact BlockSparse.of_groups fun i => error_sparse one₁ one₂ (ξ i) (clean _ hp.1 i) (sparse z hp.2.1 (i, ξ i))
      fun j => sparse' _ (hp.2.2 (i, j))
  let narrow (H : Γ × (J × Option K ⊕ I) → Matrix M B₃ F2) : Parts M (Γ × J) K (Γ × I) B₁ B₂ B₃ :=
    (fun g k => H (g.1, .inl (g.2, some k)), fun g => H (g.1, .inl (g.2, none)) * X₂, fun y => H (y.1, .inr y.2) * X₁)
  have onto : Surjective narrow := fun y => by
    choose L hL using fun g => one₂.onto (y.2.1 g)
    choose U hU using fun g => one₁.onto (y.2.2 g)
    refine ⟨fun x => Sum.elim (fun z : J × Option K => z.2.elim (L (x.1, z.1)) (y.1 (x.1, z.1))) (fun v => U (x.1, v)) x.2, ?_⟩
    exact Prod.ext rfl (Prod.ext (funext hL) (funext hU))
  refine ((fresh base structured sparse masks size).pullback narrow
    (fun _ _ => by simp only [narrow, Pi.add_apply, Matrix.add_mul]; rfl) onto).hard fun p H => ?_
  rw [dot, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [error, narrow, dot, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Sum.elim_inl, Sum.elim_inr,
    Option.elim, Matrix.add_mul, Matrix.sum_mul, Matrix.mul_assoc]
  exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => add_comm _ _)
    ((Finset.sum_eq_single (p.1.1 i) (by simp +contextual) (by simp)).trans (by simp))

end OneHardCode

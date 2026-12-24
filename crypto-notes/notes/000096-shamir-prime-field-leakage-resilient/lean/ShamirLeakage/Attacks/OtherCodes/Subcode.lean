import ShamirLeakage.Definitions.Leakage

/-!
# Cutting a code down to an MDS code (Theorem A.1, Step 3)

Over a large field, a code in which any `t` coordinates can take any values has an MDS subcode of dimension `t`. The
paper takes a random subcode. Here the code is cut by one hyperplane at a time, for as long as it is too large.
-/

namespace ShamirLeakage.OtherCodes

open Finset

variable {F : Type} [Field F] {n t : ℕ}

/-- Any `t` coordinates of a codeword can be prescribed. -/
def Interpolates (code : LinearCode F (Fin n)) (t : ℕ) : Prop :=
  ∀ T : Finset (Fin n), #T = t → ∀ y : Fin n → F, ∃ x ∈ code, ∀ i ∈ T, x i = y i

theorem Interpolates.surjective {code : LinearCode F (Fin n)} (h : Interpolates code t) {T : Finset (Fin n)}
    (hT : #T = t) : Function.Surjective fun (x : code) (i : T) => x.val i := fun y => by
  obtain ⟨x, hx, agree⟩ := h T hT fun i => if hi : i ∈ T then y ⟨i, hi⟩ else 0
  exact ⟨⟨x, hx⟩, funext fun i => by simpa using agree i i.2⟩

variable [Fintype F]

/-- Fewer than `|F|` nonzero vectors all lie outside some one hyperplane. -/
theorem exists_functional_ne_zero {κ : Type} (s : Finset κ) (v : κ → Fin n → F) (hv : ∀ a ∈ s, v a ≠ 0)
    (hs : #s < Fintype.card F) : ∃ f : Module.Dual F (Fin n → F), ∀ a ∈ s, f (v a) ≠ 0 := by
  have uncovered := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (univ : Finset s)
    (fun a => LinearMap.ker (Module.Dual.eval F _ (v a)))
    (fun a => by simpa [Module.eval_apply_eq_zero_iff] using hv a a.2) (by simpa)
  simpa [Set.ssubset_univ_iff, Set.iUnion_eq_univ_iff] using uncovered

/-- An interpolating code that is not MDS has a nonzero word vanishing at any `t` given coordinates. -/
theorem Interpolates.exists_vanishing {code : LinearCode F (Fin n)} (h : Interpolates code t) (large : ¬IsMDS code t)
    {T : Finset (Fin n)} (hT : #T = t) : ∃ v ∈ code, (∀ i ∈ T, v i = 0) ∧ v ≠ 0 := by
  by_contra! none
  have injective : Function.Injective fun (x : code) (i : T) => x.val i := fun x x' same =>
    Subtype.ext <| sub_eq_zero.1 <| none _ (code.sub_mem x.2 x'.2) fun i hi => sub_eq_zero.2 (congrFun same ⟨i, hi⟩)
  refine large fun T' hT' => (h.surjective hT').bijective_of_nat_card_le ?_
  refine (Nat.card_le_card_of_injective _ injective).trans_eq ?_
  simp [hT, hT']

/-- **Step 3.** Over a field with more than `n.choose t` elements, an interpolating code has an MDS subcode. -/
theorem Interpolates.exists_mds_subcode {code : LinearCode F (Fin n)} (h : Interpolates code t)
    (hF : n.choose t < Fintype.card F) : ∃ sub ≤ code, IsMDS sub t := by
  obtain ⟨sub, le, hsub, minimal⟩ := exists_minimal_le_of_wellFoundedLT (Interpolates · t) code h
  refine ⟨sub, le, fun T₀ hT₀ => by_contra fun large => ?_⟩
  choose! v mem vanish nonzero using fun T => hsub.exists_vanishing (T := T) fun mds => large (mds T₀ hT₀)
  obtain ⟨f, hf⟩ := exists_functional_ne_zero (powersetCard t univ) v
    (fun T hT => nonzero T (mem_powersetCard.1 hT).2) (by simpa using hF)
  replace hf (T) (hT : #T = t) := hf T (mem_powersetCard.2 ⟨subset_univ _, hT⟩)
  -- A multiple of `v T` moves a word into the hyperplane without changing it on `T`.
  have smaller : Interpolates (sub ⊓ LinearMap.ker f) t := fun T hT y => by
    obtain ⟨x, hx, agree⟩ := hsub T hT y
    refine ⟨x - (f x / f (v T)) • v T, ⟨sub.sub_mem hx (sub.smul_mem _ (mem T hT)), ?_⟩, fun i hi => ?_⟩
    · simp [hf T hT]
    · simp [vanish T hT i hi, agree i hi]
  exact hf T₀ hT₀ (minimal smaller inf_le_left (mem T₀ hT₀)).2

end ShamirLeakage.OtherCodes

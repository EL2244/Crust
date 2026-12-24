import Tanner.Hypergraph

/-!
# From one fibre to a box

Translations of `F ^ s` preserve the code on the cover. So if its words take all values on the fibre over the origin,
they do so on any one fibre, and Lagrange polynomials in the counters combine the fibres over a box.
-/

namespace Tanner
open Finset LinearCode Hypergraph

variable {F Ω : Type} [Field F] {s : ℕ} {H : Hypergraph F s Ω} {d : Fin s → ℕ}

/-- A word on the cover, translated by `τ`. -/
def translate (τ : Fin s → F) : Module.End F (Ω × (Fin s → F) → F) := LinearMap.funLeft F F fun e => (e.1, e.2 + τ)

@[simp] theorem translate_apply (τ : Fin s → F) (f : Ω × (Fin s → F) → F) (e : Ω × (Fin s → F)) :
    translate τ f e = f (e.1, e.2 + τ) := rfl

theorem translate_mem_code {f : Ω × (Fin s → F) → F} (hf : f ∈ H.cover.code d) (τ : Fin s → F) :
    translate τ f ∈ H.cover.code d :=
  mem_code.2 fun i e => by simpa [add_right_comm] using mem_code.1 hf i (e.1, e.2 + τ)

theorem comp_add_mem_reedSolomon {L : F → F} {k : ℕ} (hL : L ∈ reedSolomon id (k + 1)) (a : F) :
    (fun t => L (a + t)) ∈ reedSolomon id (k + 1) := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon_succ.1 hL
  refine mem_reedSolomon_succ.2 ⟨p.comp (.X + .C a), Polynomial.natDegree_comp_le.trans ?_, by simp [add_comm]⟩
  rwa [Polynomial.natDegree_X_add_C, mul_one]

/-- The product code in the counters lies in the code on the cover. -/
theorem prod_mem_cover_code {L : Fin s → F → F} (hL : ∀ i, L i ∈ reedSolomon id (d i + 1)) :
    (fun e => ∏ j, L j (e.2 j)) ∈ H.cover.code d := by
  refine mem_code.2 fun i e => ?_
  have split (t : F) : ∏ j, L j ((H.cover.line i e t).2 j) = (∏ j ∈ univ.erase i, L j (e.2 j)) * L i (e.2 i + t) := by
    rw [← prod_erase_mul univ _ (mem_univ i)]
    exact congrArg₂ _ (prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]) (by simp)
  simp only [split]
  exact Submodule.smul_mem _ _ (comp_add_mem_reedSolomon (hL i) (e.2 i))

/-- Prescribing the values over a box with sides `A i`, and not just over the origin, costs `|A i| - 1` in degree. -/
theorem takesAllValues_box (origin : ∀ φ : Ω → F, ∃ f ∈ H.cover.code d, ∀ ω, f (ω, 0) = φ ω)
    (A : Fin s → Finset F) : TakesAllValues (H.cover.code fun i => #(A i) - 1 + d i) {e | ∀ i, e.2 i ∈ A i} := by
  classical
  intro φ
  choose f hf fibre using fun c => origin fun ω => φ (ω, c)
  choose L hL lagrange using fun i (c : F) =>
    exists_mem_reedSolomon_agree Function.injective_id (T := A i) (k := #(A i) - 1 + 1) (by omega)
      fun a => if c = a then (1 : F) else 0
  have term (c : Fin s → F) := mul_mem_code (prod_mem_cover_code fun i => hL i (c i)) (translate_mem_code (hf c) (-c))
  refine ⟨_, Submodule.sum_mem _ fun c (_ : c ∈ Fintype.piFinset A) => term c, ?_⟩
  rintro ⟨ω, a⟩ (ha : ∀ i, a i ∈ A i)
  have indicator (c : Fin s → F) : ∏ i, L i (c i) (a i) = if c = a then 1 else 0 := by
    rw [prod_congr rfl fun i _ => lagrange i (c i) (a i) (ha i)]
    split_ifs with same
    · simp [same]
    · obtain ⟨i, ne⟩ := Function.ne_iff.1 same
      exact prod_eq_zero (mem_univ i) (ite_eq_right ne)
  simp only [Finset.sum_apply, Pi.mul_apply, translate_apply, indicator, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', ite_eq_left (Fintype.mem_piFinset.2 ha), add_neg_cancel, fibre]

end Tanner

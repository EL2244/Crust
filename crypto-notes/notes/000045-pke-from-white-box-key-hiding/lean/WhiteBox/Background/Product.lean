import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# Random oracles with independent answers

The domain may be infinite. Since a `Law` has finite support, only finitely many answers are then random.
-/

noncomputable section
namespace WhiteBox
open Cryptography Function

variable {Q R α : Type}

/-- The answers are independent: any set of them may be kept while the others are drawn again. -/
def IsProduct (μ : Law (Q → R)) : Prop :=
  ∀ (T : Q → Prop) [DecidablePred T], (μ.bind fun H₁ => μ.map fun H₂ q => if T q then H₁ q else H₂ q) = μ

theorem IsProduct.ex_eq {μ : Law (Q → R)} (h : IsProduct μ) (T : Q → Prop) [DecidablePred T] (φ : (Q → R) → ℝ) :
    μ.ex φ = μ.ex fun H₁ => μ.ex fun H₂ => φ fun q => if T q then H₁ q else H₂ q := congrArg (·.ex φ) (h T).symm

/-- One answer is drawn first. -/
theorem IsProduct.ex_update [DecidableEq Q] {μ : Law (Q → R)} (h : IsProduct μ) (q : Q) (φ : (Q → R) → ℝ) :
    μ.ex φ = (μ.map (· q)).ex fun r => μ.ex fun H => φ (update H q r) :=
  (h.ex_eq (· = q) φ).trans <| μ.ex_congr fun H₁ => μ.ex_congr fun H₂ => congrArg φ <| funext fun x => by
    by_cases same : x = q <;> simp [same]

/-! ## Building one -/

open Classical in
/-- Each query `q` in `S` gets an independent answer from `μ q`, and the other queries get the answer `d`. -/
def piOn (S : Finset Q) (μ : Q → Law R) (d : R) : Law (Q → R) :=
  (Law.pi fun q : S => μ q).map (updateFinset (fun _ => d) S)

section
variable {S : Finset Q} {μ : Q → Law R} {d : R} {q : Q}

theorem isProduct_piOn : IsProduct (piOn S μ d) := fun T _ => by
  conv_rhs => rw [piOn, ← Law.pi_resample _ fun q : S => ¬T q]
  refine Law.bind_congr (Law.pi fun q : S => μ q) fun H₁ =>
    Law.map_congr (Law.pi fun q : S => μ q) fun H₂ => funext fun q => ?_
  by_cases kept : T q <;> simp [updateFinset, kept]

theorem piOn_map_of_mem (h : q ∈ S) : (piOn S μ d).map (· q) = μ q := by
  simp only [piOn, Law.map_map, updateFinset, dite_eq_left h]
  exact Law.pi_map_apply (fun q : S => μ q) ⟨q, h⟩

theorem piOn_map_of_notMem (h : q ∉ S) : (piOn S μ d).map (· q) = .pure d := by simp [piOn, updateFinset, h]

theorem piOn_map_comp {ι : Type} [Finite ι] {q : ι → Q} (distinct : Injective q) (h : ∀ i, q i ∈ S) :
    ((piOn S μ d).map fun H i => H (q i)) = Law.pi fun i => μ (q i) := by
  simp only [piOn, Law.map_map, updateFinset, h, dite_true]
  exact Law.pi_map_comp (fun q : S => μ q) (e := fun i => ⟨q i, h i⟩) fun _ _ same => distinct (congrArg Subtype.val same)

end

/-! ## What an algorithm has not read is still random -/

open Classical in
/-- The oracle `H`, overwritten by the partial assignment `Y`. If a point is listed twice, its first value counts. -/
def patch (Y : List (Q × R)) (H : Q → R) (q : Q) : R := (Y.lookup q).getD (H q)

variable {Y : List (Q × R)} {H H' H₁ H₂ : Q → R} {q : Q}

theorem patch_of_notMem (h : q ∉ Y.map Prod.fst) : patch Y H q = H q := by
  classical rw [patch, List.lookup_eq_none_iff.2 (by grind), Option.getD_none]

theorem patch_of_mem (h : q ∈ Y.map Prod.fst) : patch Y H q = patch Y H' q := by
  classical
  obtain ⟨r, found⟩ : ∃ r, Y.lookup q = some r := Option.isSome_iff_exists.1 (by simpa using h)
  simp only [patch, found, Option.getD_some]

theorem patch_concat [DecidableEq Q] (Y : List (Q × R)) (H : Q → R) (q : Q) (r : R) :
    patch (Y ++ [(q, r)]) H = patch Y (update H q r) := funext fun x => by
  simp only [patch, List.lookup_append, Option.getD_or]
  grind

theorem patch_trace {A : QueryAlg Q R α} [Decidable (q ∈ A.asked H₁)] :
    patch (A.trace H₁) H₂ q = if q ∈ A.asked H₁ then H₁ q else H₂ q := by
  classical
  split_ifs with asked
  · rw [patch, QueryAlg.trace, List.lookup_graph H₁ asked, Option.getD_some]
  · exact patch_of_notMem (by simpa using asked)

/-- After a run, the oracle is a fresh random oracle that extends the trace. -/
theorem IsProduct.ex_resample {μ : Law (Q → R)} (h : IsProduct μ) (A : QueryAlg Q R α) (φ : α → List (Q × R) → (Q → R) → ℝ) :
    (μ.ex fun H => φ (A.run H) (A.trace H) H) =
      μ.ex fun H₁ => μ.ex fun H₂ => φ (A.run H₁) (A.trace H₁) (patch (A.trace H₁) H₂) := by
  classical
  have byQueries (ψ : (Q → R) → ℝ) :
      μ.ex ψ = ∑ l ∈ μ.support.image A.asked, μ.ex fun H => if A.asked H = l then ψ H else 0 := by
    rw [← Law.ex_sum]
    exact μ.ex_congr_support fun H hH => by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ hH)]
  refine (byQueries _).trans (Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (byQueries _).symm)
  refine (h.ex_eq (· ∈ l) _).trans (μ.ex_congr fun H₁ => ?_)
  split_ifs with asks
  · subst asks
    refine μ.ex_congr fun H₂ => ?_
    have same : ∀ q ∈ A.asked H₁, (fun q => if q ∈ A.asked H₁ then H₁ q else H₂ q) q = H₁ q := fun _ hq => ite_eq_left hq
    rw [ite_eq_left (QueryAlg.asked_congr same), QueryAlg.run_congr same, QueryAlg.trace_congr same]
    exact congrArg _ (funext fun _ => patch_trace.symm)
  · refine (μ.ex_congr fun H₂ => ite_eq_right fun mixed => asks ?_).trans (μ.ex_const 0)
    exact (QueryAlg.asked_congr fun q hq => (ite_eq_left (mixed ▸ hq)).symm).trans mixed

end WhiteBox

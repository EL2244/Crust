import Shared.Cryptography.ZeroKnowledge.Hardness
import Shared.Cryptography.ZeroKnowledge.Polarization
import Shared.Cryptography.ZeroKnowledge.Protocol

/-! # Complete problems for statistical zero knowledge

Three steps go round in a circle. A problem in SZK reduces to Entropy Difference (`Hardness`), a problem that reduces to Entropy
Difference can be polarized (`Polarization`), and a problem that can be polarized is in SZK (`Protocol`). The theorems of Sahai
and Vadhan, of Goldreich and Vadhan, and of Okamoto are read off from the circle. -/

noncomputable section
open Complexity Cryptography

variable {α β : Type} [Coded α] [Coded β] {A : PromiseProblem α} {B : PromiseProblem β}

namespace Complexity.PromiseProblem

theorem InSZK.polarizable (h : A.InSZK) : A.Polarizable :=
  h.reducesTo_entropyDifference.polarizable entropyDifference_polarizable

theorem Polarizable.inSZK (h : A.Polarizable) : A.InSZK :=
  let ⟨V, P, proof, zeroKnowledge, _⟩ := h.exists_laconic_proof
  ⟨V, P, proof, zeroKnowledge⟩

/-- SZK is closed under Karp reductions. -/
theorem ReducesTo.inSZK (h : A.ReducesTo B) (hB : B.InSZK) : A.InSZK := (h.polarizable hB.polarizable).inSZK

theorem InSZK.reducesTo_statisticalDifference (h : A.InSZK) : A.ReducesTo (statisticalDifference (2 / 3) (1 / 3)) :=
  h.polarizable.reducesTo (by norm_num) _ (by norm_num)

end Complexity.PromiseProblem

namespace Cryptography

theorem statisticalDifference_inSZK : (statisticalDifference (2 / 3) (1 / 3)).InSZK := statisticalDifference_polarizable.inSZK

theorem entropyDifference_inSZK : entropyDifference.InSZK := entropyDifference_polarizable.inSZK

theorem inSZK_iff_polarizable : A.InSZK ↔ A.Polarizable := ⟨(·.polarizable), (·.inSZK)⟩

/-- **Statistical Difference is complete for SZK** (Sahai and Vadhan). -/
theorem statisticalDifference_complete : A.InSZK ↔ A.ReducesTo (statisticalDifference (2 / 3) (1 / 3)) :=
  ⟨(·.reducesTo_statisticalDifference), (·.inSZK statisticalDifference_inSZK)⟩

/-- **Entropy Difference is complete for SZK** (Goldreich and Vadhan). -/
theorem entropyDifference_complete : A.InSZK ↔ A.ReducesTo entropyDifference :=
  ⟨(·.reducesTo_entropyDifference), (·.inSZK entropyDifference_inSZK)⟩

/-- A problem that is decided by comparing a sum of entropies with two constants is in SZK. -/
theorem PEntropy.inSZK {q : α → ℝ} (h : PEntropy enc q) {low high : ℝ} (gap : low < high) (yes : ∀ x ∈ A.yes, high ≤ q x)
    (no : ∀ x ∈ A.no, q x ≤ low) : A.InSZK := entropyDifference_complete.2 (h.reducesTo gap yes no)

end Cryptography

namespace Complexity.PromiseProblem

/-- **SZK is closed under complement** (Okamoto). -/
theorem InSZK.compl (h : A.InSZK) : A.compl.InSZK :=
  let ⟨_, hf, yes, no⟩ := h.reducesTo_entropyDifference
  (PEntropy.entropyGap hf.ptime).neg.inSZK (low := -1) (high := -(-1)) (by norm_num) (fun x hx => neg_le_neg (no x hx))
    fun x hx => neg_le_neg (yes x hx)

/-- SZK contains BPP. -/
theorem InBPP.inSZK (h : A.InBPP) : A.InSZK := by
  obtain ⟨T, c, hT, yes, no⟩ := h
  have coins : PSample enc fun x : α => (unif Bool).iid (Fin (poly c (codeLength x))) :=
    ((PSample.law (f := fun _ (b : F2) => decide (b = 1)) (.const F2) (by ptime)).congr fun _ =>
      (law_bijective ⟨by decide, by decide⟩).symm).iid (by ptime)
  have input : PTime (ext enc fun x : α => Fin (poly c (codeLength x)) → Bool) fun p => (p.1, List.ofFn p.2) := by ptime
  have accepted : PEntropy enc fun x : α => coinProb (poly c (codeLength x)) fun r => (x, r) ∈ T :=
    (PEntropy.pr (E := fun x r => (x, List.ofFn r) ∈ T) coins (hT.pdec.pull _ input)).congr fun x => by
      rw [← unif_fun, pr_unif', coinProb, Nat.card_eq_fintype_card (α := _ → Bool)]
      simp
  exact accepted.inSZK (by norm_num) yes no

end Complexity.PromiseProblem

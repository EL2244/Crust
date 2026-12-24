import ThreeXors.PublicKeys.PathHiding.EncodingsOfAllPrograms
import Foundations.Circuit.Local
import Foundations.Prob.XorLemma

/-! # Weakening the bounds

Generators (`ShallowStep`) and path-hiding encodings (`HasEncodings`) remain secure for smaller distinguishers and
larger advantages. Encodings also exist for smaller programs, and within any larger bound on their size. -/

open scoped Classical

noncomputable section

namespace Pke.Obf

variable {S S' : ℕ} {ε ε' : ℝ}

theorem ShallowStep.mono {n c : ℕ} {G : V n → V n × F2} (h : ShallowStep n c S ε G) (hS : S' ≤ S) (hε : ε ≤ ε') :
    ShallowStep n c S' ε' G :=
  ⟨⟨h.circ, h.secure.mono hS hε⟩, h.prog⟩

theorem HasEncodings.mono {T T' Z Z' : ℕ} (h : HasEncodings T Z S ε) (hT : T' ≤ T) (hZ : Z ≤ Z') (hS : S' ≤ S)
    (hε : ε ≤ ε') : HasEncodings T' Z' S' ε' := fun σ o d P sized =>
  let ⟨r, b, B, small, correct, hides⟩ := h σ o d P (sized.mono hT)
  ⟨r, b, B, ⟨small.lens.trans hZ, small.enc.mono hZ, small.read.mono hZ⟩, correct,
    fun a a' z agree => (hides a a' z agree).mono hS hε⟩

end Pke.Obf

import ThreeXors.Paper.General.Translation.Basic
import ThreeXors.Background.Translation.EnumeratingLists
import Bridges.ThreeXors.Circuits
import Shared.Probability.Part

/-! # Three notions of indistinguishability agree

The statements use the shared library's laws, the working definitions count the entries of a list, and the long proof
uses the laws and circuits of `Foundations`, whose names start with `Pke`. -/

namespace ThreeXors.Paper
open Complexity Cryptography Bridges Pke.GeneralProof
variable {Ω Ω' ι : Type} [_root_.Finite Ω] [Nonempty Ω] [_root_.Finite Ω'] [Nonempty Ω'] [_root_.Finite ι] {S : ℕ}

theorem pr_unif_eq (E : Ω → Prop) : (Pke.unif Ω).pr E = (unif Ω).pr E := by
  classical
  have := Fintype.ofFinite Ω
  rw [Pke.Law.pr_eq, Law.pr_eq, Pke.ex_unif, ex_unif, Fintype.expect_eq_sum_div_card]

theorem indist_iff_foundations (X : Ω → ι → F2) (Y : Ω' → ι → F2) (ε : ℝ) :
    Indist S ε (law X) (law Y) ↔ Pke.Indist S ε (Pke.law X) (Pke.law Y) := by
  refine forall_congr' fun D => imp_congr ?_ ?_
  · exact (Bridges.hasCircuit_unit_iff D).symm.trans (Split.circ_iff.trans
      ⟨(Pke.IsProj.apply ()).comp_circ, fun h => (Pke.HasCirc.pi_const fun _ => h).mono (by simp)⟩)
  · rw [Pke.pr_law, Pke.pr_law, pr_unif_eq, pr_unif_eq]
    rfl

/-- `Enum l f` says that the list l holds one value of f for each argument. -/
theorem indist_iff_lists {α β : Type} {l : List α} {l' : List β} {f : Ω → α} {g : Ω' → β} (h : Enum l f)
    (h' : Enum l' g) (X : α → ι → F2) (Y : β → ι → F2) (ε : ℚ) :
    Indist S ε (law fun ω => X (f ω)) (law fun ω => Y (g ω)) ↔ Generic.Ind (ι := ι) l X l' Y S ε :=
  (indist_iff_foundations ..).trans (ind_iff h h' X Y S ε).symm

/-- Rearranging the bits changes nothing. -/
theorem indist_map_iff {X Y : Type} [Complexity.Bits X] [Complexity.Bits Y] {f : X → Y} {g : Y → X} (hf : IsProj f)
    (hg : IsProj g) (inverse : ∀ x, g (f x) = x) {μ ν : Law X} {ε : ℝ} :
    Indist S ε (μ.map f) (ν.map f) ↔ Indist S ε μ ν :=
  ⟨fun h D hD => by simpa only [Law.pr_map, inverse] using h _ (hD.comp_proj hg), fun h _ hD => h _ (hD.comp_proj hf)⟩

end ThreeXors.Paper

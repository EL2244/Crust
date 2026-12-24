import NashFromLpn.Boxes.RootStaysShut
import NashFromLpn.Boxes.RunningTime
import NashFromLpn.Line
import NashFromLpn.Search.Circuits

/-!
# Hard boxes give hard lines

The instance is the walk through the published boxes. If these are ideal, then it is a single line, and its only solution holds
the combination of the root. So a solver would open the root.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NashFromLpn
open Complexity Cryptography PathHiding

/-- What `HardLinesExist` asks at one length. -/
def HardLines (μ : Law MeteredLine) (S : ℕ) (ε : ℝ) : Prop :=
  (μ.pr fun I => ¬I.IsSingleLine) ≤ ε ∧ HardToSolve MeteredLine.IsSolution μ S ε

theorem HardLines.mono {μ : Law MeteredLine} {S S' : ℕ} {ε ε' : ℝ} (h : HardLines μ S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    HardLines μ S' ε' := ⟨h.1.trans hε, h.2.mono hS hε⟩

/-- Averaging over a setup that rarely fails. -/
theorem HardLines.bind {Ω : Type} (ρ : Law Ω) {μ : Ω → Law MeteredLine} {good : Ω → Prop} {S : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε)
    (h : ∀ w, good w → HardLines (μ w) S ε) : HardLines (ρ.bind μ) S (ε + ρ.pr fun w => ¬good w) :=
  ⟨ρ.ex_le_add_pr nonneg (fun w => (μ w).pr_le_one _) fun w hw => (h w (not_not.1 hw)).1,
    fun n A small => ρ.ex_le_add_pr nonneg (fun w => (μ w).pr_le_one _) fun w hw => (h w (not_not.1 hw)).2 n A small⟩

/-- **Hard boxes give hard lines.** If the generator and the encoding run in polynomial time, then the line is drawn in polynomial
time, and a solver has to grow only by a polynomial to open the root. -/
theorem lines_from_boxes {α : Type} {e : α → Tree} {N : α → ℕ} {G : ∀ a, Generator (N a)} {E : ∀ a, BoxEncoding (N a)}
    (hN : PTime e N) (hG : PTime e G) (hE : Encoding.Computed e fun a => (E a).toEncoding) :
    ∃ (lines : α → Law MeteredLine) (B : α → ℕ) (c : ℕ), PSample e lines ∧ PBound e B ∧
      ∀ a S ε, HardBoxes (G a) (E a) ((B a + S) ^ c) ε → HardLines (lines a) S (ε + ε) := by
  obtain ⟨line, root, hline, hroot, single⟩ :=
    exists_line (boxes := fun p : Σ a, Programs (E a) => boxesOf (E p.1) p.2) (by ptime) (ptime_boxesOf hN hE)
  obtain ⟨B, c, hB, guesser⟩ := exists_solver_circuit (e := e) (f := fun a V => line ⟨a, V⟩) (Y := fun I => Str I.n)
    (g := fun a V => root ⟨a, V⟩) (W := fun a => Str (3 * N a)) (by ptime [hE.length]) (by ptime) hline hroot
  refine ⟨fun a => (published (G a) (E a)).map fun V => line ⟨a, V⟩, B, c, (psample_published hN hG hE).map hline, hB, ?_⟩
  rintro a S ε ⟨ideal, shut⟩
  constructor
  · -- Ideal boxes give a single line.
    refine le_add_of_le_of_nonneg (le_trans ?_ ideal) ((Law.pr_nonneg ..).trans ideal)
    exact (published _ _).pr_mono fun V broken ⟨s, holds⟩ => broken (single ⟨a, V⟩ s holds).1
  · -- Take the root's register from the solver's answer. If the boxes are ideal and the answer is right, then it opens the root.
    intro n A small
    obtain ⟨guess, size, reads⟩ := guesser a n S A small
    refine le_trans ?_ (add_le_add ideal (shut guess size))
    refine (published _ _).pr_le_add fun V ⟨x, solves, found⟩ => not_or_of_imp fun ⟨s, holds⟩ => ?_
    have right : guess V = combination s [] := (reads V x found).trans ((single ⟨a, V⟩ s holds).2 x solves)
    rw [holds [] _ (Nat.zero_le _), ite_eq_left right]

end NashFromLpn

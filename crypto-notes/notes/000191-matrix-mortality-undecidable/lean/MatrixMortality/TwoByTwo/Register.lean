import MatrixMortality.TwoByTwo.Walk
import MatrixMortality.TwoByTwo.Ties
import MatrixMortality.Background.Computing

/-!
# An automaton with one rational register (Corollary 5.5)

Each edge `e` is labelled by its affine map `g_e`. The edge `first` starts at a new vertex 0, and `last` ends at a new
vertex 1, so that the paths from 0 to 1 are the complete paths.
-/

namespace MatrixMortality.TwoByTwo.Choices

open Complexity Relation

variable {M : CounterMachine 2} (C : Choices M) {s t : Vertex M} {π : List (Edge (Vertex M) Move)} {N : ℕ}

/-- The coefficients of `g_e`. -/
def coefficients (e : Edge (Vertex M) Move) : ℚ × ℚ := (C.g e 0 0, C.g e 0 1)

/-- The register after a sequence of edges, if it held `x` before. -/
def register (x : ℚ) (π : List (Edge (Vertex M) Move)) : ℚ :=
  π.foldl (fun x e => (C.coefficients e).1 * x + (C.coefficients e).2) x

theorem unwrapped_smul {E : Set (Edge (Vertex M) Move)} (h : IsPath E s π t) (x : ℚ) :
    C.unwrapped s π t • (x : OnePoint ℚ) = C.register x π := by
  induction h generalizing x with
  | nil => simp [unwrapped, register]
  | cons _ _ ih => rw [unwrapped_cons, mul_smul, g, affine_smul]; exact ih _

/-- The automaton. The old vertices have the numbers from 2 on. -/
noncomputable def automaton (N : ℕ) : AffineGraph :=
  (0, C.coefficients (first M N), C.number (initial M) + 2) :: (C.number .Left + 2, C.coefficients (last M N), 1) ::
    (finite_inner M).toFinset.toList.map fun e => (C.number e.src + 2, C.coefficients e, C.number e.dst + 2)

theorem computable_automaton : TuringComputable C.automaton := by
  unfold automaton
  simp only [coefficients, g, val_affine, first, last, μ, height_apply]
  computable

/-- Every run from the vertex 0 follows `first` and inner edges, and then perhaps `last`. -/
theorem exists_path_of_run {z : ℕ × ℚ} (h : TransGen (C.automaton N).Step (0, 0) z) :
    ∃ π t, IsPath (Inner M) (initial M) π t ∧
      (z = (C.number t + 2, C.register 0 (first M N :: π)) ∨ t = .Left ∧ z = (1, C.register 0 (complete N π))) := by
  induction h with
  | @single z step =>
    obtain ⟨a, b, mem, eq⟩ := step
    obtain ⟨label, target⟩ : (a, b) = C.coefficients (first M N) ∧ z.1 = C.number (initial M) + 2 := by
      simpa [automaton] using mem
    exact ⟨[], _, .nil, .inl (Prod.ext target (by simp [register, eq, ← label]))⟩
  | @tail _ z _ step ih =>
    obtain ⟨π, t, path, rfl | ⟨-, rfl⟩⟩ := ih <;> obtain ⟨a, b, mem, eq⟩ := step <;>
      simp [automaton, C.number_injective.eq_iff] at mem
    rcases mem with ⟨rfl, label, target⟩ | ⟨e, he, rfl, label, target⟩
    · exact ⟨π, _, path, .inr ⟨rfl, Prod.ext target (by simp [register, complete, eq, ← label])⟩⟩
    · exact ⟨π ++ [e], _, path.append (.cons he .nil), .inl (Prod.ext target.symm (by simp [register, eq, label]))⟩

theorem run_of_path (h : IsPath (Inner M) s π .Left) (x : ℚ) :
    TransGen (C.automaton N).Step (C.number s + 2, x) (1, C.register x (π ++ [last M N])) := by
  induction π generalizing s x with
  | nil => exact isPath_nil.1 h ▸ .single ⟨_, _, .tail _ (.head _), rfl⟩
  | cons e π ih =>
    obtain ⟨he, rfl, rest⟩ := isPath_cons.1 h
    exact .head ⟨_, _, .tail _ (.tail _ (List.mem_map.2 ⟨e, by simpa, rfl⟩)), rfl⟩ (ih rest _)

/-- The machine halts if and only if some path from the vertex 0 to the vertex 1 sends 0 to 0. -/
theorem halts_iff_run (n : ℕ) : M.Halts n ↔ TransGen (C.automaton (2 ^ n)).Step (0, 0) (1, 0) := by
  have zero_iff {π} (h : IsPath (Inner M) (initial M) π .Left) :
      C.register 0 (complete (2 ^ n) π) = 0 ↔ Balanced (complete (2 ^ n) π) := by
    have path := isPath_complete (Nat.two_pow_pos n) h
    rw [← C.fixes_zero_iff_balanced path, C.unwrapped_smul path, OnePoint.coe_eq_coe]
  rw [halts_iff_balanced]
  constructor
  · rintro ⟨π, path, balanced⟩
    have run : TransGen (C.automaton (2 ^ n)).Step (0, 0) (1, C.register 0 (complete (2 ^ n) π)) :=
      .head ⟨_, _, .head _, rfl⟩ (C.run_of_path path _)
    rwa [(zero_iff path).2 balanced] at run
  · intro run
    obtain ⟨π, t, path, eq | ⟨rfl, eq⟩⟩ := C.exists_path_of_run run
    · simp at eq
    · exact ⟨π, path, (zero_iff path).1 (congrArg Prod.snd eq).symm⟩

end MatrixMortality.TwoByTwo.Choices

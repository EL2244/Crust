import TestableCodes.Construction.Windows
import TestableCodes.Light.Extension

/-!
# Matchings between numbered lists (Section 6.2)

The windows put a list of symbols at every coordinate of a large set `O`, and each window matches up the lists of its
coordinates. Once we have numbered the members of every list, in any way, a matching is a permutation of the numbers.
The proof that there is no twist uses only the properties that this file records, and never mentions codes.
-/

namespace TestableCodes

variable {F S : Type} [Field F] [Group S] {ν : ℕ} {O : Set (G F ν)} {g g' : G F ν}

theorem Adjacent.smul (adjacent : Adjacent g g') (τ : Torus F) : Adjacent (τ • g) (τ • g') := by
  obtain ⟨i, x, rfl⟩ := adjacent
  rw [smul_mul', smul_u]
  exact adjacent_step ..

variable [Fintype F]

/-- A **system of matchings** on a saturated set `O`, on which the torus acts. Think of `S` as the group of permutations
of the numbers. -/
structure Matchings (O : Set (G F ν)) (S : Type) [Group S] where
  nonempty : O.Nonempty
  saturated : Saturated (1 / 300) O
  smul_mem : ∀ (τ : Torus F) {g}, g ∈ O → τ • g ∈ O
  /-- The matching from the list at `a` to the list at `b`. It has a meaning if they lie in a common window. -/
  π : G F ν → G F ν → S
  /-- The matching from the list at `g` to the list at `τ • g` that the symmetry `τ` makes. -/
  sym : Torus F → G F ν → S
  /-- Inside one window, all routes give the same matching. -/
  trans : ∀ {t g a b c}, a ∈ O ∩ window t g → b ∈ O ∩ window t g → c ∈ O ∩ window t g → π b c * π a b = π a c
  /-- The symmetries compose, -/
  sym_mul : ∀ τ τ' {g}, g ∈ O → sym (τ * τ') g = sym τ (τ' • g) * sym τ' g
  /-- and they preserve the matchings. -/
  π_smul : ∀ (τ : Torus F) {t g a b}, a ∈ O ∩ window t g → b ∈ O ∩ window t g →
    π (τ • a) (τ • b) = sym τ b * π a b * (sym τ a)⁻¹

namespace Matchings
variable (M : Matchings O S) {i : ZMod 3} {x : F}

theorem π_self (hg : g ∈ O) : M.π g g = 1 := by
  have mem : g ∈ O ∩ window (.left 0) g := ⟨hg, mem_window_self ..⟩
  simpa using M.trans mem mem mem

theorem sym_one (hg : g ∈ O) : M.sym 1 g = 1 := by
  simpa using M.sym_mul 1 1 hg

theorem π_smul_of_adjacent (τ : Torus F) (hg : g ∈ O) (hg' : g' ∈ O) (adjacent : Adjacent g g') :
    M.π (τ • g) (τ • g') = M.sym τ g' * M.π g g' * (M.sym τ g)⁻¹ := by
  obtain ⟨i, x, rfl⟩ := adjacent
  exact M.π_smul τ ⟨hg, mem_window_self ..⟩ ⟨hg', mul_step_mem_window i i g x⟩

/-- **The square of Figure 3.** A step on the left and a step on the right span a square. It lies in one window, so the
two ways around it give the same matching. -/
theorem square (adjacent : Adjacent g g') (hg : g ∈ O) (hg' : g' ∈ O) (moved : u i x * g ∈ O)
    (moved' : u i x * g' ∈ O) : M.π (u i x * g) (u i x * g') * M.π g (u i x * g) = M.π g' (u i x * g') * M.π g g' := by
  obtain ⟨j, y, rfl⟩ := adjacent
  have start : g ∈ O ∩ window (.square i j) g := ⟨hg, mem_window_self ..⟩
  have finish : _ ∈ O ∩ window (.square i j) g := ⟨moved', square_mem_window ..⟩
  rw [M.trans start ⟨moved, step_mul_mem_window ..⟩ finish, M.trans start ⟨hg', mul_step_mem_window ..⟩ finish]

/-! ## Translates of `O` meet -/

variable [Alphabet F] [NeZero ν]
include M

/-- The set `O` is so large that any four of its images have a common element. -/
theorem exists_mem (e₁ e₂ e₃ : Equiv.Perm (G F ν)) : ∃ g ∈ O, e₁ g ∈ O ∧ e₂ g ∈ O ∧ e₃ g ∈ O := by
  have rare : ∑ k : Fin 4, (unif (G F ν)).pr (fun g => ![1, e₁, e₂, e₃] k g ∉ O) < 1 := by
    simp only [pr_unif_equiv _ (· ∉ O), Fin.sum_univ_four]
    linarith [M.saturated.large M.nonempty]
  obtain ⟨g, all⟩ := Law.exists_forall_not _ rare
  simp only [not_not] at all
  exact ⟨g, all 0, all 1, all 2, all 3⟩

theorem exists_mul_left_mem (h₁ h₂ h₃ : G F ν) : ∃ g ∈ O, h₁ * g ∈ O ∧ h₂ * g ∈ O ∧ h₃ * g ∈ O :=
  M.exists_mem (.mulLeft h₁) (.mulLeft h₂) (.mulLeft h₃)

theorem exists_mul_right_mem (h₁ h₂ : G F ν) : ∃ g ∈ O, g * h₁ ∈ O ∧ g * h₂ ∈ O := by
  obtain ⟨g, hg, first, second, -⟩ := M.exists_mem (.mulRight h₁) (.mulRight h₂) 1
  exact ⟨g, hg, first, second⟩

end Matchings

end TestableCodes

import DepthHierarchy.Definitions.OtherSystems
import DepthHierarchy.Sequents
import Shared.Complexity.Math.ListSum
import Shared.ProofSystems.Frege.SimulatesResolution
/-!
# Every Frege system simulates LK_d with a few more levels (Theorem 16.1, upper bound)

Write each line with 0, ¬ and binary ∨. A fixed list of sound rules then imitates every inference, and a complete system has a
fixed derivation of each of these rules.
-/
namespace DepthHierarchy
open ProofSystems LK

namespace ToFrege
open Frege.Formula (Within)
open Frege.Shoenfield (rule p q r)
variable {V : Type} {d N : ℕ}

local infixr:65 " ⋎ " => Frege.Formula.or
local prefix:max "∼" => Frege.Formula.not

def disjunction : List (Frege.Formula V) → Frege.Formula V
  | [] => .const false
  | A :: L => A ⋎ disjunction L

/-- `write true φ` expresses `φ`, and `write false φ` expresses its negation. -/
def write : Bool → Formula V → Frege.Formula V
  | sign, .lit l => .literal (l.1, l.2 == sign)
  | sign, .or Θ => (if sign then id else .not) (disjunction (Θ.map (write true)))
  | sign, .and Θ => (if sign then .not else id) (disjunction (Θ.map (write false)))

def line (Γ : Line V) : Frege.Formula V := disjunction (Γ.map (write true))

theorem line_cons (φ : Formula V) (Γ) : line (φ :: Γ) = write true φ ⋎ line Γ := rfl

theorem write_neg (φ : Formula V) (sign : Bool) : write sign φ.neg = write (!sign) φ := by
  induction φ using Formula.induction generalizing sign with
  | lit l => cases sign <;> simp [write]
  | or Θ ih => cases sign <;> simp [write, List.map_congr_left (f := write false ∘ Formula.neg) fun θ hθ => ih θ hθ false]
  | and Θ ih => cases sign <;> simp [write, List.map_congr_left (f := write true ∘ Formula.neg) fun θ hθ => ih θ hθ true]

theorem complementary (φ : Formula V) : write false φ = ∼(write true φ) ∨ write true φ = ∼(write false φ) := by
  rcases φ with ⟨v, _ | _⟩ | _ | _ <;> simp [write, Frege.Formula.literal]

theorem disjuncts_line (Γ : Line V) : (line Γ).disjuncts = (Γ.flatMap fun φ => (write true φ).disjuncts) ++ [.const false] := by
  induction Γ with
  | nil => rfl
  | cons φ Γ ih => rw [line_cons, Frege.Formula.disjuncts, ih, List.flatMap_cons, List.append_assoc]

/-! ## Size and depth -/

theorem within_disjunction {sign} {Θ : List (Formula V)} (h : ∀ θ ∈ Θ, (write sign θ).Within fregeBasis (3 * θ.size - 1) d) :
    (disjunction (Θ.map (write sign))).Within fregeBasis (3 * (Θ.map Formula.size).sum + 1) (d + 1) := by
  induction Θ with
  | nil => exact ⟨.head _, le_rfl, Nat.zero_le _⟩
  | cons θ Θ ih =>
    obtain ⟨basis, size, depth⟩ := h θ (.head _)
    obtain ⟨basis', size', depth'⟩ := ih fun θ hθ => h θ (.tail _ hθ)
    refine ⟨⟨by decide, basis, basis'⟩, ?_, Nat.max_le.2 ⟨by split <;> omega, ?_⟩⟩
    · have := θ.size_pos
      simp only [List.map_cons, disjunction, Frege.Formula.size, List.sum_cons]
      omega
    · cases Θ with
      | nil => exact Nat.succ_pos d
      | cons => exact depth'

theorem within_write {φ : Formula V} (h : Depth d φ) (sign) : (write sign φ).Within fregeBasis (3 * φ.size - 1) d := by
  induction h generalizing sign with
  | lit l =>
    rw [write, Formula.size_lit]
    exact ⟨Frege.Formula.over_literal (by decide) _, by cases l.2 == sign <;> simp [Frege.Formula.literal, Frege.Formula.size], by simp⟩
  | or _ ih =>
    have h := within_disjunction fun θ hθ => ih θ hθ true
    rw [write, Formula.size_or]
    cases sign
    exacts [(h.not (by decide)).mono (by omega) le_rfl, h.mono (by omega) le_rfl]
  | and _ ih =>
    have h := within_disjunction fun θ hθ => ih θ hθ false
    rw [write, Formula.size_and]
    cases sign
    exacts [h.mono (by omega) le_rfl, (h.not (by decide)).mono (by omega) le_rfl]

/-- The line belongs to an `LK_d` derivation of size `N`. -/
def Fits (d N : ℕ) (Γ : Line V) : Prop := Line.size Γ ≤ N ∧ ∀ φ ∈ Γ, Depth d φ

theorem Fits.within {Γ : Line V} (h : Fits d N Γ) : (line Γ).Within fregeBasis (3 * N) (d + 1) :=
  (within_disjunction fun φ hφ => within_write (h.2 φ hφ) true).mono (by have := h.1; rw [Line.size] at this; omega) le_rfl

/-! ## The inferences -/

open Frege Frege.Formula in
/-- Rules for cut, for the logical axiom, and for building a conjunction one member at a time. -/
def sequentRules : Frege.System :=
  [rule [p ⋎ q, ∼p ⋎ q] q, rule [] (p ⋎ ∼p ⋎ q), rule [] (∼(.const false) ⋎ p), rule [∼p ⋎ r, ∼q ⋎ r] (∼(p ⋎ q) ⋎ r),
    rule [p ⋎ r, ∼q ⋎ r] (∼(∼p ⋎ q) ⋎ r)]

def rules : Frege.System := sequentRules ++ Frege.disjunctionRules

/-- The rules derive `A` from `given` in `n` lines, which are not much larger or deeper than those of the sequent calculus. -/
abbrev Derives (d N : ℕ) (given : List (Frege.Formula V)) (A : Frege.Formula V) (n : ℕ) : Prop :=
  rules.Derives (Within fregeBasis (2 * (3 * N) + 2) (d + 1 + 1)) given A n

theorem Fits.use {Γ : Line V} (h : Fits d N Γ) (i : Fin 5) (A B C : Frege.Formula V)
    (e : line Γ = (sequentRules.get i).conclusion.subst ([A, B].getD · C)) :
    Derives d N ((sequentRules.get i).premises.map (.subst ([A, B].getD · C))) (line Γ) 1 := by
  have fits : (line Γ).Within fregeBasis (2 * (3 * N) + 2) (d + 1 + 1) := h.within.mono (by omega) (by omega)
  rw [e] at fits ⊢
  exact .rule _ _ (List.mem_append_left _ (List.get_mem ..)) fits

theorem Fits.rearrange {Γ : Line V} (h : Fits d N Γ) {A : Frege.Formula V} (hA : A.Within fregeBasis (3 * N) (d + 1))
    (sub : A.disjuncts ⊆ .const false :: (line Γ).disjuncts) : Derives d N [A] (line Γ) (3 * N * (3 * N) + 1) :=
  (Frege.disjunctionRules.rearrange (by decide) (by decide) hA h.within sub).more_rules (List.subset_append_right _ _)

theorem and_rule {Θ Γ : Line V} (h : Fits d N (.and Θ :: Γ)) :
    Derives d N ((Θ.map (· :: Γ)).map line) (line (.and Θ :: Γ)) (Θ.length + 1) := by
  induction Θ with
  | nil => exact h.use 2 (line Γ) (line Γ) (line Γ) (by rw [line_cons, write]; rfl)
  | cons θ Θ ih =>
    have shorter : Fits d N (.and Θ :: Γ) := by
      obtain ⟨deep, rest⟩ := List.forall_mem_cons.1 h.2
      refine ⟨le_trans (by simp) h.1, List.forall_mem_cons.2 ⟨?_, rest⟩⟩
      cases deep with | and all => exact .and fun θ hθ => all θ (.tail _ hθ)
    have last : Derives d N [line (θ :: Γ), line (.and Θ :: Γ)] (line (.and (θ :: Θ) :: Γ)) 1 := by
      rw [line_cons θ, line_cons (.and Θ), write]
      rcases complementary θ with e | e
      · exact h.use 4 (write true θ) (disjunction (Θ.map (write false))) (line Γ) (by rw [line_cons, write, List.map_cons, e]; rfl)
      · rw [e]
        exact h.use 3 (write false θ) (disjunction (Θ.map (write false))) (line Γ) (by rw [line_cons, write]; rfl)
    exact ((Frege.System.Derives.mem (n := 0) (.head _)).trans₂ ((ih shorter).weaken (List.subset_cons_self _ _)) last).le (by simp)

theorem imitate {Φ : CNF V} {premises Γ} (step : Infers Φ premises Γ) (h : Fits d N Γ) (fits : ∀ Δ ∈ premises, Fits d N Δ) :
    Derives d N (premises.map line) (line Γ) (3 * N * (3 * N) + 1) ∨ ∃ A, (∃ C ∈ Φ, A.IsClause C) ∧
      Within fregeBasis (2 * (3 * N) + 2) (d + 1 + 1) A ∧ Derives d N [A] (line Γ) (3 * N * (3 * N) + 1) := by
  cases step with
  | @clause C hC =>
    have short := (Line.length_lt_size _).trans_le h.1
    rw [List.length_map] at short
    have within : (Frege.Formula.ofClause C).Within fregeBasis (3 * N) (d + 1) :=
      (Frege.Formula.within_ofClause (by decide) (by decide) (by decide) (le_refl C.length)).mono (by omega) (by omega)
    refine .inr ⟨_, ⟨C, hC, Frege.Formula.isClause_ofClause C⟩, within.mono (by omega) (by omega),
      h.rearrange within (Frege.Formula.disjuncts_ofClause_subset fun l hl => ?_)⟩
    rw [disjuncts_line]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hl, by simp [write]⟩)
  | excludedMiddle y =>
    exact .inl ((h.use 1 (.var y) (.const false) (.const false) (by rw [line_cons, line_cons, write, write]; rfl)).le (by omega))
  | weaken sub =>
    refine .inl (h.rearrange (fits _ (.head _)).within fun A => ?_)
    simp only [disjuncts_line, List.mem_append, List.mem_flatMap, List.mem_cons]
    exact fun hA => .inr (hA.imp_left (Exists.imp fun φ hφ => ⟨sub hφ.1, hφ.2⟩))
  | cut φ =>
    refine .inl (Frege.System.Derives.le (m := 1) ?_ (by omega))
    simp only [List.map_cons, List.map_nil, line_cons, write_neg, Bool.not_true]
    rcases complementary φ with e | e <;> rw [e]
    · exact h.use 0 (write true φ) (line Γ) (line Γ) rfl
    · exact (show Derives d N [write false φ ⋎ line Γ, ∼(write false φ) ⋎ line Γ] _ _ from
        h.use 0 (write false φ) (line Γ) (line Γ) rfl).weaken (by simp)
  | @or θ Θ Γ hθ =>
    refine .inl (h.rearrange (fits _ (.head _)).within fun A hA => .tail _ ?_)
    refine List.mem_append.2 ((List.mem_append.1 hA).imp_left fun hA => ?_)
    rw [show write true (.or Θ) = line Θ by rw [write]; rfl, disjuncts_line]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨θ, hθ, hA⟩)
  | and Θ Γ =>
    refine .inl ((and_rule h).le ?_)
    have h₁ := Line.length_lt_size Θ
    have h₂ := h.1
    have := Nat.le_mul_self (3 * N)
    rw [Line.size] at h₁
    rw [Line.size_cons, Formula.size_and] at h₂
    omega

end ToFrege

open ToFrege in
theorem frege_simulates {F : Frege.System} (hF : F.Complete fregeBasis) :
    ∃ c : ℕ, ∀ (d : ℕ) (Φ : CNF ℕ) lines, LK.Refutation (Depth d) Φ lines →
      ∃ lines', FregeRefutation F (d + c) Φ lines' ∧ Frege.proofSize lines' ≤ (LK.size lines + 1) ^ c := by
  obtain ⟨c, simulates⟩ := hF.simulates rules (List.forall_mem_append.2
    ⟨by simp [sequentRules, Frege.Shoenfield.rule, Frege.Formula.Over, fregeBasis],
      Frege.disjunctionRules.over (by decide) (by decide) (by decide)⟩)
  refine ⟨54 * c * c + 4 + c, fun d Φ lines R => ?_⟩
  have few := length_le_size lines
  have pos := List.length_pos_of_mem R.empty
  have fits : ∀ Γ ∈ lines, Fits d (LK.size lines) Γ := fun Γ hΓ => ⟨size_le_of_mem hΓ, R.allowed Γ hΓ⟩
  generalize LK.size lines = N at few fits ⊢
  obtain ⟨middle, derivation, sub, short, within⟩ := Frege.System.translate (F := rules) (H := fun A => ∃ C ∈ Φ, A.IsClause C)
    R.derivation line fun premises Γ step sub => imitate step (fits Γ (sub (.head _))) fun Δ hΔ => fits Δ (sub (.tail _ hΔ))
  obtain ⟨result, derivation, sub', short', within⟩ := simulates derivation within
  refine ⟨result, ⟨⟨derivation, sub' (sub (List.mem_map_of_mem (f := line) R.empty))⟩, fun A hA => (within A hA).over,
    fun A hA => (within A hA).depth_le.trans (by omega)⟩, ?_⟩
  calc Frege.proofSize result ≤ result.length * (c * (2 * (3 * N) + 2)) :=
      Complexity.sum_map_le_length_mul fun A hA => (within A hA).size_le
    _ ≤ c * (9 * (N + 1) ^ 2 * (N + 1)) * (c * (6 * (N + 1))) :=
      Nat.mul_le_mul (short'.trans (Nat.mul_le_mul_left c (short.trans (Nat.mul_le_mul (by nlinarith) (by omega)))))
        (Nat.mul_le_mul_left c (by omega))
    _ = 54 * c * c * (N + 1) ^ 4 := by ring
    _ ≤ (N + 1) ^ (54 * c * c) * (N + 1) ^ 4 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
    _ ≤ (N + 1) ^ (54 * c * c + 4 + c) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

end DepthHierarchy

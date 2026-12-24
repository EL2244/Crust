import NoisyXor.Notions
import LpnObfuscation.General.Translate
import ThreeXors.Paper.Translation.Assumptions
import ThreeXors.Statements.PostQuantumInFull
import Shared.Quantum.Circuits.Attackers
import Shared.Probability.Sampling

/-! # Our hint problem is that of Three XORs

The proof of Three XORs writes an instance as one string of bits, and takes a solver to be a uniform member of a family of
circuits. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Bridges
open ThreeXors.Paper (Description hintString ofHintString selects_hintString)
open ThreeXors.PostQuantum (hasCircuit_unit_iff_hasCircWith)

variable {G : GateSet} {n s Z : ℕ}

/-- The positions of the bits of an instance. -/
abbrev HintBit (n s : ℕ) : Type := Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × F2 × Fin n

variable [NeZero n]

theorem nth_zero (x : Str n) : ThreeXors.nth x 0 = x 0 := dite_eq_left (NeZero.pos n)

theorem hintSolved_iff : ExtraGates.HintSolved G n s Z ↔
    ∃ (r : ℕ) (A : Fin (r + 1) → Description n s (n * n) × (Fin n → F2 → Str n) → F2), (∀ ω, HasCircWith G (A ω) Z) ∧
      ∀ g x, 1 / 2 + 1 / (Z : ℝ) ≤ (unif _).ex fun ω => (hints g x).pr fun Y => A ω (g, Y) = x 0 := by
  have success {r : ℕ} (S : Fin (r + 1) → (HintBit n s → F2) → F2) (g : Description n s (n * n)) (x : Str n) :
      1 / 2 + 1 / (Z : ℚ) ≤ ThreeXors.prob (ThreeXors.pairs (List.finRange (r + 1))
        (ThreeXors.tuples (ThreeXors.tuples (ThreeXors.bits n) 2) n))
        (fun p => S p.1 (ThreeXors.InFull.hintInstance g.flatten x p.2) = ThreeXors.nth x 0) ↔
      1 / 2 + 1 / (Z : ℝ) ≤ (unif _).ex fun ω => (hints g x).pr fun Y => S ω (hintString (g, Y)) = x 0 := by
    have coins : Describes _ (unif (Fin (r + 1) × (Fin n → F2 → Str n))) :=
      (describes_finRange (r + 1)).pairs_unif (((describes_bits n).tuples_unif 2).tuples_unif n)
    refine (Rat.cast_le (K := ℝ)).symm.trans (iff_of_eq (congrArg₂ _ (by push_cast; rfl) ((coins.prob_eq _).trans ?_)))
    refine (pr_unif_prod (Ξ := Fin (r + 1)) (Ω := Fin n → F2 → Str n) _).trans (Law.ex_congr _ fun ω => ?_)
    refine Eq.trans ?_ (pr_law _ _).symm
    exact Law.pr_congr _ fun z =>
      iff_of_eq (congrArg₂ (@Eq F2) (congrArg (S ω) (ThreeXors.Paper.hintString_hintInstance g x z).symm) (nth_zero x))
  constructor
  · rintro ⟨r, S, small, wins⟩
    exact ⟨r, fun ω p => S ω (hintString p) (),
      fun ω => ((hasCircuit_unit_iff_hasCircWith (ι := HintBit n s) fun y => S ω y ()).1 (small ω)).comp_proj
        selects_hintString.isProj,
      fun g x => (success (fun ω y => S ω y ()) g x).1 (wins g.flatten x)⟩
  · rintro ⟨r, A, small, wins⟩
    let S (ω : Fin (r + 1)) (y : HintBit n s → F2) : F2 := A ω (ofHintString y)
    refine ⟨r, fun ω y _ => S ω y,
      fun ω => (hasCircuit_unit_iff_hasCircWith (S ω)).2 ((small ω).comp_proj ThreeXors.Paper.isProj_ofHintString),
      fun code x => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g : Description n s (n * n), g.flatten = code := ⟨_, Description.flatten_ofString code⟩
    exact (success S g x).2 (by simpa only [S, ThreeXors.Paper.ofHintString_hintString] using wins g x)

theorem success_of_random_circuit (C : Law (Description n s (n * n) × (Fin n → F2 → Str n) → F2))
    (g : Description n s (n * n)) (x : Str n) :
    ((hints g x).ex fun Y => (C.map (· (g, Y))).pr (· = x 0)) = C.ex fun f => (hints g x).pr fun Y => f (g, Y) = x 0 := by
  simp only [Law.pr_eq, Law.ex_map]
  rw [Law.ex_comm]

theorem solveHints_of_hintSolved (h : ExtraGates.HintSolved noGates n s Z) : Attackers.classical.SolveHints n s Z := by
  obtain ⟨r, A, small, wins⟩ := hintSolved_iff.1 h
  refine ⟨fun p => (law A).map (· p), ⟨law A, fun f hf => ?_, fun _ => rfl⟩, fun g x => ?_⟩
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 hf
    exact hasCircWith_noGates.1 (small ω)
  · rw [success_of_random_circuit, ex_law]
    exact wins g x

/-- A random circuit is as close as we like to a uniform member of a family. -/
theorem hintSolved_of_solveHints (pos : 0 < Z) (h : Attackers.classical.SolveHints n s Z) :
    ExtraGates.HintSolved noGates n s (Z * 2) := by
  obtain ⟨A, ⟨C, small, eq⟩, wins⟩ := h
  obtain ⟨family, inside, close⟩ := C.exists_law_close (Fin (C.support.card * (Z * 2) + 1))
  replace close := close.mono (δ := 1 / (Z * 2)) (by
    rw [Fintype.card_fin]
    generalize C.support.card = c
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.succ_pos _)) (mul_pos (Nat.cast_pos.2 pos) two_pos)]
    push_cast
    linarith)
  refine hintSolved_iff.2 ⟨_, family, fun ω => ((small _ (inside ω)).mono (by omega)).with, fun g x => ?_⟩
  have near := abs_le.1 (close.abs_ex_sub_le (φ := fun f => (hints g x).pr fun Y => f (g, Y) = x 0)
    (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _)
  have wins := wins g x
  simp only [eq, success_of_random_circuit] at wins
  rw [ex_law] at near
  push_cast
  linarith [near.1, show 1 / (Z : ℝ) = 2 * (1 / (Z * 2)) by field_simp]

theorem solveHints_of_hintHasSolver {gates : Set Shared.Quantum.QGate} (finite : Shared.Quantum.IsGateSet gates)
    {advice : Shared.Quantum.Advice} (pos : 0 < Z) (h : ThreeXors.PostQuantum.HintHasSolver gates advice n s Z) :
    (Attackers.quantum gates finite advice).SolveHints n s Z := by
  obtain ⟨A, small, wins⟩ := h
  obtain ⟨source, distinct, copies⟩ := selects_hintString (n := n) (s := s)
  exact ⟨fun p => A (hintString p), small.restrict _ source distinct copies,
    fun g x => ThreeXors.Paper.le_success pos le_rfl g x (wins g.flatten x)⟩

end NoisyXor

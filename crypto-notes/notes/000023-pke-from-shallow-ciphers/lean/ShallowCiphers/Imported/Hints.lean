import ShallowCiphers.Background.Basic
import ShallowCiphers.Definitions.UniversalHints
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Sampling
import BlockCiphers.Standard.Translation.Foundations
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.Definitions.GeneralTheorem
import ThreeXors.IndependentFactors.ShallowCircuit.LabelsOfSmallDepth
import ThreeXors.Paper.Translation.Assumptions
import ThreeXors.Paper.Translation.GateLists
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem

/-! # The hint problem in *Three XORs*

There a solver is a uniform member of a finite family of circuits, where ours has any distribution. Such a solver is one of
ours. Conversely, rounding the probabilities of ours loses as little of its advantage as one likes.

We also take the two facts that we need about descriptions of circuits from that paper. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography
open BlockCiphers.Standard (SameBits hasCirc_iff pr_unif_eq_pr)
open ThreeXors.Paper (Description hintString ofHintString)

/-! ## Uniform coins -/

/-- Every distribution is nearly that of a function of uniform coins. -/
theorem exists_uniform_coins {α : Type} (D : Law α) {ε : ℝ} (pos : 0 < ε) :
    ∃ (r : ℕ) (X : Fin (r + 1) → α), (∀ ω, X ω ∈ D.support) ∧ Close ε (law X) D := by
  obtain ⟨r, large⟩ := exists_nat_gt (D.support.card / ε)
  obtain ⟨X, drawn, close⟩ := D.exists_law_close (Fin (r + 1))
  refine ⟨r, X, drawn, close.mono ?_⟩
  rw [Fintype.card_fin, div_le_comm₀ (by positivity) pos]
  exact large.le.trans (Nat.cast_le.2 r.le_succ)

theorem HintSolved.of_uniform_coins {R I P : Type} [Bits R] [Pke.Bits R] [SameBits R] [Finite I] [Bits P] [Pke.Bits P]
    [SameBits P] [Finite P] [Nonempty P] {ψ : R × (I → F2) → I → P} {q : I} {Z : ℕ} {η : ℝ}
    (solved : Pke.Keys.Solved ψ q Z η) : HintSolved ψ q Z η := by
  obtain ⟨Ω, _, _, A, size, finds⟩ := solved
  refine ⟨law A, by simpa using fun ω => hasCirc_iff.1 (size ω), fun p => (finds p.1 p.2).trans_eq ?_⟩
  rw [pr_unif_eq_pr, pr_unif_prod]
  rfl

/-! ## Descriptions of circuits -/

/-- Every circuit has a description. -/
theorem exists_circuit_description {n s m : ℕ} (pos : 0 < n) {f : Str n → Str m} (size : HasCirc f s) :
    ∃ g : Description n s m, g.run = f :=
  let ⟨C, computes⟩ := hasCirc_iff_run.1 size
  ⟨_, (ThreeXors.Paper.run_describe pos C).trans computes⟩

/-- A description is evaluated with 16 gates for each pair of wires. -/
theorem hasCirc_run_description {n s m : ℕ} :
    HasCirc (fun p : Description n s m × Str n => p.1.run p.2) ((n + s + m) ^ 2 * 16) :=
  ((hasCirc_iff.1 (Pke.Kdm.hasCirc_run (n := n) (s := s) (m := m))).comp_proj
    ((Description.isProj_flatten.comp IsProj.id.fst).prodMk IsProj.id.snd)).congr fun p => funext fun o =>
      (p.1.wire_flatten p.2 (o.natAdd (n + s))).symm.trans (ThreeXors.Bridge.wire_eq p.1.flatten p.2 _).symm

/-! ## The universal problem

In `Generic.HintIsHard`, an instance is written as one string. -/

open ThreeXors (prob pairs tuples nth) in
open Bridges in
private theorem success_on_strings {n r : ℕ} [NeZero n] (A : Fin (r + 1) → ThreeXors.InFull.HintInstance n (n ^ 3) → F2)
    (g : Description n (n ^ 3) (n * n)) (x : Str n) :
    (prob (pairs (List.finRange (r + 1)) (tuples (tuples (ThreeXors.bits n) 2) n)) fun (ω, z) =>
      A ω (ThreeXors.InFull.hintInstance (n := n) (s := n ^ 3) g.flatten x z) = nth (k := n) x 0 : ℚ) =
      (unif (Fin (r + 1))).ex fun ω => (planted (universalMap n (g, x)) x).pr fun Y => A ω (hintString (g, Y)) = x 0 := by
  refine (((describes_finRange (r + 1)).pairs (((describes_bits n).tuples_unif 2).tuples_unif n)).prob_eq _).trans <|
    (Law.pr_prod ..).trans <| Law.ex_congr _ fun ω => Law.pr_congr (unif (Fin n → F2 → Str n)) fun z =>
      iff_of_eq (congrArg₂ (A ω · = ·) ?_ (dite_eq_left (NeZero.pos n)))
  refine (ThreeXors.Paper.hintString_hintInstance g x z).symm.trans (congrArg (fun Y => hintString (g, Y)) ?_)
  exact funext₃ fun q b j => (apply_ite (fun label : Str n => label j) (b = x q) (universalMap n (g, x) q) (z q b)).symm

variable {u L : ℕ}

/-- Our notion gives the hypothesis (Hint) of *Three XORs*. -/
theorem HintProblemIsHardAt.on_strings (hard : HintProblemIsHardAt u L) : Generic.HintIsHard u L := by
  rintro ⟨r, A, size, finds⟩
  refine hard ⟨law fun ω y => A ω (hintString y) (), fun _ drawn => ?_, fun (g, x) => ?_⟩
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 drawn
    exact ((Bridges.hasCircuit_unit_iff fun y => A ω y ()).1 (size ω)).comp_proj ThreeXors.Paper.selects_hintString.isProj
  · have success := ((Rat.cast_le (K := ℝ)).2 (finds g.flatten x)).trans_eq (success_on_strings (A · · ()) g x)
    exact le_of_eq_of_le (by push_cast; rfl) success

/-- The converse costs one level. -/
theorem HintProblemIsHardAt.of_strings (hard : Generic.HintIsHard u (L + 1)) : HintProblemIsHardAt u L := by
  rintro ⟨solver, size, finds⟩
  obtain ⟨r, A, drawn, close⟩ := exists_uniform_coins solver (ε := 1 / 2 ^ (L + 1)) (by positivity)
  refine hard ⟨r, fun ω y _ => A ω (ofHintString y), fun ω => (Bridges.hasCircuit_unit_iff _).2 <|
    ((size _ (drawn ω)).comp_proj ThreeXors.Paper.isProj_ofHintString).mono (Nat.pow_le_pow_right two_pos L.le_succ),
    fun (y : Str _) (x : Str _) => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : Description _ _ _, g.flatten = y := ⟨_, Description.flatten_ofString y⟩
  refine (Rat.cast_le (K := ℝ)).1 (le_of_le_of_eq ?_ (success_on_strings (fun ω y => A ω (ofHintString y)) g x).symm)
  have rounding := (abs_le.1 (close.abs_ex_sub_le
    (φ := fun A => (planted (universalMap _ (g, x)) x).pr fun Y => A (g, Y) = x 0)
    (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..)).1
  have success := finds (g, x)
  have halves : (1 : ℝ) / 2 ^ L = 2 * (1 / 2 ^ (L + 1)) := by ring
  simp only [ThreeXors.Paper.ofHintString_hintString, ex_law, Law.pr_map] at rounding success ⊢
  push_cast
  linarith

end ShallowCiphers

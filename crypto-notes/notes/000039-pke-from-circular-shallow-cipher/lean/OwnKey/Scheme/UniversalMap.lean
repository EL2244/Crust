import BlockCiphers.Definitions.Scheme
import Bridges.ThreeXors.Circuits
import OwnKey.Scheme.Descriptions
import OwnKey.Scheme.Requirements
import Shared.Cryptography.Levels
import Shared.Probability.Triangular

/-! # A solver for the universal map solves every map with a parameter

The solver in the companion paper (note 000023) is given the description of a map with exactly L hidden bits, and it finds the first
of them. To use it on another map, we renumber the hidden bits so that the wanted one comes first, fill them up with
zeros, and describe the result. None of this takes any gates. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter Function Bridges

variable {R I J : Type} [Bits R] [Finite I] [Finite J] {L s Z Z' : ℕ}

/-! ## Instances -/

/-- One may also draw both strings of each hidden bit, and then overwrite the selected one. -/
theorem hintInstance_eq_overwrite (φ : (I → F2) → I → Str L) (hidden : I → F2) :
    hintInstance φ hidden = law fun (Y : I → F2 → Str L) q b j => if b = hidden q then φ hidden q j else Y q b j := by
  rw [hintInstance, ← law_comp (law_pi_unif fun q => law_apply (K := fun _ : F2 => Str L) (hidden q + 1))]
  refine law_congr fun Y => funext₃ fun q b j => ?_
  split_ifs with selected
  · rfl
  · exact congrArg (Y q · j) (F2.add_one_eq_of_ne selected)

/-- Add further hidden bits that are zero and whose selected strings are zero. Then their part of the instance can be
drawn independently of the rest. -/
theorem hintInstance_extend {e : I → J} (distinct : Injective e) (φ : (I → F2) → I → Str L) (hidden : I → F2) :
    hintInstance (fun x => extend e (φ fun q => x (e q)) 0) (extend e hidden 0) =
      (hintInstance (I := J) 0 0).bind fun Y₀ => (hintInstance φ hidden).map fun Y => extend e Y Y₀ := by
  simp only [hintInstance, law_bind, law_map]
  refine ((isPart_extend distinct).law_eq _).trans (Law.bind_congr _ fun _ => law_congr fun _ => funext fun a => ?_)
  by_cases used : ∃ q, e q = a
  · obtain ⟨q, rfl⟩ := used
    simp only [distinct.extend_apply]
  · simp only [extend_apply' _ _ _ used]
    rfl

/-! ## Solvers -/

theorem HasSolver.mono {φ : R → (I → F2) → I → Str L} (h : HasSolver φ Z) (pos : 0 < Z) (le : Z ≤ Z') :
    HasSolver φ Z' := fun q =>
  let ⟨solver, small, finds⟩ := h q
  ⟨solver, fun A possible => (small A possible).mono le,
    fun ρ hidden => le_trans (by linarith [one_div_natCast_le pos le]) (finds ρ hidden)⟩

/-- The solver of the companion paper, in our notation. -/
theorem exists_universal_solver (pos : 0 < L) (h : ThreeXors.HintSolved L s Z) :
    ∃ solver : Law (Description L s × (Fin L → F2 → Str L) → F2), (∀ A ∈ solver.support, HasCirc A Z) ∧ ∀ c x,
      1 / 2 + 1 / Z ≤ solver.ex fun A => (hintInstance (universalMap s c) x).pr fun Y => A (c, Y) = x ⟨0, pos⟩ := by
  obtain ⟨r, S, small, finds⟩ := h
  let A (ω : Fin (r + 1)) (y : Fin (4 * (L + s + L * L) ^ 2) ⊕ Fin L × F2 × Fin L → F2) : F2 := S ω y ()
  refine ⟨law fun ω p => A ω (Sum.elim p.1 fun i => p.2 i.1 i.2.1 i.2.2), fun _ possible => ?_, fun c x => ?_⟩
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 possible
    exact ((hasCircuit_unit_iff (A ω)).1 (small ω)).comp_proj (.sumElim IsProj.id.fst (by fun_prop))
  have coins : Describes _ (unif (Fin (r + 1) × (Fin L → F2 → Str L))) :=
    (describes_finRange (r + 1)).pairs_unif (((describes_bits L).tuples_unif 2).tuples_unif L)
  refine le_trans (by simp) (((Rat.cast_le (K := ℝ)).2 (finds c x)).trans_eq ((coins.prob_eq _).trans ?_))
  rw [hintInstance_eq_overwrite]
  refine (pr_unif_prod (Ξ := Fin (r + 1)) (Ω := Fin L → F2 → Str L) _).trans <|
    Law.ex_congr (unif (Fin (r + 1))) fun ω => Law.pr_congr (unif (Fin L → F2 → Str L)) fun Y => ?_
  exact iff_of_eq (congrArg₂ (@Eq F2) rfl (dite_eq_left pos))

/-- If the universal map has a solver, then every map with a parameter has one of the same size. -/
theorem hintProblemIsSolved_of_universal (h : ThreeXors.HintSolved L (L ^ 3) Z) : HintProblemIsSolved L Z := by
  classical
  intro R I _ _ φ T few size fits q
  have pos : 0 < L := (Fintype.card_pos_iff.2 ⟨q⟩).trans_le few
  obtain ⟨solver, small, finds⟩ := exists_universal_solver pos h
  obtain ⟨e, first⟩ : ∃ e : I ↪ Fin L, e q = ⟨0, pos⟩ :=
    let ⟨e⟩ := Embedding.nonempty_of_card_le (few.trans (Fintype.card_fin L).ge)
    ⟨e.setValue q ⟨0, pos⟩, e.setValue_eq ..⟩
  obtain ⟨c, free, describes⟩ := exists_description (φ := fun ρ x => extend e (φ ρ fun q => x (e q)) 0) pos
    ((IsProj.extend e .id (.const 0)).comp_circ
      (size.comp_proj (f := fun p : R × Str L => (p.1, fun q => p.2 (e q))) (by fun_prop))) fits
  refine ⟨solver.bind fun A => (hintInstance (I := Fin L) 0 0).map fun Y₀ p => A (c p.1, extend e p.2 Y₀), ?_, ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro _ ⟨A, possible, Y₀, -, rfl⟩
    exact (small A possible).comp_proj ((free.comp IsProj.id.fst).prodMk (.extend e IsProj.id.snd (.const Y₀)))
  · intro ρ hidden
    have success := finds (c ρ) (extend e hidden 0)
    rwa [describes, hintInstance_extend e.injective, ← first, e.injective.extend_apply] at success

/-- So if our hint problem is hard, then that of the companion paper is hard at every exponent g/h. -/
theorem HintProblemIsHard.universal (hard : HintProblemIsHard) (g : ℕ) {h : ℕ} (pos : 0 < h) :
    ThreeXors.HintsHard g h := by
  refine eventually_atTop.1 ((hard g).mono fun L unsolved k small solved => unsolved ?_)
  intro R I _ _ φ T few size fits
  exact (hintProblemIsSolved_of_universal solved R I φ T few size fits).mono k.two_pow_pos
    (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow pos.ne' k).trans small))

end OwnKey

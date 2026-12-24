import LpnObfuscation.General.Translate
import Shared.Complexity.Bits.Renaming

/-! # Generalized hint problems on strings -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Bridges
open ThreeXors.PostQuantum (hasCircuit_unit_iff_hasCircWith)

variable {G : GateSet} {R : Type} [Bits R] {p v M L T : ℕ}

/-- One may as well draw both labels of every bit, and then overwrite the selected ones. -/
theorem planted_eq_overwrite {V P : Type} [Finite V] [Finite P] [Nonempty P] (c : V → F2) (ℓ : V → P) :
    planted c ℓ = law fun (Y : V → F2 → P) v b => if b = c v then ℓ v else Y v b := by
  have others : (law fun (Y : V → F2 → P) v => Y v (c v + 1)) = unif _ := by
    rw [law_pi_eq_pi fun v (y : F2 → P) => y (c v + 1), unif_pi]
    exact congrArg Law.pi (funext fun v => by rw [law, unif_pi, Law.pi_map_apply])
  rw [planted, ← law_comp others]
  refine law_congr fun Y => funext₂ fun v b => ?_
  split_ifs with h
  exacts [rfl, congrArg (Y v) (F2.add_one_eq_of_ne h)]

/-- The map `φ`, with its parameter, its hidden bits and its labels written as strings. -/
def onStrings (φ : R × Str (v + 1) → Fin (v + 1) → Str M) (e : R ≃ Str p) (x : Fin p ⊕ Fin (v + 1) → F2)
    (i : Fin (v + 1) × Fin M) : F2 :=
  φ (e.symm fun k => x (.inl k), fun a => x (.inr a)) i.1 i.2

variable {φ : R × Str (v + 1) → Fin (v + 1) → Str M} {e : R ≃ Str p}

theorem hasCirc_onStrings (h : HasCirc φ T) (he : IsRenaming e) : HasCirc (onStrings φ e) T :=
  have flat : IsProj fun (y : Fin (v + 1) → Str M) (i : Fin (v + 1) × Fin M) => y i.1 i.2 := by fun_prop
  flat.comp_circ (h.comp_proj ((he.proj_symm.comp (by fun_prop)).prodMk (by fun_prop)))

theorem HintSolved.of_onStrings (he : IsRenaming e)
    (h : Quoted.PlantedSolved G (p := p) (v := v) (M := M) (onStrings φ e) (2 ^ L)) : HintSolved G φ 0 L := by
  obtain ⟨r, S, small, wins⟩ := h
  let write (x : R × (Fin (v + 1) → F2 → Str M)) : Fin p ⊕ Fin (v + 1) × F2 × Fin M → F2 :=
    Sum.elim (e x.1) fun i => x.2 i.1 i.2.1 i.2.2
  have wires : IsProj write := .sumElim (he.proj.comp IsProj.id.fst) (by fun_prop)
  refine ⟨law fun ω x => (S ω (write x) () : F2), fun A hA => ?_, fun ρ c => ?_⟩
  · obtain ⟨ω, rfl⟩ := mem_support_law.1 hA
    exact ((hasCircuit_unit_iff_hasCircWith (ι := Fin p ⊕ Fin (v + 1) × F2 × Fin M) fun y => S ω y ()).1 (small ω)).comp_proj wires
  have coins : Describes _ (unif (Fin (r + 1) × (Fin (v + 1) → F2 → Str M))) :=
    (describes_finRange (r + 1)).pairs_unif (((describes_bits M).tuples_unif 2).tuples_unif (v + 1))
  rw [planted_eq_overwrite]
  have wins := ((Rat.cast_le (K := ℝ)).2 (wins (e ρ) c)).trans_eq (coins.prob_eq _)
  refine (le_of_eq (by push_cast; rfl)).trans (wins.trans_eq ?_)
  refine (pr_unif_prod _).trans (Law.ex_congr (unif (Fin (r + 1))) fun ω =>
    Law.pr_congr (unif (Fin (v + 1) → F2 → Str M)) fun Y => iff_of_eq ?_)
  refine congrArg (fun y => @Eq F2 (S ω (Sum.elim (e ρ) y) ()) (c 0)) (funext fun ⟨a, (b : F2), j⟩ => ?_)
  have label : onStrings φ e (Sum.elim (e ρ) c) (a, j) = φ (ρ, c) a j := by simp [onStrings]
  by_cases selected : b = c a
  · exact (ite_eq_left selected).trans (label.trans (congrFun (ite_eq_left selected).symm j))
  · exact (ite_eq_right selected).trans (congrFun (ite_eq_right (t := φ (ρ, c) a) (e := Y a b) selected).symm j)

end LpnObfuscation

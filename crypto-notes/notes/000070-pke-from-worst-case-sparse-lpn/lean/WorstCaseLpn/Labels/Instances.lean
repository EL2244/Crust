import WorstCaseLpn.Background.Reductions
import WorstCaseLpn.Definitions.Labels
import Shared.Complexity.Circuit.OnBits

/-! # Two facts about instances -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

variable {R V Y : Type}

/-- If the active and the inactive labels have the same law, then their order says nothing about the key. -/
theorem labels_iid [Finite V] (π : Law Y) (c : V → F2) :
    ((π.iid V).bind fun active => (π.iid V).map (labels c active)) = (π.iid F2).iid V := by
  have one (c : F2) : π.iid F2 = (π.prod π).map fun w b => if b = c then w.1 else w.2 := by
    refine Law.eq_map_of_mass_equiv (α := Y × Y) ⟨fun w b => if b = c then w.1 else w.2, fun f => (f c, f (c + 1)),
      fun w => by simp, fun f => funext fun b => ?_⟩ fun w => ?_
    · by_cases same : b = c
      exacts [by simp [same], by simp [same, F2.add_one_eq_of_ne same]]
    · rw [Law.mass_pi, Law.mass_prod, show (univ : Finset F2) = {c, c + 1} by revert c; decide, prod_pair (by simp)]
      simp
  refine Eq.trans ?_ (congrArg Law.pi (funext fun v => one (c v))).symm
  rw [Law.pi_map (fun _ : V => π.prod π) fun v w b => if b = c v then w.1 else w.2, Law.pi_prod]
  rfl

/-- The public string and the key may have any shape. It remains to number their bits. -/
theorem HardPlanted.of_planted [Bits R] [Fintype V] {l T S : ℕ} {φ : R × (V → F2) → V → Str l} {draw : Law (R × (V → F2))}
    (hard : Unpredictable (planted φ draw) S (3 / 4)) (small : HasCirc φ T) (short : len R ≤ T) :
    HardPlanted (Fintype.card V) l T S := by
  obtain ⟨F, small, agrees⟩ := small.exists_on_bits
  have position : Fin (len R) ≃ Idx R := (Fintype.equivFinOfCardEq card_idx).symm
  have number : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let write (p : R × (V → F2)) : Str (len R) × Str (Fintype.card V) := (fun i => bit (position i) p.1, fun a => p.2 (number a))
  let read (q : Str (len R) × Str (Fintype.card V)) : Idx R ⊕ Idx (V → F2) → F2 :=
    Sum.elim (fun i => q.1 (position.symm i)) (bits fun v => q.2 (number.symm v))
  have same (p) : F (read (write p)) = bits (φ p) := by
    simp only [read, write, Equiv.apply_symm_apply, ← agrees]
    exact congrArg F (funext fun i => by cases i <;> rfl)
  have input : IsProj read := .sumElim (by fun_prop) (.bits (by fun_prop))
  have output : IsProj fun (y : Idx (V → Str l) → F2) a (j : Fin l) => y ⟨number a, j, ()⟩ :=
    .pi fun _ => .pi fun _ => IsProj.apply (δ := fun _ => F2) _
  refine ⟨len R, short, _, draw.map write, output.comp_circ (small.comp_proj input), ?_⟩
  have renamed := unpredictable_map (S := S) (s := 0) (t := 0) hard
    (f := fun q => (fun i => bit (position i) q.1, fun a => q.2 (number a))) (g := fun c a => c (number a))
    (back := fun c v => c (number.symm v)) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop)) (by simp) le_rfl
  refine (congrArg (Unpredictable · S (3 / 4)) ?_).mp renamed
  simp only [planted, Law.bind_map, Law.map_bind, Law.map_map, Prod.mk.eta, same]
  rw [← law_bijective (number.symm.arrowCongr (.refl (Str l))).bijective]
  rfl

end WorstCaseLpn

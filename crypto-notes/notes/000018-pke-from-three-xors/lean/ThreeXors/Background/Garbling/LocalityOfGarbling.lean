import ThreeXors.Background.Garbling.PointAndPermute
import Foundations.Circuit.Local

/-! # Each bit of a garbling is cheap

A form of the bound on the local size in Lemma 12.40(d). A row needs only two permute bits, one entry of a truth table,
one label and two one-time pads, however many gates there are. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Garble

/-- If the pads have local size e and the hidden input has local size t, then the garbling has local size 4t + 8e +
58. -/
theorem localCirc_garble {n e t : ℕ} {α X I Γ O : Type} [Bits α] [Finite X] [Finite I] [Finite Γ] [Finite O]
    {pad : V n → Pads n Γ} (hpad : LocalCirc pad e) (N : Net X I Γ O) {ω : α → Coins n Γ} {x : α → X → F2}
    {T : α → I → F2 → Pads n Γ} (hω : IsProj ω) (hx : LocalCirc x t) (hT : IsProj T) :
    LocalCirc (fun p => garble pad N (ω p) (x p) (T p)) (4 * t + 8 * e + 58) := by
  refine .prodMk (.pi fun ρ => ?_) (IsProj.localCirc (by fun_prop))
  have value (v : I ⊕ Γ) (c : F2) : HasCirc (fun p => c + v.elim (fun _ => 0) fun g => (ω p g).1) 1 := by
    cases v
    · exact (IsProj.const _).hasCirc
    · exact localCirc_F2.1 (IsShift.const_add c (IsProj.isShift (by fun_prop))).localCirc
  have pads (v : I ⊕ Γ) (a : F2) (q) : LocalCirc (fun p => v.elim (T p · a q) fun g => pad ((ω p g).2 a) q) e := by
    cases v
    · exact IsProj.localCirc (f := fun p => T p _ a q) (by fun_prop)
    · exact (IsProj.apply q).comp_local (hpad.comp_proj (by fun_prop))
  have table (a b : F2) : HasCirc (fun p => (N.table ρ.1 a b).elim id (x p)) t := by
    rcases N.table ρ.1 a b with c | r
    · exact (IsProj.const c).hasCirc
    · exact localCirc_F2.1 ((IsProj.apply r).comp_local hx)
  have label (a b : F2) := LocalCirc.cases (f := fun c p => (((ω p ρ.1).1 + c, (ω p ρ.1).2 c) : Label n)) (table a b)
    fun c => ((IsProj.isShift (by fun_prop)).add_const c).localCirc.prodMk (IsProj.localCirc (by fun_prop))
  -- Split into cases by the two values that the row stands for.
  refine (LocalCirc.cases ((value (N.left ρ.1) ρ.2.1).prodMk (value (N.right ρ.1) ρ.2.2)) fun u =>
    ((label u.1 u.2).add (pads (N.left ρ.1) u.1 (ρ, 0))).add (pads (N.right ρ.1) u.2 (ρ, 1))).mono ?_
  simp only [Fintype.card_prod, ZMod.card, len_prod, len_F2]
  omega

end Pke.Garble

import ThreeXors.Background.Garbling.PointAndPermute
import Foundations.Circuit.Local
import Foundations.Program.Vectors

/-! # The cost of garbling and of evaluating

Forms of Lemma 12.40(d), with other constants. The map from keys to pads may depend on the input. If the pads have small
branching programs, then so does the garbling (`hasProgs_garble_of_merges`), and if they have small local size, then
evaluation has a small circuit (`hasCirc_evaluate_of_inputs`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Garble

variable {n e : ℕ} {α X I Γ O : Type}

section Programs
variable [Bits α] [Finite X] [Finite I] [Finite Γ] [Finite O] {ω : α → Coins n Γ} {x : α → X → F2}
  {T : α → I → F2 → Pads n Γ}

/-- If the pads of each gate, at its key with the select bit c, have branching programs of size e, then the garbling has
programs of size 2e + 49. A row needs only two permute bits, one entry of a truth table, one label and two pads. -/
theorem hasProgs_garble_of_merges {N : Net X I Γ O} {pad : α → V n → Pads n Γ} {pads : α → Γ → F2 → V n → Pads n Γ}
    (merges : ∀ p, Merges (pad p) N (pads p))
    (hpads : ∀ g c, HasProgs (fun p => pads p g c ((ω p g).2 (c + (ω p g).1))) e) (hω : IsProj ω) (hx : IsProj x)
    (hT : IsProj T) : HasProgs (fun p => garble (pad p) N (ω p) (x p) (T p)) (2 * e + 49) := by
  refine .prodMk (.pi fun ρ => ?_) ((IsAffine.hasProgs (by fun_prop)).mono (by omega))
  let mask (v : I ⊕ Γ) (p) : F2 := v.elim (fun _ => 0) fun g => (ω p g).1
  have value (v : I ⊕ Γ) (c : F2) : IsAffine fun p => c + mask v p := by
    cases v <;> simp only [mask, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have entry (v : I ⊕ Γ) (c : F2) (q) (h : ∀ p g k, v = .inr g → pad p k q = pads p g c k q) :
      HasProgs (fun p => v.elim (T p · (c + mask v p) q) fun g => pad p ((ω p g).2 (c + mask v p)) q) (e + 1) := by
    rcases v with i | g
    · exact (IsAffine.hasProgs (f := fun p => T p i (c + 0) q) (by fun_prop)).mono (by omega)
    · simp only [Sum.elim_inr, h _ _ _ rfl]
      exact (IsProj.apply q).comp_progs ((hpads g c).mono e.le_succ) (by omega)
  have table (a b : F2) : IsAffine fun p => (N.table ρ.1 a b).elim id (x p) := by
    cases N.table ρ.1 a b <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have label (a b : F2) := HasProgs.cases (f := fun c p => (((ω p ρ.1).1 + c, (ω p ρ.1).2 c) : Label n))
    (table a b).hasProgs fun c => IsAffine.hasProgs (by fun_prop)
  -- Split into cases by the two values that the row stands for.
  refine (((HasProgs.cases ((value (N.left ρ.1) ρ.2.1).prodMk (value (N.right ρ.1) ρ.2.2)).hasProgs fun u =>
    label u.1 u.2).add (entry (N.left ρ.1) ρ.2.1 (ρ, 0) fun p => (merges p).left ρ)).add
      (entry (N.right ρ.1) ρ.2.2 (ρ, 1) fun p => (merges p).right ρ)).mono ?_
  simp only [Fintype.card_prod, ZMod.card, len_prod, len_F2]
  omega

end Programs

/-- Combining the maps from keys to pads into one does not increase their local size. -/
theorem localCirc_merge [Bits α] [Finite Γ] (N : Net X I Γ O) {pads : α → Γ → F2 → V n → Pads n Γ}
    (h : ∀ g c, LocalCirc (fun p : α × V n => pads p.1 g c p.2) e) :
    LocalCirc (fun p : α × V n => merge N (pads p.1) p.2) e := by
  refine .pi fun q => ?_
  have entry (v : I ⊕ Γ) (c : F2) : LocalCirc (fun p : α × V n => v.elim 0 fun g => pads p.1 g c p.2 q) e := by
    cases v
    exacts [(IsProj.const _).localCirc, (IsProj.apply q).comp_local (h _ c)]
  unfold merge
  split_ifs <;> exact entry _ _

/-- The size of a circuit for evaluation, if the pads have local size e. In each round, each gate picks one of its four
rows and adds two pads to it. The garbling, the pads and the public input may all depend on the circuit's input. -/
theorem hasCirc_evaluate_of_inputs [Bits α] [Fintype Γ] [Fintype O] {pad : α → V n → Pads n Γ}
    (hpad : LocalCirc (fun p : α × V n => pad p.1 p.2) e) (N : Net X I Γ O) {y : α → I → F2}
    {act : α → I → Pads n Γ} {G : α → Garbled n Γ O} (hy : ∀ i, IsProj (y · i)) (hact : ∀ i, LocalCirc (act · i) e)
    (hG : IsProj G) :
    HasCirc (fun p => evaluate (pad p) N (y p) (act p) (G p))
      (Fintype.card Γ * (Fintype.card Γ * (1 + n) * (8 * e + 24)) + Fintype.card O) := by
  let step (p : α) (A : Γ → Label n) (g : Γ) :=
    (G p).1 (activeRow N (y p) A g) + activePad (pad p) N (y p) (act p) A g
  -- In one round, a bit of a label is selected from four candidates, each a bit of a row plus two bits of pads.
  have round : LocalCirc (fun p : α × (Γ → Label n) => step p.1 p.2) (8 * e + 24) := by
    refine .pi fun g => ?_
    have select (v : I ⊕ Γ) : IsProj fun p : α × (Γ → Label n) => v.elim (y p.1) fun g => (p.2 g).1 := by
      rcases v with i | g
      · exact (hy i).comp IsProj.id.fst
      · simp only [Sum.elim_inr]
        fun_prop
    have pads (v : I ⊕ Γ) (q) :
        LocalCirc (fun p : α × (Γ → Label n) => v.elim (act p.1 · q) fun g => pad p.1 (p.2 g).2 q) e := by
      rcases v with i | g
      · exact (IsProj.apply q).comp_local ((hact i).comp_proj IsProj.id.fst)
      · exact (IsProj.apply q).comp_local (hpad.comp_proj (f := fun p : α × (Γ → Label n) => (p.1, (p.2 g).2))
          (by fun_prop))
    have row (u : F2 × F2) : IsProj fun p : α × (Γ → Label n) => (G p.1).1 (g, u) := by fun_prop
    refine (LocalCirc.cases (((select (N.left g)).prodMk (select (N.right g))).hasCirc (s := 0)) fun u =>
      ((row u).localCirc (s := 0)).add ((pads (N.left g) ((g, u), 0)).add (pads (N.right g) ((g, u), 1)))).mono ?_
    simp only [Fintype.card_prod, ZMod.card, len_prod, len_F2]
    omega
  -- Repeat this once for each gate, and read the outputs off the select bits.
  have labels := HasCirc.iterate (st := fun i p => (step p)^[i] 0) (n := Fintype.card Γ)
    ((IsProj.const 0).hasCirc (s := 0)) (fun _ _ => round.hasCirc) fun _ _ _ => Function.iterate_succ_apply' ..
  have out : IsProj fun (A : Γ → Label n) q => (A (N.out q)).1 := by fun_prop
  exact ((out.comp_circ labels).add (hG.snd.hasCirc (s := 0))).mono (by simp)

/-- The same when the public input and its pads are fixed. -/
theorem hasCirc_evaluate_of_input [Bits α] [Fintype Γ] [Fintype O] {pad : α → V n → Pads n Γ}
    (hpad : LocalCirc (fun p : α × V n => pad p.1 p.2) e) (N : Net X I Γ O) (y : I → F2) (act : I → Pads n Γ)
    {G : α → Garbled n Γ O} (hG : IsProj G) :
    HasCirc (fun p => evaluate (pad p) N y act (G p))
      (Fintype.card Γ * (Fintype.card Γ * (1 + n) * (8 * e + 24)) + Fintype.card O) :=
  hasCirc_evaluate_of_inputs hpad N (fun _ => .const _) (fun _ => (IsProj.const _).localCirc) hG

end Pke.Garble

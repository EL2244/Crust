import BlockCiphers.ShortWitnesses.Summation.MixturesOfPlantedMatrices

/-! A `Maker` is a two-outcome ciphertext (`lock`) that a fixed circuit assembles from hidden constants and a point.
Garbling this circuit on the coordinates of the point gives a ciphertext that can still be simulated from the
selected string (`garbled_sim`) and has bounded size (`small_garbled`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

variable {lam s : ℕ} {δ δ' ε : ℝ}

namespace Queries
variable {c : Coord} {Pt : Str} (Q : Queries c Pt)

/-- The coordinates read by a query. -/
abbrev Read (q : Q.Q) : Type := {a : c.X // ∃ j, Q.src q j = some a}
noncomputable instance (q : Q.Q) : Fintype (Q.Read q) := Fintype.ofFinite _
/-- The point obtained by prescribing values on the coordinates that the query reads. -/
noncomputable def assemble (q : Q.Q) (z : Q.Read q → F2) : Pt := Q.point (Function.extend Subtype.val z 0) q

theorem read_two (q : Q.Q) (a : Q.Read q) : ¬c.one a := Q.two q _ _ a.2.choose_spec
theorem assemble_val (x : c.X → F2) (q : Q.Q) : (Q.assemble q fun a => x a) = Q.point x q := by
  refine Faithful.inj (funext fun j => ?_)
  simp only [bits, assemble, bit_point]
  cases h : Q.src q j with
  | none => rfl
  | some a => exact Subtype.val_injective.extend_apply (fun a : Q.Read q => x a) 0 ⟨a, j, h⟩
theorem isProj_assemble (q : Q.Q) : IsProj (Q.assemble q) :=
  (Q.isProj_point q).comp (IsProj.extend _ .id (.const 0))
theorem card_read (q : Q.Q) : Fintype.card (Q.Read q) ≤ len Pt :=
  card_idx (α := Pt) ▸ Fintype.card_le_of_injective (fun a => a.2.choose) fun a a' e =>
    Subtype.ext (Option.some_injective _ (a.2.choose_spec.symm.trans ((congrArg _ e).trans a'.2.choose_spec)))
end Queries

/-- A lock for the bit β y j; a fixed circuit assembles its string from hidden constants and the point y. -/
structure Maker (lam : ℕ) {Pt Pt' K : Str} (A : Str) {D : Type} (P : Pt' → K) (β : Pt → D → F2) (s : ℕ) (δ : ℝ) :
    Type 1 where
  sg : LockSig lam Pt' K A
  env : sg.Env
  Cst : Str
  asm : Cst × Pt → sg.T
  Ω : Type
  [finite : Finite Ω] [nonempty : Nonempty Ω]
  cst : Ω → D → (F2 → A) → sg.X.Mat lam → Cst
  sim : ∀ y, ∃ I : sg.Ideal P env, ∀ j a Y, (law fun ω => asm (cst ω j a Y, y)) ≈[s, δ] law (I.run (a (β y j)) Y)

attribute [instance] Maker.finite Maker.nonempty

namespace Maker
variable {Pt Pt' K A : Str} {D I : Type} [Fintype I] {P : Pt' → K} {β : Pt → D → F2} {W S g : ℕ}
  (L : Maker lam A P β s δ) {pt : (I → F2) → Pt}
  (Gb : Garbling (fun p : L.Cst × (I → F2) => L.asm (p.1, pt p.2)) s δ' W)

/-- The garbled lock; opening it uses the values of the inputs and their active pads. -/
abbrev garbled : LockSig lam Pt' K A where
  T := .of (Gb.R × L.sg.T)
  Env := .of ((I → F2) × (I → Gb.Pd))
  X := L.sg.X
  Q := L.sg.Q
  op p := L.sg.op (L.env, Gb.ev (p.1.1, p.1.2, p.2.1.1) + p.2.1.2, p.2.2)

theorem garbled_sim (z : I → F2) (act : I → Gb.Pd) : ∃ I' : (L.garbled Gb).Ideal P (z, act), ∀ j a Y,
    (law fun ω : (L.Ω × Gb.Ω) × (I → F2 → Gb.Pd) => Gb.gb ω.1.2 (L.cst ω.1.1 j a Y, plant₂ act z ω.2)) ≈[s, δ' + δ]
      law (I'.run (a (β (pt z) j)) Y) := by
  obtain ⟨J, hJ⟩ := L.sim (pt z)
  refine ⟨{ Ω := Gb.R × J.Ω, wit := fun ω => J.wit ω.2, sim := fun ω p => (ω.1, Gb.ev (z, act, ω.1) + J.sim ω.2 p)
            shift := fun ω => (IsShift.const _).prodMk (.const_add _ (J.shift _)), opens := fun ω a Y => ?_ },
    fun j a Y => ?_⟩
  · simpa only [← add_assoc, LinearBits.add_self, zero_add] using J.opens ω.2 a Y
  · rw [← law_equiv (Equiv.prodAssoc ..).symm]
    refine (Indist.law_prod (Y := fun p : L.Ω × Gb.R => (p.2, Gb.ev (z, act, p.2) + L.asm (L.cst p.1 j a Y, pt z)))
      fun ω => ?_).trans ?_
    · exact Gb.sim (L.cst ω j a Y) z act
    rw [← law_equiv (Equiv.prodComm ..)]
    exact (hJ j a Y).shift_advice (Φ := fun r T => (r, Gb.ev (z, act, r) + T)) fun r => by fun_prop

theorem small_garbled (h : L.sg.Small S S g) (hI : Fintype.card I ≤ S) :
    (L.garbled Gb).Small ((S + 2) * (W + 2)) ((S + 2) * (W + 2)) g where
  len_T := by have := h.len_T; have := Gb.len_R; rw [len_prod]; nlinarith
  len_Env := by
    have := Nat.mul_le_mul hI Gb.len_Pd
    simp only [len_prod, len_fun, len_F2]
    nlinarith
  card_X := h.card_X.trans (by nlinarith)
  len_ans := h.len_ans.trans (by nlinarith)
  card_Q := h.card_Q
  op_circ := by
    have := h.len_T
    refine (h.op_circ.comp (((IsProj.const _).hasCirc (s := 0)).prodMk (HasCirc.prodMk
      ((Gb.ev_circ.comp_proj ?_).add (IsProj.hasCirc (s := 0) ?_)) (IsProj.hasCirc (s := 0) ?_)))).mono (by nlinarith)
    all_goals fun_prop

end Maker

end Pke.Kdm

import BlockCiphers.ShortWitnesses.KeysWithoutSampler.HidingUnselectedEntries

/-! When a stage is added below the others, each bit of an encoding is a sum of terms, and the later stages release
it. The resulting coins, coordinates and queries are defined, together with the output (`Lift.out`) and the entries
at a given assignment (`Lift.entries`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm.Block

open Finset

variable {lam s : ℕ} {ε δ δ' : ℝ} {D : Type} [Fintype D] {B : Block lam D s ε} {Pt K A : Str}
  {σ : LockSig lam Pt K B.Labels} (L : B.Lift σ A δ) (R : Release L.sig B.Θ s δ')

/-- The pad of an entry consists of the new entry and, for each call, the pads for the garbled circuits. -/
abbrev Lift.Pad : Str := .of (Key lam × ((B.Lt × B.En) × R.Call → L.Pd))

/-- The randomness used by the later stages and by the new locks. -/
abbrev Lift.Coins : Type := (B.Lt × B.En → R.Ω) × ((B.Lt × B.En) × R.Call → L.Ω)

/-- The coordinates after the stage is added. -/
abbrev Lift.Coords : Coord := (Coord.two B.Wd).sum (.sigma fun _ : B.Lt × B.En => R.X)

/-- The output as a function of the sealed entries, the pads and the strings of the lower locks. -/
def Lift.out (ω : L.Coins R) (E : B.deal.Sealed) (T : B.Wd → F2 → L.Pad R)
    (S : ((B.Lt × B.En) × R.Call) × B.Cell → σ.T) : B.deal.Sealed × (B.Lt × B.En → R.Out) :=
  (E, fun j => R.asm (ω.1 j) fun c => L.make (ω.2 (j, c)) j.1 (R.idx (ω.1 j) c) (R.pay (ω.1 j) c)
    (fun o b => (T o b).2 (j, c)) fun h => S ((j, c), h))

/-- The matrix after the stage is added. -/
def Lift.mat (ω : L.Coins R) (T : B.Wd → F2 → L.Pad R) : (L.Coords R).Mat lam :=
  Sum.elim (fun o b => (T o b).1) fun q => R.mat (ω.1 q.1) q.2

/-- The queries made by the later stages. -/
abbrev Lift.queries : Queries (L.Coords R) Pt :=
  .lift (fun _ : B.Lt × B.En => R.Q) (fun j a => .inr ⟨j, a⟩) fun _ _ h => h

/-- The entries at a given assignment. -/
noncomputable def Lift.entries (pad : Key lam → L.Pad R)
    (p : (((B.Lt × B.En) × R.Call) × B.Cell → σ.Env) × (B.deal.Sealed × (B.Lt × B.En → R.Out)) × ((L.Coords R).X → F2) ×
      ((L.queries R).Q → K)) : (L.Coords R).X → Key lam :=
  let x (o : B.Wd) := p.2.2.1 (.inl o)
  let G := B.unsealEntries (p.2.1.1, x, fun j => p.2.2.1 (.inr ⟨j, R.sum⟩))
  Sum.elim (fun o => (pad (G o)).1) fun q => R.op
    (fun c => (fun h => p.1 ((q.1, c), h), x, fun o => (pad (G o)).2 (q.1, c)), p.2.1.2 q.1,
      fun a => p.2.2.1 (.inr ⟨q.1, a⟩), fun i => p.2.2.2 ⟨q.1, i⟩) q.2

/-- The release for the bits of the present stage. -/
noncomputable def Lift.release {pad : Key lam → L.Pad R} (hpad : Pseudorandom s ε pad) :
    Release σ D s (Fintype.card B.Wd * ε + (3 * ε + ε) +
      Fintype.card (B.Lt × B.En) * (Fintype.card R.Call * δ + δ')) where
  Ω := L.Coins R × (F2 → B.Ω) × (B.Wd → F2 → Key lam)
  Call := ((B.Lt × B.En) × R.Call) × B.Cell
  Out := .of (B.deal.Sealed × (B.Lt × B.En → R.Out))
  X := L.Coords R
  Q := L.queries R
  sum := .inl none
  sum_two := id
  sides h := Coord.hasSides_two.sum (.sigma fun _ => R.sides h)
  idx ω c := let h := L.perm (ω.1.2 c.1) c.2
    B.pt (ω.2.1 h.1) (R.idx (ω.1.1 c.1.1) c.1.2, h.2)
  pay ω c b := let h := L.perm (ω.1.2 c.1) c.2
    L.lab (ω.1.2 c.1) (B.part (B.N (ω.2.1 h.1) h.1 (R.idx (ω.1.1 c.1.1) c.1.2, h.2) b) c.1.1)
  sub ω c := R.sub (ω.1.1 c.1.1) c.1.2
  asm ω := L.out R ω.1 (B.deal.sealEntries ω.2.1 ω.2.2) fun o b => pad (ω.2.2 o b)
  mat ω := L.mat R ω.1 fun o b => pad (ω.2.2 o b)
  op := L.entries R pad
  shift ω := (IsShift.const _).prodMk <| .pi fun j => (R.shift _).comp <| .pi fun c =>
    (L.shift _ _ _ _ _).comp <| .pi fun h => .apply _
  secure P env I β := by
    obtain ⟨Ξ, _, _, x, n, G, E, hx, hG, node⟩ := B.deal.node hpad β
    -- the view, written in terms of sealed entries, shares and pads
    let Φ (ξ : L.Coins R × ∀ c, (I c).Ω) (E : B.deal.Sealed) (n : B.deal.Shares) (T : B.Wd → F2 → L.Pad R) :=
      (L.out R ξ.1 E T fun c => (I c).run (L.lab (ξ.1.2 c.1) (B.part
        (n.at (R.idx (ξ.1.1 c.1.1) c.1.2) (L.perm (ξ.1.2 c.1) c.2)) c.1.1)) (R.sub (ξ.1.1 c.1.1) c.1.2) (ξ.2 c),
        L.mat R ξ.1 T)
    have first := Indist.law_prod (Ξ := L.Coins R × ∀ c, (I c).Ω)
      (X := fun p : _ × (F2 → B.Ω) × (B.Wd → F2 → Key lam) =>
        Φ p.1 (B.deal.sealEntries p.2.1 p.2.2) (B.deal.shares β p.2.1) fun a b => pad (p.2.2 a b))
      (Y := fun p : _ × Ξ × (B.Wd → F2 → L.Pad R) =>
        Φ p.1 (E p.2.1) (n p.2.1) (plant₂ (fun a => pad (G p.2.1 a)) (x p.2.1) p.2.2))
      fun ξ => node (Φ ξ) (fun T => ?_) fun E n => ?_
    · rw [law_right_comm]
      refine Coord.Planted.trans first ?_
      -- with the node fixed, the other coins split according to the bit of the encoding and the call
      let Ω (j : B.Lt × B.En) (c : R.Call) := L.Ω × (B.Wd → F2 → L.Pd) × ∀ h, (I ((j, c), h)).Ω
      let e₂ : Ξ × (B.Wd → F2 → Key lam) × (∀ j, R.Ω × ∀ c, Ω j c) ≃
          (L.Coins R × ∀ c, (I c).Ω) × Ξ × (B.Wd → F2 → L.Pad R) :=
        ⟨fun p => (((fun j => (p.2.2 j).1, fun c => ((p.2.2 c.1).2 c.2).1), fun c => ((p.2.2 c.1.1).2 c.1.2).2.2 c.2),
            p.1, fun o b => (p.2.1 o b, fun c => ((p.2.2 c.1).2 c.2).2.1 o b)),
          fun p => (p.2.1, fun o b => (p.2.2 o b).1, fun j => (p.1.1.1 j, fun c =>
            (p.1.1.2 (j, c), fun o b => (p.2.2 o b).2 (j, c), fun h => p.1.2 ((j, c), h)))), fun _ => rfl, fun _ => rfl⟩
      rw [← law_equiv e₂, law_prod]
      refine Coord.Planted.mix fun ξ => ?_
      choose I' hI' using fun j c =>
        L.sim P (fun h => env ((j, c), h)) (x ξ) (fun o => (pad (G ξ o)).2 (j, c)) fun h => I ((j, c), h)
      have later j := R.replace (I' j) (fun θ => B.term (x ξ) ((n ξ).at θ (B.deal.cell (x ξ) θ)) j) (Ω := Ω j)
        (fun c ω θ a Y => L.make ω.1 j.1 θ a (plant₂ (fun o => (pad (G ξ o)).2 (j, c)) (x ξ) ω.2.1) fun h =>
          (I ((j, c), h)).run (L.lab ω.1 (B.part ((n ξ).at θ (L.perm ω.1 h)) j)) Y (ω.2.2 h))
        fun c θ a Y => hI' j c j θ ((n ξ).at θ) a Y
      have := Coord.Planted.glue (c₀ := .two B.Wd) later (F := fun o => (E ξ, o)) (by fun_prop)
        (fun o => (pad (G ξ o)).1) (x ξ)
        (g' := fun o y => L.entries R pad (env, o, y, fun q => P ((L.queries R).point y q)))
        (good' := fun _ y => y (.inl none) = ∑ j, β j) fun o y hy => ?_
      · refine this.congr fun p => Prod.ext (Prod.ext rfl (funext fun j => ?_)) (funext fun a => ?_)
        · refine congrArg (R.asm _) (funext fun c => congrFun (congrArg (L.make _ _ _ _) (funext₂ fun o b => ?_)) _)
          exact apply_plant₂ (fun τ : L.Pad R => τ.2 (j, c)) ..
        · cases a with
          | inl o => exact funext fun b => (apply_plant₂ Prod.fst ..).trans (congrFun₂ (Coord.plant_two ..).symm o b)
          | inr q => rfl
      · have opened : B.unsealEntries (E ξ, x ξ, fun j => y j R.sum) = G ξ := by
          rw [← hG ξ]; exact congrArg (fun c => B.unsealEntries (E ξ, x ξ, c)) (funext hy)
        refine ⟨hx ξ, fun a _ => ?_, fun j a => ?_⟩
        · exact congrArg (fun G' : B.Wd → Key lam => (pad (G' a)).1) opened
        · simp only [Lift.entries, Sum.elim_inl, Sum.elim_inr, opened]
          exact congrArg (fun w => R.op (_, o j, y j, w) a) (funext fun q => congrArg P (Queries.point_lift ..))
    · refine .prodMk (.prodMk (by fun_prop) <| .pi fun j => (R.shift _).comp <| .pi fun c =>
        (L.shift _ _ _ _ _).comp <| .pi fun h => ((I _).shift _).comp <| .prodMk ((L.lab_shift _).comp ?_) (.const _))
        (.const _)
      unfold part Deal.Shares.at
      fun_prop
    · refine .prodMk (.prodMk (.const _) <| .pi fun j => .comp (R.shift _) <| .pi fun c =>
        (L.shift_pad _ _ _ _ _).map (f := fun τ : L.Pad R => τ.2 (j, c)) (by fun_prop)) (.pi fun o => ?_)
      cases o with
      | inl o => exact .pi fun b => .comp (.fst .id) (.entry o b)
      | inr q => exact .const _

end Pke.Kdm.Block

import BlockCiphers.ShortWitnesses.KeysWithoutSampler.HidingUnselectedEntries

/-! In the last stage the strings of the locks are masked, and a key contained in the assignment removes the mask
(`opMasked`). For each position, the entries for the bits of the key of its selected cell (`keyEntries`) come from a
garbled circuit. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 2048

namespace Pke.Kdm

open Finset

variable {lam s : ℕ} {ε δ δ₀ δ₁ : ℝ} {Pt K : Str}

namespace LockSig

variable {A : Str} (σ : LockSig lam Pt K A)

/-- Coordinates for the bits of a key, together with the coordinates of the lock. -/
abbrev keyed : Coord := (Coord.two (Fin lam)).sum σ.X

/-- Strip the pad of the key contained in the assignment, then open the lock. -/
def opMasked (mask : Key lam → σ.T) (p : σ.Env × σ.T × (σ.keyed.X → F2) × (σ.Q.Q → K)) : A × (σ.X.X → Key lam) :=
  σ.op (p.1, p.2.1 + mask fun i => p.2.2.1 (.inl i), fun a => p.2.2.1 (.inr a), p.2.2.2)

variable {σ}

/-- Several locks share a matrix, and their masked strings are given along with the entries for the bits of
a single key. The lock under that key is the only one opened. -/
theorem planted_masked {C : Type} [Fintype C] {mask : Key lam → σ.T} (h : Pseudorandom s ε mask) {P : Pt → K}
    {env : C → σ.Env} (I : ∀ c, σ.Ideal P (env c)) (n : C → A) (c₀ : C) :
    σ.keyed.Planted s (Fintype.card C * ε) (law fun p : (C → Key lam) × (∀ c, (I c).Ω) × σ.keyed.Mat lam =>
        ((fun i => p.2.2 (.inl i) (p.1 c₀ i),
          fun c => (I c).run (n c) (fun a => p.2.2 (.inr a)) (p.2.1 c) + mask (p.1 c)), p.2.2))
      (fun o x => Sum.elim o.1
        (σ.opMasked mask (env c₀, o.2 c₀, x, fun q => P (σ.Q.point (fun a => x (.inr a)) q))).2)
      fun o x => (σ.opMasked mask (env c₀, o.2 c₀, x, fun q => P (σ.Q.point (fun a => x (.inr a)) q))).1 = n c₀ := by
  classical
  let Adv := Key lam × (∀ c, (I c).Ω) × σ.keyed.Mat lam
  let run (p : Adv) (c : C) : σ.T := (I c).run (n c) (fun a => p.2.2 (.inr a)) (p.2.1 c)
  -- the view, given the key at c₀ and the strings at the remaining places
  let Φ (p : Adv) (U : C → σ.T) : ((Fin lam → Key lam) × (C → σ.T)) × σ.keyed.Mat lam :=
    ((fun i => p.2.2 (.inl i) (p.1 i), Function.update U c₀ (run p c₀ + mask p.1)), p.2.2)
  have hide := Indist.law_prod (X := fun q : Adv × (C → Key lam) => Φ q.1 (run q.1 + fun c => mask (q.2 c)))
    (Y := fun q : Adv × (C → σ.T) => Φ q.1 q.2) fun p => by
      have := replace_each h (Φ := fun U => Φ p (run p + U)) fun U c =>
        (IsProj.isShift (f := Φ p) (by fun_prop)).comp (.const_add _ (IsProj.isShift (by fun_prop)))
      rwa [law_comp (law_add_left (run p)) (Φ p)] at this
  let e₁ : Adv × (C → Key lam) ≃ ((C → Key lam) × (∀ c, (I c).Ω) × σ.keyed.Mat lam) × Key lam :=
    ⟨fun q => ((q.2, q.1.2), q.1.1), fun q => ((q.2, q.1.2), q.1.1), fun _ => rfl, fun _ => rfl⟩
  let e₂ : ((C → σ.T) × Key lam × ∀ c, (I c).Ω) × σ.keyed.Mat lam ≃ Adv × (C → σ.T) :=
    ⟨fun q => ((q.1.2.1, q.1.2.2, q.2), q.1.1), fun q => ((q.2, q.1.1, q.1.2.1), q.1.2.2), fun _ => rfl, fun _ => rfl⟩
  rw [← law_comp (isPart_update c₀).fst.law_set, ← law_equiv e₁, ← add_zero (_ * ε)]
  refine (Coord.Planted.trans hide ?_).congr fun q => Prod.ext (Prod.ext (by simp [Φ, e₁]) (funext fun c => ?_)) rfl
  swap
  · by_cases hc : c = c₀
    · subst hc; simp [Φ, e₁, run]
    · simp [Φ, e₁, run, hc]
  rw [← law_equiv e₂]
  -- the witness consists of the key together with the simulator's witness
  let x (ξ : (C → σ.T) × Key lam × ∀ c, (I c).Ω) : σ.keyed.X → F2 := Sum.elim ξ.2.1 ((I c₀).wit (ξ.2.2 c₀))
  let t (ξ : (C → σ.T) × Key lam × ∀ c, (I c).Ω) (G : σ.keyed.X → Key lam) : (Fin lam → Key lam) × (C → σ.T) :=
    (fun i => G (.inl i), Function.update ξ.1 c₀ ((I c₀).sim (ξ.2.2 c₀) (n c₀, fun a => G (.inr a)) + mask ξ.2.1))
  have key (ξ) (Y : σ.keyed.Mat lam) (i : Fin lam) : σ.keyed.sel Y (x ξ) (.inl i) = Y (.inl i) (ξ.2.1 i) :=
    ite_eq_right fun h => h.1
  have opens (ξ) (Y : σ.keyed.Mat lam) : σ.opMasked mask (env c₀, (t ξ (σ.keyed.sel Y (x ξ))).2 c₀, x ξ,
      fun q => P (σ.Q.point (fun a => x ξ (.inr a)) q)) = (n c₀, fun a => σ.keyed.sel Y (x ξ) (.inr a)) := by
    simp only [opMasked, t, x, Function.update_self, Sum.elim_inl, Sum.elim_inr, add_assoc, LinearBits.add_self,
      add_zero]
    exact (I c₀).opens _ _ fun a => Y (.inr a)
  refine (Coord.Planted.replant x t (fun ξ Y a ha => ?_) fun ξ Y => congrArg Prod.fst (opens ξ Y)).congr fun q =>
    Prod.ext (Prod.ext (funext fun i => (key q.1 q.2 i).symm) rfl) rfl
  rw [opens]
  cases a <;> exact ite_eq_right ha

end LockSig

namespace Deal

variable {D : Type} [Fintype D] (B : Deal lam D s δ₀ δ₁)

/-- Per position: the keys of the cells, and the entries for the bits of a key. -/
abbrev KeyTables : Type := B.Θ → (B.Cell → Key lam) × (Fin lam → F2 → Key lam)

/-- For each position, the entries for the bits of the key of its selected cell. -/
def keyEntries (p : B.KeyTables × (B.Wd → F2)) : Str.of (B.Θ → Fin lam → Key lam) :=
  fun θ i => (p.1 θ).2 i ((p.1 θ).1 (B.cell p.2 θ) i)

variable {B} {H : ℕ} (σ : LockSig lam Pt K B.Sh) (Gb : Garbling B.keyEntries s δ H)

namespace Top

/-- The pad of an entry consists of the new entry and the pad for the garbled circuit. -/
abbrev Pad : Str := .of (Key lam × Gb.Pd)
/-- The randomness of the garbling and, for each position, the keys of the cells and a matrix. -/
abbrev Coins : Type := Gb.Ω × (B.Θ → (B.Cell → Key lam) × σ.keyed.Mat lam)
/-- The coordinates after the stage is added. -/
abbrev Coords : Coord := (Coord.two B.Wd).sum (.sigma fun _ : B.Θ => σ.keyed)
/-- The output consists of the sealed entries with the public strings, the garbled circuit, and the masked
strings. -/
abbrev Out : Str := .of ((B.Sealed × (F2 → B.Pb)) × (Gb.R × (B.Θ → Fin lam → Key lam)) × (B.Θ → B.Cell → σ.T))
/-- Per position, the queries of a single lock. -/
abbrev queries : Queries (Coords σ) Pt := .lift (fun _ : B.Θ => σ.Q) (fun θ a => .inr ⟨θ, .inr a⟩) fun _ _ h => h
/-- The input type of the opener. -/
abbrev Input : Type := (B.Θ × B.Cell → σ.Env) × Out σ Gb × ((Coords σ).X → F2) × ((queries σ).Q → K)

variable (mask : Key lam → σ.T) (pad : Key lam → Pad Gb)

/-- The output as a function of the sealed entries, the pads and the strings of the locks. -/
def out (ω : Coins σ Gb) (E : B.Sealed × (F2 → B.Pb)) (T : B.Wd → F2 → Pad Gb) (S : B.Θ × B.Cell → σ.T) :
    Out σ Gb :=
  (E, Gb.gb ω.1 (fun θ => ((ω.2 θ).1, fun i => (ω.2 θ).2 (.inl i)), fun o b => (T o b).2),
    fun θ c => S (θ, c) + mask ((ω.2 θ).1 c))

/-- The matrix after the stage is added. -/
def mat (ω : Coins σ Gb) (T : B.Wd → F2 → Pad Gb) : (Coords σ).Mat lam :=
  Sum.elim (fun o b => (T o b).1) fun q => (ω.2 q.1).2 q.2

/-- The result of opening the lock of the selected cell at each position. -/
def opened (p : Input σ Gb) (θ : B.Θ) : B.Sh × (σ.X.X → Key lam) :=
  let c := B.cell (fun o => p.2.2.1 (.inl o)) θ
  σ.opMasked mask (p.1 (θ, c), p.2.1.2.2 θ c, fun a => p.2.2.1 (.inr ⟨θ, a⟩), fun q => p.2.2.2 ⟨θ, q⟩)

/-- The entries of the node, computed from the shares of the selected cells. -/
noncomputable def nodeEntries (p : (B.Sealed × (F2 → B.Pb)) × (B.Wd → F2) × (B.Θ → B.Sh)) : B.Wd → Key lam :=
  B.unsealEntries (p.1.1, p.2.1, B.dec (B.word p.2.1, p.2.2, p.1.2 (1 + p.2.1 none)))

/-- The entries at a given assignment. -/
noncomputable def entries (p : Input σ Gb) : (Coords σ).X → Key lam :=
  let x (o : B.Wd) := p.2.2.1 (.inl o)
  let act (o : B.Wd) := pad (nodeEntries (p.2.1.1, x, fun θ => (opened σ Gb mask p θ).1) o)
  Sum.elim (fun o => (act o).1) fun q =>
    Sum.elim ((Gb.ev (x, fun o => (act o).2, p.2.1.2.1.1) + p.2.1.2.1.2) q.1) (opened σ Gb mask p q.1).2 q.2

variable {mask pad}

/-- The release for the last stage. -/
noncomputable def release (hmask : Pseudorandom s ε mask) (hpad : Pseudorandom s ε pad) {δ' : ℝ}
    (hδ : Fintype.card B.Wd * ε + (δ₀ + δ₁) + (δ + Fintype.card B.Θ * (Fintype.card B.Cell * ε)) ≤ δ') :
    Release σ D s δ' where
  Ω := Coins σ Gb × (F2 → B.Ω) × (B.Wd → F2 → Key lam)
  Call := B.Θ × B.Cell
  Out := Out σ Gb
  X := Coords σ
  Q := queries σ
  sum := .inl none
  sum_two := id
  sides h := Coord.hasSides_two.sum (.sigma fun _ => Coord.hasSides_two.sum h)
  idx ω c := B.pt (ω.2.1 c.2.1) (c.1, c.2.2)
  pay ω c := B.N (ω.2.1 c.2.1) c.2.1 (c.1, c.2.2)
  sub ω c a := (ω.1.2 c.1).2 (.inr a)
  asm ω := out σ Gb mask ω.1 (B.sealEntries ω.2.1 ω.2.2, fun d => B.pub (ω.2.1 d) d) fun o b => pad (ω.2.2 o b)
  mat ω := mat σ Gb ω.1 fun o b => pad (ω.2.2 o b)
  op := entries σ Gb mask pad
  shift ω := (IsShift.const _).prodMk <| (IsShift.const _).prodMk <| .pi fun θ => .pi fun c => .add_const (.apply _) _
  secure P env I β := by
    refine Coord.Planted.mono ?_ hδ
    obtain ⟨Ξ, _, _, x, n, G, E, hx, hG, node⟩ := B.node hpad β
    -- the view, written in terms of sealed entries, shares and pads
    let Φ (ξ : Coins σ Gb × ∀ c, (I c).Ω) (E : B.Sealed) (n : B.Shares) (T : B.Wd → F2 → Pad Gb) :=
      (out σ Gb mask ξ.1 (E, fun d => (n d).2) T fun c =>
        (I c).run (n.at c.1 c.2) (fun a => (ξ.1.2 c.1).2 (.inr a)) (ξ.2 c), mat σ Gb ξ.1 T)
    have first := Indist.law_prod (Ξ := Coins σ Gb × ∀ c, (I c).Ω)
      (X := fun p : _ × (F2 → B.Ω) × (B.Wd → F2 → Key lam) =>
        Φ p.1 (B.sealEntries p.2.1 p.2.2) (B.shares β p.2.1) fun a b => pad (p.2.2 a b))
      (Y := fun p : _ × Ξ × (B.Wd → F2 → Pad Gb) =>
        Φ p.1 (E p.2.1) (n p.2.1) (plant₂ (fun a => pad (G p.2.1 a)) (x p.2.1) p.2.2))
      fun ξ => node (Φ ξ) (fun T => ?_) fun E n => ?_
    · rw [law_right_comm]
      refine Coord.Planted.trans first ?_
      -- simulate the garbled circuit and group the remaining coins by position
      let Ω (θ : B.Θ) := (B.Cell → Key lam) × (∀ c, (I (θ, c)).Ω) × σ.keyed.Mat lam
      let Adv := Ξ × (B.Wd → F2 → Key lam) × ∀ θ, Ω θ
      let e₂ : Adv × Gb.Ω × (B.Wd → F2 → Gb.Pd) ≃ (Coins σ Gb × ∀ c, (I c).Ω) × Ξ × (B.Wd → F2 → Pad Gb) :=
        ⟨fun p => (((p.2.1, fun θ => ((p.1.2.2 θ).1, (p.1.2.2 θ).2.2)), fun c => (p.1.2.2 c.1).2.1 c.2),
            p.1.1, fun o b => (p.1.2.1 o b, p.2.2 o b)),
          fun p => ((p.2.1, fun o b => (p.2.2 o b).1, fun θ => ((p.1.1.2 θ).1, fun c => p.1.2 (θ, c), (p.1.1.2 θ).2)),
            p.1.1.1, fun o b => (p.2.2 o b).2), fun _ => rfl, fun _ => rfl⟩
      let tab (p : Adv) : B.KeyTables := fun θ => ((p.2.2 θ).1, fun i => (p.2.2 θ).2.2 (.inl i))
      let act (ξ : Ξ) (o : B.Wd) : Gb.Pd := (pad (G ξ o)).2
      let Ψ (p : Adv) (g : Gb.R × (B.Θ → Fin lam → Key lam)) : Out σ Gb × (Coords σ).Mat lam :=
        (((E p.1, fun d => (n p.1 d).2), g, fun θ c =>
            (I (θ, c)).run ((n p.1).at θ c) (fun a => (p.2.2 θ).2.2 (.inr a)) ((p.2.2 θ).2.1 c) + mask ((p.2.2 θ).1 c)),
          Sum.elim ((Coord.two B.Wd).plant (fun o => (pad (G p.1 o)).1) (x p.1) p.2.1) fun q => (p.2.2 q.1).2.2 q.2)
      have second := Indist.law_prod
        (X := fun p : Adv × Gb.Ω × _ => Ψ p.1 (Gb.gb p.2.1 (tab p.1, plant₂ (act p.1.1) (x p.1.1) p.2.2)))
        (Y := fun p : Adv × Gb.R => Ψ p.1 (p.2, Gb.ev (x p.1.1, act p.1.1, p.2) + B.keyEntries (tab p.1, x p.1.1)))
        fun p => (Gb.sim (tab p) (x p.1) (act p.1)).map_proj (f := Ψ p) (by fun_prop)
      rw [← law_equiv e₂]
      refine (Coord.Planted.trans second ?_).congr fun p =>
        Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (funext fun a => ?_)
      rotate_left
      · exact congrArg (fun T => Gb.gb p.2.1 (tab p.1, T)) (funext₂ fun o b => apply_plant₂ Prod.snd ..)
      · cases a with
        | inl o => exact funext fun b => (apply_plant₂ Prod.fst ..).trans (congrFun₂ (Coord.plant_two ..).symm o b)
        | inr q => rfl
      -- once the node and the rows are fixed, the positions are independent
      rw [law_right_comm, law_prod]
      refine Coord.Planted.mix fun ⟨ξ, r⟩ => ?_
      refine Coord.Planted.glue (c₀ := .two B.Wd)
        (fun θ => LockSig.planted_masked hmask (fun c => I (θ, c)) ((n ξ).at θ) (B.cell (x ξ) θ))
        (F := fun o => (((E ξ, fun d => (n ξ d).2), (r, Gb.ev (x ξ, act ξ, r) + fun θ => (o θ).1), fun θ => (o θ).2) :
          Out σ Gb))
        (by fun_prop) (fun o => (pad (G ξ o)).1) (x ξ) fun o y hy => ?_
      have ans (θ) : (fun q => P ((queries σ).point (Sum.elim (x ξ) fun p => y p.1 p.2) ⟨θ, q⟩)) =
          fun q => P (σ.Q.point (fun a => y θ (.inr a)) q) := funext fun q => congrArg P (Queries.point_lift ..)
      simp only [entries, opened, nodeEntries, Sum.elim_inl, Sum.elim_inr, ans, hy, hG, act]
      simp only [hx]
      simp only [← add_assoc, LinearBits.add_self, zero_add, implies_true, and_self]
    · refine .prodMk (.prodMk (by fun_prop) <| (IsShift.const _).prodMk <| .pi fun θ => .pi fun c =>
        .add_const (((I _).shift _).comp <| .prodMk ?_ (.const _)) _) (.const _)
      unfold Shares.at
      fun_prop
    · refine .prodMk (.prodMk (.const _) <| .prodMk ((Gb.shift _ _).map (f := Prod.snd) (.snd .id)) (.const _))
        (.pi fun o => ?_)
      cases o with
      | inl o => exact .pi fun b => .comp (.fst .id) (.entry o b)
      | inr q => exact .const _

end Top

end Deal

end Pke.Kdm

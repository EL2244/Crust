import NoAdvice.Shifts.Indices

/-! # The circuits of the encrypted tables

The scheme needs only the shape of the two circuits. The reduction needs their gates, from which it computes the tables
on the edges and the values of the wires. The circuits are evaluated level by level and never expanded, so their depth
does not enter an exponent. This is Lemma 19.5(c) of the paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree}

section Layered
variable {Q I W ι A : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (I a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)]
  [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

theorem ptime_gate {σ : ∀ a, ι a → Option (W a) × Option (W a)} {f : ∀ a, ι a → Q a ⊕ F2} (hW : Unif.Listed e W)
    (hσ : PTime e σ) (hf : PTime e f) (inj : ∀ a, (σ a).Injective) : PTime e fun a => Shift.gate (σ a) (f a) := by
  have := hσ.extend inj hf (g := fun _ _ => .inr 0) (by ptime)
  exact .lam hW.option (.lam (by ptime) (this.weaken.weaken.app _ _ (PTime.var.weaken.pair .var)))

variable [∀ a, Finite (Q a)] [∀ a, Finite (I a)] [∀ a, Coded (A a)] [∀ a, CommRing (A a)] [∀ a, Algebra F2 (A a)]
  {Γ : ∀ a, BiasedNoise.Layered (Q a) (I a) (W a)} {ρ : ∀ a, Q a → A a} {c : ∀ a, I a → A a} {n : α → ℕ}

theorem ptime_coefVal (add : PAdd e A) (mul : PMul e A) (hΓ : PTime e fun a => (Γ a).coef (n a)) (hρ : PTime e ρ) :
    PTime e fun a => (Γ a).coefVal (ρ a) (n a) := by
  have := hΓ.listed
  refine PTime.congr (f := fun a w x y => ((Γ a).coef (n a) w x y).elim (ρ a) fun b => if b = 1 then 1 else 0)
    (by ptime) fun a => funext₃ fun w x y => congrArg (Sum.elim _ · _) (funext fun b => ?_)
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp

/-- A layered circuit with computed gates is evaluated in polynomial time. -/
theorem ptime_wireValues (add : PAdd e A) (mul : PMul e A) (inp : PTime e fun a => (Γ a).inp)
    (hΓ : PTime (ext e fun _ => ℕ) fun p => (Γ p.1).coef p.2) (hρ : PTime e ρ) (hc : PTime e c) (hn : PTime e n) :
    PTime e fun a => (Γ a).val (ρ a) (c a) (n a) := by
  have hW := inp.listed
  have := ptime_coefVal (Γ := fun p : Σ _ : α, ℕ => Γ p.1) (add.pull _ ptree_ext) (mul.pull _ ptree_ext) hΓ hρ.weaken
  exact .recurrence (σ := fun a => (Γ a).val (ρ a) (c a))
    (f := fun a i v w => ∑ x, ∑ y, (Γ a).coefVal (ρ a) i w x y * (x.elim 1 v * y.elim 1 v))
    (.pi hW (add.bounded.pull _ ptree_ext)) (fun _ _ _ => rfl) hn
    (show PTime e fun a w => c a ((Γ a).inp w) by ptime) (by ptime)

end Layered

variable {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] [∀ a, Coded (S a).Pb]

/-- The two circuits are computed, with their gates. -/
structure UParts (e : α → Unif.Tree) (Γ : ∀ a, (S a).Circ) : Prop where
  engine : UEngine e S
  shape : Time.UCirc e Γ
  bits : Unif.Listed e fun a => (S a).Pb
  κ : PTime e fun a => (S a).κ
  π : PTime e fun a => (S a).π
  e₀ : PTime e fun a => (Γ a).e₀
  d : PTime e fun a => (Γ a).d
  top : PTime e fun a => (Γ a).top
  labels : PTime (ext e fun _ => ℕ) fun p => (Γ p.1).dc.coef p.2
  pad : PTime (ext e fun _ => ℕ) fun p => (Γ p.1).pad.coef p.2

namespace UParts
variable {Γ : ∀ a, (S a).Circ} (h : UParts e Γ) {l : ∀ a, Leaf (S a).toSetting} {b : ∀ a, Fin (S a).t → F2}
  {δ : ∀ a, (S a).Data} {n : α → ℕ} {g : ∀ a, Wire (S a).toSetting}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UParts e' fun a => Γ (φ a) :=
  ⟨h.engine.pull φ hφ, ⟨h.shape.dcInp.pull φ hφ, h.shape.padInp.pull φ hφ,
    h.shape.out.pull _ (hφ.ext_map fun a => (S a).V × Fin ((S a).R + 2) × Fin (S a).κ), h.shape.v₀.pull φ hφ⟩,
    h.bits.pull φ hφ, h.κ.pull φ hφ, h.π.pull φ hφ, h.e₀.pull φ hφ, h.d.pull φ hφ, h.top.pull φ hφ,
    h.labels.pull _ (hφ.ext_map fun _ => ℕ), h.pad.pull _ (hφ.ext_map fun _ => ℕ)⟩

theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UParts (ext e ι) fun p => Γ p.1 := h.pull _ ptree_ext

@[ptime] theorem inp (hl : PTime e l) : PTime e fun a => ((S a).circ (Γ a) (l a) (b a)).inp := by
  have engine := h.engine
  obtain ⟨_, _, _, _⟩ := h.shape
  have := engine.ledger.setting.slotWires
  refine .lam this ?_
  dsimp only [Engine.circ, Parts.slot, Parts.keyWire]
  ptimes

/-- The circuit that decrypts a slot is put together from the gates of the two circuits. -/
theorem gates (hl : PTime e l) (hb : PTime e b) (hn : PTime e n) :
    PTime e fun a => ((S a).circ (Γ a) (l a) (b a)).coef (n a) := by
  obtain ⟨engine, ⟨_, _, _, _⟩, _, _, _, _, _, _, _, _⟩ := h
  have := engine.ledger.setting.slotWires
  refine .lam this ?_
  dsimp only [Engine.circ, Parts.slot, Parts.keyWire]
  unfold Shift.copy
  have selAt {W₀ W₁ t} (n) : (SlotW.selAt n : Option (SlotW W₀ W₁ t)) = if n = 0 then none else some .sel := by
    cases n <;> rfl
  simp only [selAt, Sum.map, Function.comp_def, id]
  unfold tails
  ptimes [ptime_gate]
  -- It remains to see that each gate lists its pairs of wires without repetition.
  all_goals first
    | exact fun _ => tails_injective fun _ _ h => by simpa using h
    | exact fun _ _ _ _ => rfl
    | (intro _ x y h; cases x <;> cases y <;> simp_all)

theorem pub (hδ : PTime e δ) (hl : PTime e l) (hb : PTime e b) : PTime e fun a => (S a).pub (δ a) (l a) (b a) := by
  obtain ⟨engine, -, _, -, _, -⟩ := h
  unfold Engine.pub; shift_time engine

@[ptime] theorem coefVal (hδ : PTime e δ) (hl : PTime e l) (hb : PTime e b) (hn : PTime e n) :
    PTime e fun a => ((S a).circ (Γ a) (l a) (b a)).coefVal ((S a).pub (δ a) (l a) (b a)) (n a) :=
  have := h.engine.points
  ptime_coefVal (by ptime) (by ptime) (h.gates hl hb hn) (h.pub hδ hl hb)

theorem val {c : ∀ a, (S a).Vec} (hδ : PTime e δ) (hc : PTime e c) (hl : PTime e l) (hb : PTime e b) (hn : PTime e n) :
    PTime e fun a => ((S a).circ (Γ a) (l a) (b a)).val ((S a).pub (δ a) (l a) (b a)) (fun v _ => c a v) (n a) :=
  have := h.engine.points
  have := hc.listed
  ptime_wireValues (by ptime) (by ptime) (h.inp hl) (h.weaken.gates hl.weaken hb.weaken .var) (h.pub hδ hl hb)
    (by ptime) hn

@[ptime] theorem coef {d : ∀ a, Edge (S a).toSetting} (hδ : PTime e δ) (hg : PTime e g) (hd : PTime e d) :
    PTime e fun a => (S a).coef (Γ a) (δ a) (g a) (d a) := by
  have engine := h.engine
  refine PTime.congr (f := fun a => match g a, d a with
    | .node .., .first _ | .node .., .prod .. => 1
    | .leaf l, .vec b => if l.sel.Cube b then 1 else 0
    | .slot l b n w, .pair x y =>
      if n = 0 then 0 else ((S a).circ (Γ a) l b).coefVal ((S a).pub (δ a) l b) (n - 1) w x y
    | _, _ => 0) (by shift_time engine) fun a => ?_
  rcases g a with _ | _ | ⟨_, _, _ | _, _⟩ <;> cases d a <;> rfl

@[ptime] theorem spread {π : ∀ a, Payee (S a).toSetting} (hδ : PTime e δ) (hg : PTime e g) (hπ : PTime e π) :
    PTime e fun a => (S a).spread (Γ a) (δ a) (g a) (π a) := by
  have engine := h.engine
  have := ULedger.edges engine.ledger
  have : PTime (ext e fun a => Edge (S a).toSetting) fun p => (g p.1).kid p.2 :=
    .lam (.const _) (by ptime)
  have input : PTime e fun a => match g a with
    | .slot l b n w => if n = 0 then some (((S a).circ (Γ a) l b).inp w) else none
    | _ => none := by ptimes
  refine (input.optionElim (b := fun a => ∑ d with π a = .pair ((g a).kid d), (S a).coef (Γ a) (δ a) (g a) d)
    (f := fun a v => if π a = .sel (.bit v) then 1 else 0) (by shift_time engine) (by shift_time engine)).congr
    fun a => ?_
  rcases g a with _ | _ | ⟨_, _, _ | _, _⟩ <;> rfl

end UParts

end NoAdvice.Shifts

import NoAdvice.Shifts.Batches
import NoAdvice.Shifts.Wires
import NoAdvice.Shifts.Routing
import NoAdvice.Shifts.AnyRoute
import NoAdvice.Method.Private

/-! # The polynomials of the error terms

What is owed at a position is a sum of explicit terms. The reduction splits it among the error terms by linear algebra,
and repeats this a constant number of times. These are Lemmas 19.4 and 19.5(b) of the paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical

reuse Pke.IndependentFactors.Shift.Engine in ThreeXors.IndependentFactors.Shifts.Windows.MovingTermsToInputs :
  isSel_candSel

/-- The pass and the two wires of a final table of a tree. -/
def treeFinal {T : Setting} (φ : Final T) : Option (ℕ × (Bool → Option (Wire T))) :=
  match φ.chain, φ.pay with
  | .tree j _, .pair g => some (j.1, g)
  | _, _ => none

theorem rideAt_eq (S : Engine) (φ : S.Fn) (b) : S.rideAt φ.1 b = (treeFinal φ.1).elim 0 fun x => ∑ e, ∑ e',
    if b = ⟨.inp, 0, max x.1 1 + 1, fun _ => φ.1.g,
      .sel ((tame (S.candSel (x.2 false))).both e (tame (S.candSel (x.2 true))) e')⟩
    then S.cand (x.2 false) e * S.cand (x.2 true) e' else 0 := by
  obtain ⟨⟨_ | _ | ⟨j, _⟩ | _, _, g | _, _, _⟩, hφ⟩ := φ <;> try rfl
  simp only [Engine.rideAt, treeFinal, Option.elim_some, fun a => tame_eq (isSel_candSel hφ.pay a) j.2.le]

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {S : α → Engine} [∀ a, (S a).toSetting.IsCoded]
  {b : ∀ a, Bin (S a).toSetting}

namespace UEngine
variable (h : UEngine e S) {x : ∀ a, (S a).Pl} {l : ∀ a, Noise.Lane (S a).p} {V : α → Noise.Sym}
  {g : ∀ a, Option (Wire (S a).toSetting)} {d : ∀ a, (S a).Ent}
include h

theorem ents : Unif.Listed e fun a => (S a).Ent := h.allDebts.sum h.finals

@[ptime] theorem entUse (hd : PTime e d) : PTime e fun a => (S a).entUse (d a) := by
  have := h.ledger.setting.consts
  have : PTime e fun a => (0 : Multiset (S a).Cl) := (PTime.nil).multisetCoe
  have : Unif.Listed e fun a => (S a).p.Ix := by
    obtain ⟨p, eq⟩ := h.ledger.setting.consts.fixed
    have const : ∀ q : α → Consts, (q = fun _ => p) → Unif.Listed e fun a => (q a).Ix := by
      rintro _ rfl; exact .const _
    exact const _ eq
  have : PTime e fun a => (0 : (S a).p.Ix → ℕ) := .lam this (.const 0)
  unfold Engine.entUse Final.use; ptime

@[ptime] theorem bin (hd : PTime e d) : PTime e fun a => (S a).bin (d a) := by unfold Engine.bin; ptime

@[ptime] theorem plantedLeg (hx : PTime e x) : PTime e fun a => (x a).leg := by unfold Engine.Pl.leg; ptime

@[ptime] theorem plantedWire (hx : PTime e x) : PTime e fun a => (x a).wire := by unfold Engine.Pl.wire; ptimes

@[ptime] theorem plantedOther (hx : PTime e x) : PTime e fun a => (x a).other := by unfold Engine.Pl.other; ptime

@[ptime] theorem plantedFactor (hx : PTime e x) : UPoly e fun a => (x a).factor :=
  .ite (by ptime) (.one h.points) (h.ex (by unfold Engine.key; ptime) (by ptime) fun _ => Nat.sub_le ..)

@[ptime] theorem laneCells (hl : PTime e l) (hV : PTime e V) : UPoly e fun a => (S a).cells (l a) (V a) := by
  unfold Engine.cells; shift_time h

@[ptime] theorem shiftP : UPoly e fun a => (S a).shiftP := by unfold Engine.shiftP; shift_time h

@[ptime] theorem cand {z : α → F2} (hg : PTime e g) (hz : PTime e z) : UPoly e fun a => (S a).cand (g a) (z a) :=
  .optionElim (by ptime) (by shift_time h)
    (h.weaken.ex (by ptime) (by ptime) fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..))

@[ptime] theorem candSel (hg : PTime e g) : PTime e fun a => (S a).candSel (g a) := by
  have empty (T : Setting) : (⟨∅, 0⟩ : Sel T) = .ofOnes ∅ ∅ := congrArg _ (funext fun _ => by simp)
  simp only [Engine.candSel, empty]; ptime

@[ptime] theorem rideAt {φ : ∀ a, (S a).Fn} (hφ : PTime e φ) (hb : PTime e b) :
    UPoly e fun a => (S a).rideAt (φ a).1 (b a) := by
  have : PTime e fun a => treeFinal (φ a).1 := by unfold treeFinal; ptimes
  simp only [rideAt_eq]; shift_time h

end UEngine

/-! ## A computed route -/

/-- The route keeps computed polynomials computed. -/
def URoute (e : α → Unif.Tree) (r : ∀ a, Route (S a)) : Prop :=
  ∀ ⦃α' : Type⦄ {e' : α' → Unif.Tree} (φ : α' → α) {s : ∀ a, Finset (S (φ a)).Ent} {f : ∀ a, (S (φ a)).P}
    {x : ∀ a, (S (φ a)).Ent}, (PTree e' fun a => e (φ a)) → PTime e' s → UPoly e' f → PTime e' x →
    UPoly e' fun a => (r (φ a)).split (s a) (f a) (x a)

section Spaces
variable (S : Engine) (x : S.Ent)

/-- The window of all the factors of an error term, and the further window of its coefficients. -/
def factorWindow : Finset S.X := x.elim (fun d => S.A.cset d.1.1.Y ∪ S.beSet d.1.1) fun φ => φ.1.x.set S.σ
def coeffWindow : Finset S.X := x.elim (fun d => S.muSet d.1.1) fun _ => ∅

/-- The monomials that an error term allows. -/
def Allows (m : S.F.Node →₀ ℕ) : Prop :=
  (∀ ν ∈ m.support, (S.Before (S.entUse x).pass ν.1.1 ∧ S.Admits (S.entUse x) ν.1.1) ∧ factorWindow S x ⊆ S.F.win ν) ∧
    x.elim (fun d => S.F.symbols.type m = d.1.1.use.kind.TM) fun _ => True

open MvPolynomial in
/-- The space of an error term is described monomial by monomial. -/
theorem mem_space (f : S.P) :
    f ∈ S.Sp x ↔ ∀ m, f.coeff m ≠ 0 → Allows S x m ∧ f.coeff m ∈ Bl (factorWindow S x ∪ coeffWindow S x) := by
  have admitted : f ∈ S.admitted (S.entUse x) ↔ ∀ m, f.coeff m ≠ 0 → ∀ ν ∈ m.support,
      S.Before (S.entUse x).pass ν.1.1 ∧ S.Admits (S.entUse x) ν.1.1 :=
    (mem_supported (p := f)).trans
      ⟨fun h m ne ν mem => h ((mem_vars_iff_mem_support ν).2 ⟨m, mem_support_iff.2 ne, mem⟩), fun h ν mem =>
        let ⟨m, ne, mem⟩ := (mem_vars_iff_mem_support ν).1 mem
        h m (mem_support_iff.1 ne) ν mem⟩
  refine Submodule.mem_inf.trans ((and_congr_left' admitted).trans ?_)
  cases x <;> exact ⟨
    fun h m ne => ⟨⟨fun ν mem => ⟨h.1 m ne ν mem, (h.2 m ne).1 ν mem⟩, (h.2 m ne).2.2⟩, (h.2 m ne).2.1⟩,
    fun h => ⟨fun m ne ν mem => ((h m ne).1.1 ν mem).1,
      fun m ne => ⟨fun ν mem => ((h m ne).1.1 ν mem).2, (h m ne).2, (h m ne).1.2⟩⟩⟩

end Spaces

/-- **The summands can be computed** (Lemma 19.4). -/
theorem UEngine.exists_routes (h : UEngine e S) : ∃ ρ : α → Routes, URoute e fun a => ρ a (S a) := by
  have window : PTime (ext e fun a => (S a).Ent) fun p => factorWindow (S p.1) p.2 := by unfold factorWindow; ptime
  obtain ⟨r, mem, sum, time⟩ := exists_routing (e := e) (Sp := fun a => (S a).Sp) (emb := fun a => (S a).emb)
    (vars := fun a x => x.elim (fun d => d.1.2.filterMap fun ν =>
      if h : (S a).IsRoot ν.1 then some (⟨ν.1, h⟩, ν.2) else none) fun _ => [])
    (fun a => mem_space (S a)) (fun a x f => by
      obtain d | φ := x
      swap
      · rfl
      refine congrArg (fun l : List (S a).P => f * l.prod) ?_
      have roots : ∀ ν ∈ d.1.2, (S a).IsRoot ν.1 := fun ν mem =>
        (d.2.node ν mem).1.mono (Nat.le_succ_of_le d.2.head.use.pass)
      dsimp only [Sum.elim_inl]
      generalize d.1.2 = l at roots
      induction l with
      | nil => rfl
      | cons ν l ih =>
        have root := roots ν List.mem_cons_self
        simp only [List.filterMap_cons, dite_eq_left root, List.map_cons, Ledger.sym,
          ← ih fun ν mem => roots ν (List.mem_cons_of_mem _ mem)])
    h.points h.ents (by ptime) (by
      have before : PDec (ext (ext e fun a => (S a).Ent) fun p => Root (S p.1).toSetting) fun q =>
          (S q.1.1).Before ((S q.1.1).entUse q.1.2).pass q.2 :=
        (h.weaken.weaken.ledger.fewBefore_of (by ptime) fun q => by
          obtain ⟨⟨_, d | _⟩, _⟩ := q
          exacts [Nat.le_succ_of_le d.2.head.use.pass, le_rfl]).dec .var
      have cl : PTime (ext e fun a => (S a).F.Node) fun p => (S p.1).F.cl p.2 :=
        h.weaken.ledger.setting.nodeCl (PTime.var.fst.subtypeVal.pair PTime.var.snd)
      simp only [Allows, Symbols.type, toMultiset_exponents, mem_support_exponents, Multiset.map_coe, Forest.symbols]
      ptime)
    (by have := h.points; unfold coeffWindow Ledger.muSet; ptime [USystem.meet])
  refine ⟨fun a => Function.update (fun _ => default) (S a) ⟨r a, mem a, sum a⟩, ?_⟩
  simp only [Function.update_self]
  exact fun _ _ => time

/-! ## The fixed point -/

variable [∀ a, Coded (S a).Pb] {μ : ∀ a, Print (S a) 0 1} [∀ a u ty y, Coded (((μ a).maps u ty).K y)]
  {Γ : ∀ a, (S a).Circ} {O : ∀ a, Owed (S a).toSetting} {k : ∀ a, (S a).FKey} {κ : ∀ a, (μ a).SKey}
  {δ : ∀ a, (S a).Data} {ρ : α → Routes}

theorem uPoly_birth (hΓ : UParts e Γ) (hδ : PTime e δ) (hb : PTime e b) :
    UPoly e fun a => (S a).birth (Γ a) (δ a) (b a) := by
  have engine := hΓ.engine
  have := engine.planted
  unfold Engine.birth Engine.birthBin; shift_time engine

/-- **The polynomials of all the error terms are computed** from the keys and the public tables (Lemma 19.5(b)). They
are the result of 2R + 4 rounds, where R is a constant, and one round keeps computed polynomials computed. -/
theorem uPoly_datum (h : UPrint e μ) (hΓ : UParts e Γ) (hρ : URoute e fun a => ρ a (S a))
    (hO : UPoly (ext e fun a => Bin (S a).toSetting) fun p => (S p.1).start (O p.1) p.2) (hk : PTime e k)
    (hκ : PTime e κ) (hδ : PTime e δ) : UPoly (ext e fun a => (S a).Ent) fun p =>
      Routed.Print.datum (ρ p.1) (μ p.1) (Γ p.1) (O p.1) (k p.1) (κ p.1) (δ p.1) p.2 := by
  have engine := h.engine
  have := engine.ents
  have := engine.finals
  have bin := engine.weaken.bin (PTime.var (ι := fun a => (S a).Ent))
  refine .of_bounded (f := fun (p : Σ a, (S a).Ent) i =>
    (Routed.Print.step (ρ p.1) (μ p.1) (Γ p.1) (O p.1) (k p.1) (κ p.1) (δ p.1))^[i] 0 p.2) (by ptime)
    (engine.weaken.ledger.setting.low (2 * ·.R + 4) fun _ => le_rfl) fun i => ?_
  induction i with
  | zero => exact .zero
  | succ i ih =>
    obtain ⟨A, eq⟩ : ∃ A : ∀ a, (S a).Ent → (S a).P,
      ∀ a, (Routed.Print.step (ρ a) (μ a) (Γ a) (O a) (k a) (κ a) (δ a))^[i] 0 = A a := ⟨_, fun _ => rfl⟩
    simp only [Function.iterate_succ_apply', eq] at ih ⊢
    clear eq
    refine hρ Sigma.fst ptree_ext (by unfold Engine.ents; ptime)
      ((((uPoly_birth hΓ.weaken hδ.weaken bin).add
        (hO.pull (fun p : Σ a, (S a).Ent => ⟨p.1, (S p.1).bin p.2⟩) (ptree_ext.node bin))).add ?_).add ?_) .var
    · unfold Engine.nextBin Engine.dataOf
      have := engine.uses
      have := engine.points
      ptime [UPrint.rest]
    · shift_time engine

end NoAdvice.Shifts

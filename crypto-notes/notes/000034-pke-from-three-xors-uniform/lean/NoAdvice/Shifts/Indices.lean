import NoAdvice.Shifts.Notions
import NoAdvice.Shifts.Polynomials

/-! # The indices of the first component

Three XORs already lists the roots, error terms and wires of the reduction, because the scheme needs their windows. Here
we collect these listings, and add the few things that only the reduction needs: positions, and values of selectors.
This is Lemma 19.3(a) to (c) of the paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Pke.IndependentFactors.Shift Unif Classical

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree}

/-! ## Selectors and positions -/
section Setting
variable {T : α → Setting} [∀ a, (T a).IsCoded] {s s' : ∀ a, Sel (T a)}

instance {T : Setting} [T.IsCoded] : Coded (Bin T) :=
  .comap (fun b => (b.chain, b.level, b.pass, b.slot, b.pay)) fun b b' h => by
    cases b; cases b'; simpa using h

@[ptime] theorem ptime_bin {f : ∀ a, Fam (T a).R} {l i : α → ℕ} {σ : α → Noise.Slot} {π : ∀ a, Payee (T a)}
    (hf : PTime e f) (hl : PTime e l) (hi : PTime e i) (hσ : PTime e σ) (hπ : PTime e π) :
    PTime e fun a => Bin.mk (f a) (l a) (i a) (σ a) (π a) := hf.pair (hl.pair (hi.pair (hσ.pair hπ)))
@[ptime] theorem ptime_binPay {b : ∀ a, Bin (T a)} (h : PTime e b) : PTime e fun a => (b a).pay :=
  (PTree.snd h).snd.snd.snd

/-- A selector is written as the list of the points at which it is 1. -/
@[ptime] theorem ptime_selValue {c : ∀ a, (T a).Vec} (hs : PTime e s) (hc : PTime e c) :
    PTime e fun a => (s a).f (c a) := by
  have ones : PTime e fun a => (s a).ones := (PTree.snd hs).snd
  have := hc.listed
  refine PTime.congr (f := fun a => if (if (s a).Local then fun v => if v ∈ (s a).S then c a v else 0 else c a) ∈
    (s a).ones then (1 : F2) else 0) (by ptime) fun a => ?_
  have bit (x : F2) : x = if x = 1 then 1 else 0 := by rcases F2.eq_zero_or_one x with h | h <;> simp [h]
  refine (bit _).trans (if_congr ?_ rfl rfl)
  by_cases h : (s a).Local
  · rw [ite_eq_left h]
    show _ ↔ Obf.restrictTo (s a).S (c a) ∈ _
    simp [Sel.ones, Obf.restrictTo_mem_cube, ← h (c a)]
  · simp [Sel.ones, h]

/-- The selector s if it reads few bits, as all valid selectors do. -/
def tame {T : Setting} (s : Sel T) : Sel T := if s.S.card ≤ T.t ∧ s.Local then s else .ofOnes ∅ ∅

theorem tame_small {T : Setting} (s : Sel T) : (tame s).S.card ≤ T.t ∧ (tame s).Local := by
  unfold tame
  split_ifs with h
  exacts [h, ⟨Nat.zero_le _, Sel.local_ofOnes _ _⟩]

/-- The conjunction of two selectors reads few bits, so its table can be written down. -/
@[ptime] theorem ptime_both {x y : α → F2} (h : USetting e T) (hs : PTime e s) (hx : PTime e x) (hs' : PTime e s')
    (hy : PTime e y) : PTime e fun a => (tame (s a)).both (x a) (tame (s' a)) (y a) := by
  have time {s : ∀ a, Sel (T a)} (hs : PTime e s) : PTime e fun a => tame (s a) := by unfold tame; ptime
  replace hs := time hs
  replace hs' := time hs'
  clear time
  obtain ⟨k, le⟩ := h.low (i := fun a => (T a).t) (fun p => 2 ^ (p.R + 3)) fun _ => le_rfl
  have cube := PTime.cube h.bits ((Sel.ptime_S hs).union (Sel.ptime_S hs')) fun a =>
    (Finset.card_union_le ..).trans (Nat.add_le_add ((tame_small _).1.trans (le a)) ((tame_small _).1.trans (le a)))
  refine (Sel.ptime_ofOnes ((Sel.ptime_S hs).union (Sel.ptime_S hs')) (cube.finsetFilter
    (p := fun a b => (tame (s a)).f b = x a ∧ (tame (s' a)).f b = y a) (by ptime))).congr fun a => ?_
  have same {t : Sel (T a)} (h : t.Local) {U} (sub : t.S ⊆ U) (c) : t.f (Obf.restrictTo U c) = t.f c := by
    rw [h, h c]
    exact congrArg t.f (funext fun v => by by_cases m : v ∈ t.S <;> simp [Obf.restrictTo, m, @sub v])
  refine congrArg (Sel.mk _) (funext fun c => if_congr ?_ rfl rfl)
  simp only [Finset.mem_filter, Obf.restrictTo_mem_cube, true_and, same (tame_small _).2 Finset.subset_union_left,
    same (tame_small _).2 Finset.subset_union_right]

@[ptime] theorem ptime_places {U : ∀ a, Finset (T a).V} {i : ∀ a, Fin (T a).t} (h : USetting e T) (hU : PTime e U)
    (hi : PTime e i) : PTime e fun a => places (U a) (T a).t (i a) :=
  PTime.getElem? (h.order.pull _ hU.ptree_ext) hi.finVal

@[ptime] theorem ptime_selVec {b : ∀ a, Fin (T a).t → F2} (h : USetting e T) (hs : PTime e s) (hb : PTime e b) :
    PTime e fun a => (s a).vec (b a) := by unfold Sel.vec; ptime

@[ptime] theorem ptime_selAt {c : ∀ a, (T a).Vec} (h : USetting e T) (hs : PTime e s) (hc : PTime e c) :
    PTime e fun a => (s a).at (c a) := by unfold Sel.at; ptime

/-- The two kinds of payees. -/
def payeeCases {T : Setting} : Payee T → (Bool → Option (Wire T)) ⊕ Sel T
  | .pair g => .inl g
  | .sel s => .inr s

@[ptime] theorem ptime_payeeCases {π : ∀ a, Payee (T a)} (h : PTime e π) : PTime e fun a => payeeCases (π a) := by
  unfold payeeCases; ptimes

@[ptime] theorem ptime_symSlot {l : ∀ a, Noise.Lane (T a).p} {V : α → Noise.Sym} (h : USetting e T) (hl : PTime e l)
    (hV : PTime e V) : PTime e fun a => (V a).slot (T a).me (l a) :=
  .constCases (f := fun (V : Noise.Sym) a => V.slot (T a).me (l a))
    (fun V => by cases V <;> simp only [Noise.Sym.slot, Noise.Sym.frame] <;> ptime) hV

end Setting

/-! ## Listings -/

/-- The data of the first component are computed, and tables have polynomial length. -/
structure UEngine (e : α → Unif.Tree) (S : α → Engine) [∀ a, (S a).toSetting.IsCoded] : Prop where
  ledger : ULedger e fun a => (S a).toLedger
  points : Unif.Listed e fun a => (S a).X → F2

namespace UEngine
variable {S : α → Engine} [∀ a, (S a).toSetting.IsCoded] (h : UEngine e S) {u : ∀ a, (S a).Us}
  {r : ∀ a, Root (S a).toSetting}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UEngine e' fun a => S (φ a) :=
  ⟨h.ledger.pull φ hφ, h.points.pull φ hφ⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UEngine (ext e ι) fun p => S p.1 := h.pull _ ptree_ext
theorem restrict {c : α → Prop} : UEngine (sub e c) fun p => S p.1 := h.pull _ ptree_sub

attribute [ptime] ledger

theorem fewRoots : UFew e fun a => (S a).IsRoot := h.ledger.fewBefore_of h.ledger.setting.R.succ fun _ => le_rfl

@[ptime] theorem isRoot (hr : PTime e r) : PDec e fun a => (S a).IsRoot (r a) := h.fewRoots.dec hr

@[ptime] theorem rootWin {r : ∀ a, (S a).Rt} (hr : PTime e r) : PTime e fun a => (S a).F.rootWin (r a) :=
  h.ledger.rootWin_of hr.subtypeVal fun a => (r a).2

@[ptime] theorem win {ν : ∀ a, (S a).F.Node} (hν : PTime e ν) : PTime e fun a => (S a).F.win (ν a) :=
  ((h.rootWin hν.fst).union (h.ledger.ta (hν.fst.subtypeVal.pair hν.snd))).congr fun _ => (Ledger.win_raw ..).symm

theorem roots : Unif.Listed e fun a => (S a).Rt := h.fewRoots.listed
theorem uses : Unif.Listed e fun a => (S a).Us := ULedger.uses h.ledger
theorem inputs : Unif.Listed e fun a => (S a).In := ULedger.inputs h.ledger
theorem finals : Unif.Listed e fun a => (S a).Fn := h.ledger.fewFinal.listed
theorem targets (hu : PTime e u) : Unif.Listed e fun a => {y // (S a).IsTg (u a).1 y} := ULedger.targets h.ledger hu
theorem debts (hu : PTime e u) : Unif.Listed e fun a => {d // (S a).IsDebt d ∧ d.1.use = (u a).1} :=
  ULedger.debts h.ledger hu
theorem cells {j : ∀ a, (S a).Pos (u a)} (hu : PTime e u) (hj : PTime e j) :
    Unif.Listed e fun a => {ν // ∃ d : (S a).Dbt (u a), d.1.2[(j a).1]? = some ν} := ULedger.cells h.ledger hu hj
theorem cores {π : ∀ a, Noise.Plane (S a).p} {b : α → Bool} (hπ : PTime e π) (hb : PTime e b) :
    Unif.Listed e fun a => {K // (S a).IsKey (π a) (b a) K} := (h.ledger.fewKey hπ hb).listed
theorem windows {s : ∀ a, Noise.Spc (S a).p} (hs : PTime e s) : Unif.Listed e fun a => {o // (S a).A.IsIdx (s a) o} :=
  (h.ledger.setting.A.sized.fewIdx hs).listed
theorem choices (hu : PTime e u) :
    Unif.Listed e fun a => {τ : (S a).Pos (u a) → Option (S a).Ty // τ ≠ fun _ => none} := by
  have := ULedger.positions hu
  obtain ⟨k, le⟩ := ULedger.positions_le h.ledger (u := u)
  exact (Listed.pi_of_card_le this h.weaken.ledger.setting.types.option le).subtype (by ptime)

theorem allDebts : Unif.Listed e fun a => (S a).Db :=
  .of_surjective (ι := fun a => Σ u, (S a).Dbt u) (f := fun _ d => ⟨d.2.1, d.2.2.1⟩)
    (h.uses.sigma (h.weaken.debts .var)) (PTree.snd PTime.var) fun _ d => ⟨⟨⟨_, d.2.head.use⟩, d.1, d.2, rfl⟩, rfl⟩

theorem pairs : Unif.Listed e fun a => (S a).Tri :=
  ((h.ledger.fewLeaf.prod (.univ h.ledger.setting.vecs)).filter (Q := fun _ x => x.1.sel.Cube x.2) (by ptime)
    |>.congr fun _ _ => by simp).listed

theorem planted : Unif.Listed e fun a => (S a).Pl := by
  have := h.uses
  ptime [targets, cores]

end UEngine

theorem ptime_of_val {β : α → Type} [∀ a, Coded (β a)] {P : ∀ a, β a → Prop} {x : ∀ a, Subtype (P a)}
    (h : PTime e fun a => (x a).1) : PTime e x := h

/-- `ptime`, with the listings of the first component. -/
macro "shift_time" h:term:max : tactic => `(tactic| (
  have := UEngine.points $h
  have := UEngine.uses $h
  ptimes [UEngine.targets, UEngine.debts, UEngine.cells, UEngine.cores, UEngine.windows, UEngine.choices] <;>
    try (refine ptime_of_val ?_; ptime)))

end NoAdvice.Shifts

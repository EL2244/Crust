import Join.FourSlotCloses
/-! The layout of the node's body. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.NarrowNodeRig
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car
variable {B K' K ι : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
namespace Tow
variable (T : Tow B K' K ι) (p : Co K)
def tags (V : Type) (t : ℕ) : List (V ⊕ B) := List.ofFn fun i => .inr (T.tag t i)
def both (X : Type) (t : ℕ) : Tw T.Z X :=
  (List.ofFn fun o => .inl (.inr (false, o))) ++ (List.ofFn fun o => .inl (.inr (true, o))) ++ T.tags _ t
theorem both_eq {X : Type} (t) (d : X → B) (x : Hv T.Z × Hv T.Z) :
    spell (Sum.elim d fun z => cond z.1 x.2 x.1 z.2) (T.both X t) = T.pair t x := by
  simp only [spell, both, tags, pair, List.map_append, List.map_ofFn]; rfl
theorem both_all (X : Type) (t z) : .inl (.inr z) ∈ T.both X t := by
  obtain ⟨_ | _, o⟩ := z <;> simp only [both, List.mem_append, List.mem_ofFn]
  exacts [.inl (.inl ⟨o, rfl⟩), .inl (.inr ⟨o, rfl⟩)]
noncomputable def b0 : T.car.Body := ⟨(), default, default, default, default, default⟩
noncomputable abbrev kit0 := T.kit p 0 fun _ _ _ _ => T.b0
noncomputable def bytes : Bytes (T.kit0 p).sys T.Z :=
  ⟨id, Equiv.refl _, fun _ => rfl, fun _ k => T.both _ (20 + k), fun _ _ x => (T.both_eq _ _ x).symm,
    fun _ _ => T.both_all _ _⟩
abbrev X := Σ i : Fin 8, Fin (len i)
def row {α : Type} (d : X → α) (i : ℕ) : List α := if h : i < 8 then List.ofFn fun n => d ⟨⟨i, h⟩, n⟩ else []
theorem row_len {α : Type} (d : X → α) (i) : (row d i).length = len i := by
  unfold row; split_ifs with h
  · simp
  · unfold len; split <;> first | omega | rfl
noncomputable def sy (V : Type) (i : Fin 8) : (X ⊕ V → B) →ₗ[B] ℕ → B :=
  LinearMap.pi fun n => if h : n < len i then LinearMap.proj (.inl ⟨i, n, h⟩) else 0
theorem tx_row {V : Type} (u : X ⊕ V → B) (i : Fin 8) : tx (row (u ∘ .inl) i) = sy V i u := funext fun n => by
  simp only [tx, row, dif_pos i.2, sy, LinearMap.pi_apply, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl
theorem tx_at (d : X → B) (x : X) : tx (row d x.1) x.2 = d x := by
  simp only [tx, row, dif_pos x.1.2, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos x.2.2]; rfl
attribute [irreducible] row
def ms (r : T.car.Rec) (d : X → B) (i : ℕ) (ys : List (Hv T.Z)) : T.Ms := (row d i, (r.st i).d.2.2, ys)
noncomputable def en (r : T.car.Rec) (q : Fin 32) : ℕ := let ρ := (r.st 7).ρ.2.2.2.2; finProdFinEquiv (st ρ q, ρ.2 (st ρ q))
noncomputable abbrev lay : Lay (T.bytes p) () where
  X := X
  XC := Fin (16 * 63)
  Q := Fin 32
  nP _ := 0
  cap _ := 8
  lb i := len i + 3
  lp _ _ := 0
  ln _ _ := 67
  tb _ i := row (fun x => .inl (.inl x)) i ++ T.tags _ i
  tp _ _ _ := []
  tn _ _ k := T.both _ (10 + k)
  len_eq _ _ _ := ⟨by simp [row_len, tags], rfl, by simp [both, tags]⟩
  all _ x := ⟨x.1, Nat.lt_succ_iff.mp x.1.2, .inl (List.mem_append_left _ (by
    rw [row, dif_pos x.1.2]; exact List.mem_ofFn.mpr ⟨x.2, rfl⟩))⟩
  tn_all _ _ _ := T.both_all _ _
  Range r := ∀ i ≤ 7, (r.st i).d.2.1 ≤ 8
  dep r i := (r.st i).d.2.1
  pos r i := (r.st i).d.2.2
  dep_le _ i h := h i
  σ' := 32
  ci := id
  cs r i := (r.st i).d.1
  port _ _ := ()
  root r d := T.ms r d 0
  msg := T.ms
  D_eq r d ys b _ _ l _ h0 h i _ := by
    have a : T.last (b.τ i) = T.ms r d i (ys i) := by cases i; exacts [h0, h _]
    have c : ∀ e, spell (Sum.elim d e) (row (fun x => .inl (.inl x)) i ++ T.tags (X ⊕ Bool × Fin 32) i) =
        row d i ++ List.ofFn (T.tag i) := fun e => by
      unfold row; split_ifs <;> simp only [spell, tags, List.map_append, List.map_ofFn] <;> rfl
    have f : (fun k => T.Z.call (T.both X (10 + k)) d) = fun k x => T.Z.H (T.pair (10 + k) x) :=
      by funext k x; exact congrArg T.Z.H (T.both_eq _ _ _)
    simp only [a, ms, l, Sponge.fold, f, Prod.ext_iff, and_true]
    rw [Sponge.call, c]
    exact eq_comm
  leaf d := ((), List.ofFn d)
  tl := List.ofFn .inl ++ T.tags _ 8
  leaf_eq d := by simp only [spell, tags, List.map_append, List.map_ofFn]; rfl
  all' x := List.mem_append_left _ (List.mem_ofFn.mpr ⟨x, rfl⟩)
  en := T.en
  en_inj _ _ _ _ e := (Equiv.injective _) (Subtype.ext (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext e))).1)
  en_pos r p _ := by simp only [Sys.rpos, Sum.elim_inr, Eight.pos, mem_image, mem_univ, true_and, Equiv.symm_apply_apply, en]
  top p o := ⟨0, 32 * (p / 1024 % 64) + o, by have : o.1 < 32 := o.2; show _ < 2048; omega⟩
  top_eq r d ys q _ _ _ := funext fun o => by
    have : T.en r q / 1024 < 64 := Nat.div_lt_of_lt_mul (Fin.is_lt _)
    refine Eq.trans ?_ (tx_at d _)
    simp only [Nat.mod_eq_of_lt this]
    rfl
noncomputable def enc : (T.node p 0).Enc (X ⊕ Fin 32 × Fin (16 * 63)) where
  g := po T.κ' 0 (3975 + 1) ∘ₗ sy _ 1
  P i c := T.mP i c ∘ₗ sy _ (i.castAdd 4 + 2)
  Jw := po T.κ 0 (12 + 1) ∘ₗ sy _ 5
  v n := el T.κ (8 * n) ∘ₗ sy _ 6
  g' := po (fun _ : Fin 1 => 1) 0 (3534 + 1) ∘ₗ sy _ 7
  col q i := .inr (q, finProdFinEquiv i)
  dg _ := ⟨(ClaimLayer.deg_lt_iff _ _).mpr (.inr ((po_deg _ _ 3975 _).trans_lt (show 3975 < 2 * 1640 + 696 by norm_num))),
    (po_deg _ _ 3534 _).trans (show 3534 ≤ 2 * 1640 - 1 + (2 * (127 + 1) - 1) by norm_num)⟩
  dP _ _ := ⟨po_deg _ _ _ _, (po_deg _ _ _ _).trans (by simp), po_deg _ _ _ _⟩
  dE _ := ⟨po_deg _ _ _ _, (po_deg _ _ _ _).trans (by simp), po_deg _ _ _ _, po_deg _ _ _ _⟩
theorem reads {r u ys b} (h : (T.lay p).Shows r u ys b) : (T.enc p).Reads r u b ∧ T.Lens (b.τ 7) := by
  have m : ∀ i : Fin 7, (b.m (i + 1)).1 = row (u ∘ .inl) i.succ := fun i => congrArg Prod.fst (h.m i i.2)
  have t : ∀ i : Fin 7, tx (b.m (i + 1)).1 = sy _ i.succ u := fun i => (congrArg tx (m i)).trans (tx_row u _)
  have l : ∀ i : Fin 7, (b.m (i + 1)).1.length = len (i + 1) := fun i => (congrArg List.length (m i)).trans (row_len _ _)
  refine ⟨⟨congrArg _ (t 0), fun c => ⟨congrArg _ (t 1), congrArg _ (t 2), congrArg _ (t 3), congrArg _ (t 4)⟩, congrArg _ (t 4),
    funext fun n => congrArg (el T.κ (8 * n)) (t 5), congrArg _ (t 6), fun q i => ?_⟩,
    ⟨⟨⟨⟨⟨⟨(congrArg (fun m : T.Ms => m.1.length) h.rt).trans (row_len _ _), l 0⟩, l 1⟩, l 2⟩, l 3⟩, l 4⟩, l 5⟩, l 6⟩
  have : b.col (T.en r q) = _ := congrArg Prod.snd (h.col q)
  simp only [Eight.orc, Equiv.symm_apply_apply]
  refine (congrArg (tx · _) this).trans ?_
  simp only [tx, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, dif_pos]
  rfl
noncomputable def ver : (T.lay p).Ver (gates T.N0) :=
  Lay.eight (R := T.kit0 p) (T.lay p) (N := T.node p 0) rfl (by norm_num) id (fun _ => rfl) (by simp) (T.enc p) Among.refl
    (fun _ _ _ _ _ _ h => (T.reads p h).1) (q := fun _ => True) fun _ _ _ _ _ _ h => (true_iff _).mpr (T.reads p h).2
noncomputable abbrev NN := {T.N0 with co := p.1, U := fun _ => p.2}
noncomputable def kids : Kids (T.bytes p) (T.NN p) [()] fun _ _ => True where
  lay _ := T.lay p
  ver _ := T.ver p
  r0 := ⟨(), default, fun _ => ⟨(0, 0, 0), 0, default, default⟩, 0⟩
  Cφ := Empty
  aφ _ := Empty.elim
  hφ := by simp
  W := _
  π := id
  sel w _ := w
  own _ _ _ _ _ _ _ h := congrArg _ (funext fun n => h n rfl)
  idle := (18, 1, 0)
end Tow
end LoggedLedger.NarrowNodeRig

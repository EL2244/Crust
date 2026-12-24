import SealedCellLedger.NoteBindingSupply
import Mathlib.Data.List.Dedup
/-! Exact supply, cover, and the joined theorem. -/
set_option linter.deprecated false
namespace SealedCell
open TowerField Leaf
variable {E : Env} {P : Par} {Q : Qy → Prop} {A : Nat}
structure DI0 (E : Env) (Q : Qy → Prop) (s : Led) (ns : List Note) : Prop where
  filed : ns.map (·.nf E) = s.filed
  src : ∀ N ∈ ns, Opens E Q N ∧ (N.val = 0 ∨ N.lam E ∈ s.leaves)
  pool : s.pool + ((ns.map (·.val)).sum : Nat) = ((s.leaves.map (VL E Q)).sum : Nat)
  tags : (s.leaves.map (TL E Q)).Nodup ∧ (∀ x, .inl x ∈ s.leaves.map (TL E Q) → x ∈ s.filed) ∧ ∀ t j, .inr (t, j) ∈ s.leaves.map (TL E Q) → t < s.ctx.length
def Root (E : Env) (Q : Qy → Prop) (l : List Dg) (r : Dg) : Prop := Q emptyQ ∧ ∃ f, r = tree E E.depth f 0 ∧ All Q (treeQ E E.depth f 0) ∧ ∀ i, f i ∈ l ∨ f i = ev E emptyQ
theorem Root.up {l r} (N) (h : Root E Q l r) : Root E Q (l ++ N) r := h.imp_right fun ⟨f, a, b, c⟩ => ⟨f, a, b, fun i => (c i).imp_left (List.mem_append_left _)⟩
theorem DI0.up {s ns} (I : DI0 E Q s ns) (N) : ∀ o ∈ ns, Opens E Q o ∧ (o.val = 0 ∨ o.lam E ∈ s.leaves ++ N) := fun o m => (I.src o m).imp_right fun z => z.imp_right (List.mem_append_left _)
/-- V values leaves, U marks them unspent -/
structure Exact (E : Env) (Q : Qy → Prop) (s : Led) : Prop where
  once : s.filed.Nodup
  uniq : s.leaves.Nodup
  pool : ∃ (V : Dg → Nat) (U : Dg → Bool), s.pool = (((s.leaves.filter U).map V).sum : Nat) ∧
    (∀ N, Opens E Q N → V (N.lam E) = N.val ∧ (U (N.lam E) = true ↔ N.nf E ∉ s.filed)) ∧ ∀ y, U y = false → ∃ N, Opens E Q N ∧ N.lam E = y ∧ N.nf E ∈ s.filed
  /-- a filed nf of a valued note names a leaf -/
  real : ∀ N, Opens E Q N → N.nf E ∈ s.filed → N.val = 0 ∨ N.lam E ∈ s.leaves
section
variable (J : Inj E Q)
include J
theorem mint_loc {t} (ht : t < 2 ^ 64) : ∀ j (m : List (Nat × Dg)), j + m.length ≤ 16 → (∀ x ∈ m, x.1 < 2 ^ 51) → All Q (mintQ t j m) →
    (((mintQ t j m).map (ev E)).map (VL E Q)).sum = (m.map (·.1)).sum ∧ ((mintQ t j m).map (ev E)).map (TL E Q) = (List.range' j m.length).map fun i => .inr (t, i)
  | _, [], _, _, _ => ⟨rfl, rfl⟩
  | j, (mu, c) :: m, n, b, q => by
    simp only [All, mintQ, List.forall_mem_cons, List.length_cons] at q b n; have := mint_loc ht _ m (by omega) b.2 q.2
    simp only [mintQ, List.map_cons, List.sum_cons, List.length_cons, List.range'_succ, this, VL_leaf J q.1, TL_leaf J q.1]
    rw [nn (k := mu) (by omega), nn ht, nn (k := j) (by omega)]; exact ⟨rfl, rfl⟩
theorem out_loc {a} (ha : a < 2 ^ 51) : ∀ N : List Dg, N ≠ [] → All Q (outQ a N) → (∀ c ∈ N.head?, a ≤ VC E Q c) →
    (((outQ a N).map (ev E)).map (VL E Q)).sum + a = (N.map (VC E Q)).sum ∧ ((outQ a N).map (ev E)).map (TL E Q) = (N.map (RC E Q)).map .inl
  | c :: N, _, q, h => by
    simp only [All, outQ, List.forall_mem_cons, List.forall_mem_map] at q; have := h c rfl
    have tl : N.map (fun y => VL E Q (ev E (leafQ y 0 0 0 0))) = N.map (VC E Q) := List.map_congr_left fun y m => VL_leaf J (q.2 y m)
    simp only [outQ, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, tl, VL_leaf J q.1]
    exact ⟨by rw [nn (k := a) (by omega), if_pos (by decide)]; omega, congr (congrArg _ (TL_leaf J q.1)) (List.map_congr_left fun y m => TL_leaf J (q.2 y m))⟩
theorem DI0.close {s ns m k x y} (I : DI0 E Q s ns) (c1 : s.ctx.length < 2 ^ 64) (c2 : List.length m ≤ 16) (c3 : ∀ u ∈ m, u.1 < 2 ^ 51) (q : All Q (mintQ s.ctx.length 0 m)) :
    DI0 E Q { s with ctx := s.ctx ++ [k], leaves := s.leaves ++ (mintQ s.ctx.length 0 m).map (ev E), pool := s.pool + ((m.map (·.1)).sum : Nat), ext := x, fees := y } ns := by
    have p := I.pool; obtain ⟨i1, i2, i3⟩ := I.tags
    obtain ⟨v, e⟩ := mint_loc J c1 0 m (by omega) c3 q
    refine ⟨I.filed, I.up _, by simp only [List.map_append, List.sum_append, v]; omega, ?_⟩
    simp only [List.map_append, e, List.length_append, List.length_singleton]
    refine ⟨List.nodup_append.2 ⟨i1, List.pairwise_map.2 ((List.nodup_range' 1).imp fun ne z => ne (by cases z; rfl)), fun a p b n z => ?_⟩, fun x p => ?_, fun t j p => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 n; subst z; exact Nat.lt_irrefl _ (i3 _ _ p)
    · rcases List.mem_append.1 p with p | p
      · exact i2 x p
      · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z
    · rcases List.mem_append.1 p with p | p
      · have := i3 t j p; omega
      · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z; omega
theorem DI0.tx {s ns x y z} {t : Tx} (I : DI0 E Q s ns) (o : t.OK E P Q A s.ctx) (rt : Root E Q s.leaves (s.ctx.getD t.h (Z, Z)).1) (f1 : (nfs t.cells).Nodup) (f2 : ∀ y ∈ nfs t.cells, y ∉ s.filed) :
    ∃ ms, DI0 E Q { s with leaves := s.leaves ++ (outQ (t.rung P s.ctx) (cms t.cells)).map (ev E), filed := s.filed ++ nfs t.cells, pool := s.pool - (t.out P s.ctx + t.rung P s.ctx), ext := x, fees := y, acc := z } ms := by
    have p := I.pool; obtain ⟨i1, i2, i3⟩ := I.tags
    obtain ⟨ms, L, bal, r1, r2⟩ := tx_loc J o
    obtain ⟨em, f, g1, g2, g3⟩ := rt
    obtain ⟨c, cs, ec⟩ := List.exists_cons_of_ne_nil o.c1.1
    obtain ⟨v, e⟩ := out_loc J r1 (cms t.cells) (by rw [ec]; exact List.cons_ne_nil _ _) (fun q m => o.q q (List.mem_append_right _ m)) (by rw [ec] at r2 ⊢; rintro _ ⟨⟩; exact (r2 c rfl).1)
    rw [L.rho] at e
    refine ⟨ns ++ ms, by rw [List.map_append, I.filed, L.nf], List.forall_mem_append.2 ⟨I.up _, fun N m => ⟨(L.src N m).1, (L.src N m).2.imp_right fun z => ?_⟩⟩,
      by simp only [List.map_append, List.sum_append]; omega, ?_⟩
    · obtain ⟨i, z⟩ := z f g1 g2
      refine List.mem_append_left _ (z ▸ (g3 i).resolve_right fun y => ?_)
      cases J.inj ((L.src N m).1 (N.lamQ E) (by simp [Note.Q])) em rfl (z.trans y)
    · simp only [List.map_append, e]
      refine ⟨List.nodup_append.2 ⟨i1, List.pairwise_map.2 (f1.imp fun ne z => ne (by cases z; rfl)), fun a p b n z => ?_⟩, fun x p => ?_, fun t j p => ?_⟩
      · obtain ⟨i, m, rfl⟩ := List.mem_map.1 n; subst z; exact f2 i m (i2 _ p)
      · rcases List.mem_append.1 p with p | p
        · exact List.mem_append_left _ (i2 x p)
        · obtain ⟨i, m, z⟩ := List.mem_map.1 p; cases z; exact List.mem_append_right _ m
      · rcases List.mem_append.1 p with p | p
        · exact i3 t j p
        · obtain ⟨i, -, z⟩ := List.mem_map.1 p; cases z
theorem Reach.di {s} (r : Reach E P Q A s) : (∃ ns, DI0 E Q s ns) ∧ ∀ k ∈ s.ctx, Root E Q s.leaves k.1 := by
  induction r with
  | init => exact ⟨⟨[], rfl, by simp, rfl, by simp⟩, by simp⟩
  | openOnly _ _ _ _ ih => obtain ⟨⟨ns, I⟩, R⟩ := ih; exact ⟨⟨ns, I.filed, I.src, I.pool, I.tags⟩, R⟩
  | close m x lay h _ c1 c2 c3 _ c5 q ih =>
    obtain ⟨⟨ns, I⟩, R⟩ := ih; simp only [All, List.forall_mem_cons, List.forall_mem_append] at q
    exact ⟨⟨ns, I.close J c1 c2 c3 q.2.1⟩, List.forall_mem_append.2 ⟨fun k m => (R k m).up _, List.forall_mem_singleton.2 ⟨q.1, _, rfl, q.2.2, c5⟩⟩⟩
  | @tx s t _ o f1 f2 ih =>
    obtain ⟨⟨ns, I⟩, R⟩ := ih; have c2 := o.c2
    exact ⟨I.tx J o (R _ (by simp [List.getD, show t.h < s.ctx.length by omega])) f1 f2, fun k m => (R k m).up _⟩
theorem DI0.exact {s ns} (I : DI0 E Q s ns) (nd : s.filed.Nodup) : Exact E Q s := by
  have nb : s.leaves.Nodup := (List.pairwise_map.1 I.tags.1).imp fun ne e => ne (congrArg _ e)
  have nf : (ns.map (·.nf E)).Nodup := I.filed ▸ nd
  have nl : (ns.map (·.lam E)).Nodup := by
    rw [List.Nodup, List.pairwise_map] at nf ⊢
    exact nf.imp_of_mem fun a b ne e => ne ((nullifier_names_leaf J (I.src _ a).1 (I.src _ b).1).2 e).1
  have iff : ∀ o, Opens E Q o → (o.lam E ∈ ns.map (·.lam E) ↔ o.nf E ∈ s.filed) := fun o h => by
    rw [← I.filed]; simp only [List.mem_map]
    exact ⟨fun ⟨a, m, e⟩ => ⟨a, m, ((nullifier_names_leaf J (I.src _ m).1 h).2 e).1⟩, fun ⟨a, m, e⟩ => ⟨a, m, (nullifier_names_leaf J (I.src _ m).1 h).1 e⟩⟩
  refine ⟨nd, nb, ⟨VL E Q, fun y => decide (y ∉ ns.map (·.lam E)), ?_, fun o h => ⟨VL_open J h, by rw [decide_eq_true_eq, iff o h]⟩, fun y m => ?_⟩, fun N h m => ?_⟩
  · have a := sum_split (VL E Q) (fun y => decide (y ∉ ns.map (·.lam E))) s.leaves
    have b := sum_le (VL E Q) (s.leaves.filter fun y => !decide (y ∉ ns.map (·.lam E))) (ns.map (·.lam E)) (nb.filter _) fun x m => .inr (by simpa only [decide_not, Bool.not_not, decide_eq_true_eq] using (List.mem_filter.1 m).2)
    have c := sum_le (VL E Q) (ns.map (·.lam E)) (s.leaves.filter fun y => !decide (y ∉ ns.map (·.lam E))) nl (List.forall_mem_map.2 fun o m =>
      (I.src o m).2.imp (fun z => (VL_open J (I.src o m).1).trans z) fun z => List.mem_filter.2 ⟨z, by simp only [decide_not, Bool.not_not, decide_eq_true_eq]; exact List.mem_map_of_mem m⟩)
    have d : (ns.map (·.lam E)).map (VL E Q) = ns.map (·.val) := by rw [List.map_map]; exact List.map_congr_left fun o m => VL_open J (I.src o m).1
    rw [d] at b c; have p := I.pool; omega
  · simp only [decide_eq_false_iff_not, Decidable.not_not] at m
    obtain ⟨o, a, rfl⟩ := List.mem_map.1 m; exact ⟨o, (I.src o a).1, rfl, (iff o (I.src o a).1).1 m⟩
  · obtain ⟨o, a, e⟩ := List.mem_map.1 ((iff N h).2 m)
    exact (I.src o a).2.imp (fun z => ((nullifier_names_leaf J (I.src o a).1 h).2 e).2.2.2 ▸ z) fun z => e ▸ z
/-- supply is exact, for any A -/
theorem supply {s} (r : Reach E P Q A s) : Exact E Q s := have ⟨_, I⟩ := (r.di J).1; I.exact J r.nodup.1
end
/-- distinct leaves that anyone can open, with unfiled nf, are worth at most the pool (ns = [] gives pool >= 0, so the pool test never fires) -/
theorem Exact.solvent {s} (X : Exact E Q s) (ns : List Note) (n : (ns.map (·.lam E)).Nodup) (h : ∀ N ∈ ns, Opens E Q N ∧ N.lam E ∈ s.leaves ∧ N.nf E ∉ s.filed) : ((ns.map (·.val)).sum : Nat) ≤ s.pool := by
  obtain ⟨V, U, p, v, -⟩ := X.pool
  have := sum_le V _ (s.leaves.filter U) n (List.forall_mem_map.2 fun N m => .inr (List.mem_filter.2 ⟨(h N m).2.1, (v N (h N m).1).2.2 (h N m).2.2⟩))
  rw [List.map_map, List.map_congr_left (f := V ∘ fun N : Note => N.lam E) (g := fun N : Note => N.val) fun N m => (v N (h N m).1).1] at this; omega

/-- The masks L partition the cells; in each cell of a mask, the policy of every opening of either nf is met on KH_msg(m_k, mask), m_k over this chain's block p_k. -/
structure Cover (E : Env) (P : Par) (Q : Qy → Prop) (x : Ctx) (tx : Tx) (L : List (Nat × Fin 3)) : Prop where
  cover : ∀ i, i < tx.cells.length ↔ ∃ M ∈ L, M.1.testBit i
  apart : L.Pairwise fun M N => ∀ i, M.1.testBit i → ¬ N.1.testBit i
  /-- the class k is chosen cell by cell; the labels M.2 are free (relabel) -/
  met : ∀ M ∈ L, M.1 < 2 ^ 32 ∧ ∀ i c, M.1.testBit i → tx.cells[i]? = some c → ∃ k, Q (mq (tx.m P x) (M.1, k)) ∧
    ∀ N, Opens E Q N → N.nf E = c.nf0 ∨ N.nf E = c.nf1 → Met E Q (ev E (mq (tx.m P x) (M.1, k))) N.pol
  run : ∀ M ∈ L, ∀ i j k, M.1.testBit i → M.1.testBit k → i ≤ j → j ≤ k → M.1.testBit j
theorem Cover.relabel {x tx L} (C : Cover E P Q x tx L) (f : Nat → Fin 3) : Cover E P Q x tx (L.map fun M => (M.1, f M.1)) :=
  ⟨fun i => (C.cover i).trans ⟨fun ⟨M, m, b⟩ => ⟨_, List.mem_map_of_mem m, b⟩, fun ⟨_, m, b⟩ => have ⟨M, n, e⟩ := List.mem_map.1 m; ⟨M, n, by subst e; exact b⟩⟩,
    List.pairwise_map.2 C.apart, List.forall_mem_map.2 C.met, List.forall_mem_map.2 C.run⟩
/-- every accepted transaction has a cover -/
theorem cover (J : Inj E Q) {x tx} (h : Tx.OK E P Q A x tx) : ∃ L, Cover E P Q x tx L := by
  have c32 := h.c1.2.1
  have ex : ∀ i : Fin tx.cells.length, ∃ w, _ := fun i => h.facts J _ (stmts_mem 0 _ i.1 tx.cells[i] (by simp))
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice ex
  simp only [Nat.zero_add] at hw
  have bits := fun i : Fin tx.cells.length => (hw i).1.bits (i := i.1) (by omega) rfl
  have nz : ∀ i, (w i).mu ≠ 0 := fun i e => by have := (bits i).1; rw [e] at this; simp at this
  have link : ∀ i (l : i + 1 < tx.cells.length), ((w ⟨i, by omega⟩).b ∨ (w ⟨i + 1, l⟩).a) → (w ⟨i + 1, l⟩).mu = (w ⟨i, by omega⟩).mu := by
    intro i l o
    obtain ⟨R, q⟩ := hw ⟨i, by omega⟩; obtain ⟨R', q'⟩ := hw ⟨i + 1, l⟩
    have f := R.fin; have s := R'.start
    simp only [All, EQ, List.forall_mem_append] at q q'
    have q5 := q.2; have q4 := q'.1.2
    simp only [stmt, List.drop_eq_getElem_cons l] at f s q5 q4
    have := (lk_inj J (q5 _ (List.mem_singleton.2 rfl)) (q4 _ (List.mem_singleton.2 rfl)) (Eq.trans (Eq.symm f) s)).2
    have n1 := nz ⟨i, by omega⟩; have n2 := nz ⟨i + 1, l⟩
    revert this o; cases (w ⟨i, _⟩).b <;> cases (w ⟨i + 1, l⟩).a <;> simp <;> first | exact Eq.symm | exact fun e => (n1 e).elim | exact fun e => (n2 e.symm).elim
  have up : ∀ d (i : Fin tx.cells.length), ∀ k, (w i).mu.getLsbD k → i.1 + d ≤ k → ∃ l : i.1 + d < tx.cells.length, (w ⟨i.1 + d, l⟩).mu = (w i).mu := by
    intro d i k b
    induction d with
    | zero => exact fun _ => ⟨i.2, rfl⟩
    | succ d ih =>
      intro c; obtain ⟨l, e⟩ := ih (by omega)
      have hb := ((bits ⟨_, l⟩).2 k (e ▸ b)).2 (by simp only; omega)
      have l' : i.1 + d + 1 < tx.cells.length := Nat.lt_of_not_le fun g => by
        have := (hw ⟨_, l⟩).1.ends.2 (by simp only [stmt, List.drop_eq_nil_of_le g]; rfl); rw [this] at hb; cases hb
      exact ⟨l', (link _ l' (.inl hb)).trans e⟩
  have dn : ∀ d j (l : j + d < tx.cells.length), (w ⟨j + d, l⟩).mu.getLsbD j → (w ⟨j, by omega⟩).mu = (w ⟨j + d, l⟩).mu := by
    intro d j
    induction d with
    | zero => exact fun _ _ => rfl
    | succ d ih =>
      intro l b
      have e := link (j + d) l (.inr (((bits ⟨_, l⟩).2 j b).1 (by simp only; omega)))
      exact (ih (by omega) (e ▸ b)).trans e.symm
  have same : ∀ (i : Fin tx.cells.length) j, (w i).mu.getLsbD j → ∃ l : j < tx.cells.length, (w ⟨j, l⟩).mu = (w i).mu := by
    intro ⟨i, li⟩ j b
    rcases Nat.le_total i j with c | c <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
    · exact up d ⟨i, li⟩ _ b (Nat.le_refl _)
    · exact ⟨by omega, dn d j li b⟩
  let L := ((List.finRange tx.cells.length).map fun i => ((w i).mu.toNat, (0 : Fin 3))).dedup
  have mem : ∀ M, M ∈ L ↔ ∃ i, ((w i).mu.toNat, (0 : Fin 3)) = M := fun M => by simp only [L, List.mem_dedup, List.mem_map, List.mem_finRange, true_and]
  refine ⟨L, fun i => ⟨fun l => ⟨_, (mem _).2 ⟨⟨i, l⟩, rfl⟩, (bits ⟨i, l⟩).1⟩, fun ⟨M, m, b⟩ => ?_⟩, (List.nodup_dedup _).imp_of_mem fun m n ne j b b' => ?_, fun M m => ?_, fun M m i j k bi bk ij jk => ?_⟩
  · obtain ⟨t, rfl⟩ := (mem M).1 m; exact (same t i b).1
  · obtain ⟨s, rfl⟩ := (mem _).1 m; obtain ⟨t, rfl⟩ := (mem _).1 n
    exact ne (by rw [← (same s j b).2, ← (same t j b').2])
  · obtain ⟨t, rfl⟩ := (mem M).1 m
    refine ⟨Nat.lt_pow_two_of_testBit _ fun j g => Bool.eq_false_iff.2 fun b => by have := (same t j b).1; omega, fun i c b ec => ?_⟩
    obtain ⟨l, e⟩ := same t i b; obtain ⟨R, q⟩ := hw ⟨i, l⟩
    have m3 := R.met J q
    have : tx.cells[i] = c := by simpa [l] using ec
    subst this
    simp only [All, EQ, Act.Q, List.forall_mem_append] at q
    have o0 : Opens E Q (w ⟨i, l⟩).a0.n := by simp only [Opens, All]; exact q.1.1.1.1.2.1.1
    have o1 : Opens E Q (w ⟨i, l⟩).a1.n := by simp only [Opens, All]; exact q.1.1.1.2.1.1
    rw [EWit.msgQ, e] at m3
    exact ⟨_, m3.1, fun N o n => n.elim (fun n => (nf_fix J o o0 (n.trans R.act0.S1.1.symm)).1 ▸ m3.2.1) fun n => (nf_fix J o o1 (n.trans R.act1.S1.1.symm)).1 ▸ m3.2.2⟩
  · obtain ⟨t, rfl⟩ := (mem M).1 m
    obtain ⟨l, e⟩ := same t i bi; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ij
    obtain ⟨l', e'⟩ := up d ⟨i, l⟩ k (e ▸ bk) jk
    exact (e'.trans e) ▸ (bits ⟨_, l'⟩).1
/-- One theorem: if every cell of an accepted transaction has a witness and the evaluated inputs hold no one-key collision and no zero output under st, td, then
the pool is exact, pool + ext (the transparent balance) is at most issuance (a cap only if ext >= 0, see cap), every filed nf is an action of an accepted transaction, and each accepted transaction lies in its window and has a cover. -/
theorem main (J : Inj E Q) {s} (r : Reach E P Q A s) : Exact E Q s ∧ s.pool + s.ext ≤ (((List.range s.ctx.length).map P.subsidy).sum : Nat) ∧
    s.filed = s.acc.flatMap (nfs ·.2.cells) ∧ ∀ a ∈ s.acc, a.1 <+: s.ctx ∧ (a.2.h + 11 ≤ a.1.length ∧ a.1.length ≤ a.2.h + 64 ∧ ∀ k, P.del k ≤ a.2.h) ∧ (∃ L, Cover E P Q a.1 a.2 L) ∧
      ∀ c ∈ a.2.cells.head?, ∀ g1 g2, Gate E Q c.lk g1 g2 → a.2.rung P a.1 ≤ max g1.toNat g2.toNat :=
  ⟨supply J r, by have := r.books; omega, r.nodup.2, fun a m => have ⟨p, o, _⟩ := r.acc a m
    ⟨p, ⟨o.c2.2.2.1, o.c2.2.2.2, o.c2.2.1⟩, cover J o, fun c n _ _ g => have ⟨_, _, _, _, u⟩ := tx_loc J o; ((u c n).2 _ _ g).1⟩⟩
/-- Inj holds, or a bad event is named: a one-key collision, or an st or td input that evaluates to Z -/
theorem inj_or (E : Env) (Q : Qy → Prop) : Inj E Q ∨ (∃ p q, Q p ∧ Q q ∧ p.1 = q.1 ∧ p.2 ≠ q.2 ∧ ev E p = ev E q) ∨ ∃ q, Q q ∧ (q.1 = "st" ∨ q.1 = "td") ∧ ev E q = Z :=
  Classical.or_iff_not_imp_right.2 fun n => ⟨fun a b c d => Classical.byContradiction fun e => n (.inl ⟨_, _, a, b, c, e, d⟩), fun a b c => n (.inr ⟨_, a, b, c⟩)⟩
end SealedCell

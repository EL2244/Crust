import RecursiveGate.RareStep
import RecursiveGate.FirstWires
/-! FIRST: statement, header and table 0 are hashed before any coin that the verifier reads; they fix a short list of tables; the wires of each block are XORs of its bits; the fold's first message fixes what it folds. No chance, any log. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider
open ChildLayoutSteps (Cell)
variable {α β : Type} {B : Log Wi Cell}
/-- every output has P -/
def Rets (P : α → Prop) : IOP (List K) Cell (List K) α → Prop
  | .ret a => P a
  | .rej => True
  | .send _ k | .read _ _ k => ∀ m, Rets P (k m)
  | .commit _ k => Rets P k
  | .coin _ k => ∀ c, Rets P (k c)
/-- THE ORDER in the tree: a segment o, a cell that nothing reads, a segment u that commits table 0, the first coin; π = statement and the n words sent with the root -/
def First (π : α → List K × List K) (n : ℕ) (p : IOP (List K) Cell (List K) α) : Prop := ∃ k : List Wi → List Wi → Cell → IOP (List K) Cell (List K) α,
  ver p = (.send 0 fun o => .coin 0 fun _ => .send 0 fun u => .commit 0 <| .coin 0 fun c => ver (k o u c)) ∧ ∀ o u c, Rets (π · = ((wds o).take 8, ((wds u).drop 4).take n)) (k o u c)
theorem out_bind {P : β → Prop} {Q f} (h : ∀ a, Q a → Rets P (f a)) {p : IOP (List K) Cell (List K) α} : Rets Q p → Rets P (p.bind f) := by
  induction p with | ret => exact h _ | rej => exact id | commit _ _ i => exact i | send _ _ i | coin _ _ i | read _ _ _ i => exact fun x m => i m (x m)
theorem out_true (p : IOP (List K) Cell (List K) α) : Rets (fun _ => True) p := by induction p with | ret | rej => trivial | commit _ _ i | send _ _ i | coin _ _ i | read _ _ _ i => exact i
theorem out_map {P : β → Prop} {g : α → β} (Q) (h : ∀ a, Q a → P (g a)) {p : IOP (List K) Cell (List K) α} : Rets Q p → Rets P (p.bind fun a => .ret (g a)) := out_bind (f := fun a => .ret (g a)) h
theorem out_ret {P : β → Prop} {g : α → β} (h : ∀ a, P (g a)) (p : IOP (List K) Cell (List K) α) : Rets P (p.bind fun a => .ret (g a)) := out_map _ (fun a _ => h a) (out_true p)
theorem out_then {P : β → Prop} {f} (h : ∀ a, Rets P (f a)) (p : IP (List K) Cell α) : Rets P (p.andThen f) := by induction p with | ret => exact h _ | rej => trivial | send _ _ i | coin _ _ i => exact i
variable {N : WholeMessageStep.Lay} {x : N.X}
theorem acc_out {P a} {p : IOP (List K) Cell (List K) α} : ∀ {b pre suf}, Rets P p → N.fmt.Acc B x (norm p b) pre suf a → P a := by
  induction p with
  | ret => intro _ _ _ o h; cases h; exact o
  | rej => nofun
  | send _ _ i => exact fun o => i _ (o _)
  | commit _ _ i => intro _ _ _ o h; cases h with | commit h => exact i o h
  | coin _ _ i => intro _ _ _ o h; cases h with | coin _ _ h => cases h with | send h => exact i _ (o _) h
  | read _ _ _ i => intro _ _ _ o h; cases h with | read _ _ h => exact i _ (o _) h
theorem acc_coin {p : IOP (List Wi) Cell (List K) α} {pre suf a c} (h : N.fmt.Acc B x p pre suf a) (m : .coin c ∈ suf) : ∃ q z, N.fmt.Chain B x (pre ++ q) z ∧ B (z, c) := by
  induction h with
  | ret => cases m
  | send _ i | commit _ i => obtain ⟨q, z, e⟩ := i ((List.mem_cons.1 m).resolve_left nofun); exact ⟨_, z, List.append_assoc .. ▸ e⟩
  | coin t b _ i =>
    rcases List.mem_cons.1 m with e | m; cases e; exact ⟨[], _, by rwa [List.append_nil], b⟩
    obtain ⟨q, z, e⟩ := i m; exact ⟨_, z, List.append_assoc .. ▸ e⟩
  | read _ _ _ i => exact i m
theorem seg_msg {f o u} (m : .msg o ∈ seg f u) : o = u := by cases f <;> simpa [seg] using m
theorem open_mem {y z L} (m : y ∈ (N.st x L).2 ++ [z]) : y ∈ z :: L.map (·.1) := (List.mem_append.1 m).elim (fun m => .tail _ (Lay.st_mem L (.inr m))) fun m => List.mem_singleton.1 m ▸ .head _
theorem st_msg {o y} (u : y ∈ o) : ∀ L, .msg o ∈ (N.st x L).1 → y ∈ L.map (·.1)
  | e :: L, m => by
    rw [Lay.st] at m; split at m; swap; exact .tail _ (st_msg u L m)
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at m
    exact m.elim (fun m => .tail _ (st_msg u L m)) fun m => open_mem (seg_msg m ▸ u)
/-- the call z ends a hash chain of B from the key that holds the calls l -/
def Above (N : WholeMessageStep.Lay) (B : Log Wi Cell) (x : N.X) (l : List Wi) (c : Cell) : Prop := ∃ L z, N.Tx B x L z ∧ B (z, c) ∧ l ⊆ z :: L.map (·.1)
theorem acc_above {p : IOP (List Wi) Cell (List K) α} {pre suf a c l} (h : N.fmt.Acc B x p pre suf a) (m : .coin c ∈ suf) (s : ∀ y ∈ l, y ∈ roots pre ∨ ∃ o, .msg o ∈ pre ∧ y ∈ o) : Above N B x l c := by
  obtain ⟨q, z, ⟨L, t, e⟩, b⟩ := acc_coin h m
  refine ⟨L, z, t, b, fun y u => (s y u).elim (fun v => ?_) fun ⟨o, v, w⟩ => ?_⟩
  · have : y ∈ roots (pre ++ q) := roots_append .. ▸ List.mem_append_left _ v
    rw [e, roots_append] at this; exact (List.mem_append.1 this).elim (fun m => .tail _ (Lay.st_mem L (.inl m))) fun m => open_mem (seg_mem m)
  · have := List.mem_append_left q v
    rw [e] at this; exact (List.mem_append.1 this).elim (fun m => .tail _ (st_msg w L m)) fun m => open_mem (seg_msg m ▸ w)
/-- THE ORDER in the log -/
theorem First.order {π n tr a} {p : IOP (List K) Cell (List K) α} (f : First π n p) (h : N.fmt.Acc B x (ver p) [] tr a) : ∃ o c u r d t, tr = .msg o :: .coin c :: .msg u :: .root r :: .coin d :: t ∧
    π a = ((wds o).take 8, ((wds u).drop 4).take n) ∧ (∀ y, .coin y ∈ .coin d :: t → Above N B x (r :: (o ++ u)) y) ∧ ∃ z, N.fmt.Chain B x [.msg o, .coin c, .msg u, .root r] z ∧ B (z, d) := by
  obtain ⟨k, e, q⟩ := f; rw [e] at h
  cases h with | send h => cases h with | coin _ _ h => cases h with | send h => cases h with | commit h =>
  have := fun y l m => acc_above (c := y) (l := l) h m
  cases h with | coin j b g => cases g with | send g =>
  refine ⟨_, _, _, _, _, _, rfl, (acc_out (q ..) g :), fun y m => this y _ m fun v w => ?_, _, j, b⟩
  simp only [List.mem_cons, List.mem_append] at w
  rcases w with rfl | w | w; exacts [.inl (.head _), .inr ⟨_, by simp, w⟩, .inr ⟨_, by simp, w⟩]
theorem st4 (a : N.en x 0 = true) (b : N.en x 1 = true) : ∀ e f L, 4 ≤ (N.st x (e :: f :: L)).1.length
  | _, _, [] => by simp [Lay.st, a, b, seg]; omega
  | _, f, g :: L => by have := st4 a b f g L; rw [Lay.st]; split <;> simp <;> omega
/-- both segments are single steps -/
theorem two (a : N.en x 0 = true) (b : N.en x 1 = true) {o c u r z} (h : N.fmt.Chain B x [.msg o, .coin c, .msg u, .root r] z) : ∃ y, o = [y] ∧ u = [z] ∧ r = z ∧ N.Tx B x [(y, c)] z := by
  obtain ⟨_ | ⟨e, _ | ⟨f, L⟩⟩, t, q⟩ := h
  · simp only [Lay.st, seg] at q; split at q <;> simp at q
  · simp only [Lay.st, List.length_nil, a, seg, if_true] at q; split_ifs at q <;> simp at q; obtain ⟨rfl, rfl, rfl, rfl⟩ := q; exact ⟨_, rfl, rfl, rfl, t⟩
  · have := st4 a b e f L; have := congrArg List.length q; simp [seg] at this; omega
/-- a log in the order of its calls, newest first: no new digest stood in an older message or in its own -/
def Fresh : List (Wi × Cell) → Prop
  | [] => True
  | e :: l => (e ∈ l ∨ ∀ u ∈ e :: l, ¬ sig.W u.1 () (dg e)) ∧ Fresh l
theorem drop1 {y e l} (f : ∀ u ∈ y :: l, ¬ sig.W u.1 () (dg y)) (m : e ∈ y :: l) {v} (h : sig.Reach (· ∈ y :: l) (sig.W e.1) v) : sig.Reach (· ∈ l) (sig.W e.1) v := by
  induction h with
  | base a c => exact .base ((List.mem_cons.1 a).resolve_left fun z => f e m (z ▸ c)) c
  | step r a c i => exact .step i ((List.mem_cons.1 a).resolve_left fun z => f _ r.mem (z ▸ c)) c
theorem early {e l v} (n : e ∉ l) : ∀ u, Fresh (u ++ e :: l) → sig.Reach (· ∈ u ++ e :: l) (sig.W e.1) v → sig.Reach (· ∈ l) (sig.W e.1) v
  | [], f, h => drop1 (f.1.resolve_left n) (.head _) h
  | _ :: u, f, h => early n u f.2 (f.1.elim (fun m => h.mono fun _ w => (List.mem_cons.1 w).elim (fun z => by rw [z]; exact m) id) fun m => drop1 m (by simp) h)
theorem oldest {e : α} : ∀ {l}, e ∈ l → ∃ u v, l = u ++ e :: v ∧ e ∉ v
  | y :: l, m => if c : e ∈ l then have ⟨u, v, a, b⟩ := oldest c; ⟨y :: u, v, a ▸ rfl, b⟩ else ⟨[], l, (List.mem_cons.1 m).resolve_right c ▸ rfl, c⟩
/-- TIME: v = the calls made before the coin c was first asked. The calls S are among them (or ask c), and so is all that they name: tables, headers -/
theorem Above.early {l S c} (h : Above N (· ∈ l) x S c) (f : Fresh l) : ∃ z u v, l = u ++ (z, c) :: v ∧ (z, c) ∉ v ∧ ∀ r ∈ S, r ∈ z :: v.map (·.1) ∧ (∀ j, N.fmt.tab (· ∈ l) x j r = N.fmt.tab (· ∈ v) x j r) ∧
    ∀ o < 2048, ∀ m, Pa (· ∈ l) [] m (w4 (ms r) o) → Pa (· ∈ v) [] m (w4 (ms r) o) := by
  obtain ⟨L, z, t, b, s⟩ := h; obtain ⟨u, v, rfl, n⟩ := oldest b
  have t := (t.cl (P := sig.W z) (.inl (win _ (by omega)))).mem
  refine ⟨z, u, v, rfl, n, fun r m => ?_⟩
  have k : sig.Reach (· ∈ u ++ (z, c) :: v) (sig.W r) = sig.Reach (· ∈ v) (sig.W r) := funext fun _ => propext ⟨fun y => by
    rw [← Sig.reach_reach (P := sig.W z) fun _ _ w => (List.mem_cons.1 (s m)).elim (fun e => .inl (e ▸ w)) fun e => have ⟨e, a, q⟩ := List.mem_map.1 e; .inr ⟨e, t e a, q ▸ w⟩] at y
    exact y.mono fun _ w => (RecursiveGate.early n u f w).mem, .mono fun _ w => by simp [w]⟩
  exact ⟨List.cons_subset_cons _ (List.map_subset _ fun e a => (RecursiveGate.early n u f (t e a)).mem) (s m), fun j => congrArg (fun B i => pick (N.Opn B x j r i)) k, fun _ o _ t => (k ▸ t.cl (.inl (win _ o))).mono fun _ => Sig.Reach.mem⟩
namespace Rg
variable (R : Rg) (i : ℕ)
/-- words sent with root 0; the list bound of level 0 -/
def nk : ℕ := (Sx.un (R.sh i)).elim ((R.sh i).elim (fun s => if s.zk then s.R + 2 + s.ns else 0) fun _ => 0) fun w => if w.s.rg ∨ w.s.k0 = 7 then 0 else if w.s.zk then w.s.R + 2 + w.s.ns else 0
def L : ℕ := (Sx.un (R.sh i)).elim ((R.sh i).elim (·.L) (·.l0.L)) (·.l0.L)
/-- block j lies off the region -/
def Off (j : ℕ) : Prop := R.rg i → ¬ (RegionReader.b0 (R.s i).rx ≤ j % 2 ^ RegionReader.s (R.s i).rx ∧ j % 2 ^ RegionReader.s (R.s i).rx < RegionReader.b1 (R.s i).rx)
/-- all tables that ANY later tables and coins can name, once table 0 is u and the words sent with it are e -/
def Near (u : Tab (List K)) (e : List K) (v : Asg) : Prop := ∃ U o, o.1.2 = e ∧ R.Tb i (u :: U) o v
/-- FIRST IN TIME. z asks the first coin that V reads; o = the calls made before it. They hold the first step (key, statement) and the header; z holds root 0; v is one of at most L tables fixed by o and z; all later coins stand above both steps -/
def Early (l : List (Wi × Cell)) (n : Nm) (v : Asg) : Prop := let i := n.id
  First id (R.nk i) (R.V i) ∧ ∃ y z c u o s, l = u ++ (z, c) :: o ∧ (z, c) ∉ o ∧ n.G.map (·.2) = y.2 :: c :: s ∧ (y ∈ o ∧ w4 (ms y.1) 0 = R.key ∧ ((ms y.1).drop 4).take 8 = n.x ∧ w4 (ms z) 0 = dg y) ∧ (Pa (· ∈ l) [] n.m n.d → Pa (· ∈ o) [] n.m n.d) ∧
    (let Λ := R.Near i (R.lay.fmt.tab (· ∈ o) i 0 z) (((ms z).drop 8).take (R.nk i)); Λ v ∧ ∃ P : Finset Asg, #P ≤ R.L i ∧ ∀ v, Λ v → v ∈ P) ∧ (∀ e ∈ s, Above R.lay (· ∈ l) i [y.1, z] e) ∧
    ∀ j, j + (R.s i).zb < 2 ^ (R.s i).nb → R.Off i j → FirstWires.Wired (R.sh i).isRight (RowChecker.blk v j)
theorem Sx_first : First (·.1) (R.nk i) (Sx.VN (R.kl i) (fun _ => Gm (R.C i)) (R.sh i)) := by
  unfold Sx.VN nk; cases Sx.un (R.sh i) with
  | none =>
    cases R.sh i <;> refine ⟨_, rfl, fun o u _ => ?_⟩
    · apply out_map (·.1 = _); exact fun _ e => e; apply out_then; intro; apply out_ret; intro; rfl
    · apply out_map (·.1 = (wds o).take 8); exact fun _ e => congrArg (·, []) e; apply out_then; intro; apply out_ret; intro; rfl
  | some w =>
    by_cases g : w.s.rg <;> simp only [Option.elim_some, Shw.VU, g, true_or, false_or, if_true, if_false, Bool.false_eq_true]
    · refine ⟨_, rfl, fun o u _ => ?_⟩; apply out_map (·.1 = (wds o).take 8); exact fun _ e => congrArg (·, []) e; apply out_then; intro; apply out_ret; intro; rfl
    split <;> refine ⟨_, rfl, fun o u _ => ?_⟩
    · apply out_map (·.1 = (wds o).take 8); exact fun _ e => congrArg (·, []) e; apply out_then; intro; apply out_then; intro; apply out_ret; intro; rfl
    · apply out_map (·.1 = _); exact fun _ e => e; apply out_then; intro; apply out_then; intro; apply out_ret; intro; rfl
theorem V_first : First id (R.nk i) (R.V i) := by
  obtain ⟨k, e, r⟩ := Sx_first R i; rw [V, ← Sx.VN_eq]
  have n : ∀ (p : IOP (List K) Cell (List K) Ov) b, norm (p.bind fun o => .ret o.1) b = (norm p b).bind fun o => .ret o.1 := fun p => by induction p <;> simp only [IOP.bind, WholeMessageStep.norm, implies_true, *]
  exact ⟨fun o u c => (k o u c).bind fun o => .ret o.1, by simpa only [ver, IOP.bind, n] using congrArg (IOP.bind · fun o => .ret o.1) e, fun o u c => out_map (g := Prod.fst) _ (fun _ e => e) (r o u c)⟩
variable {R i}
theorem VN_first (m : i ∈ R.ids) : First (·.1) (R.nk i) (R.VN i) := by rw [VN, if_pos m]; exact Sx_first R i
theorem nk_le (o : Sx.Ok (R.sh i)) (b : ∀ s, R.sh i = .inl s → s.R ≤ 64 ∧ s.ns ≤ 8) : R.nk i ≤ 120 := by
  have k : ∀ s : Shp, s.R ≤ 64 ∧ s.ns ≤ 8 → (if s.zk then s.R + 2 + s.ns else 0) ≤ 120 := fun s _ => by split <;> omega
  unfold nk; obtain ⟨u, ⟨s, y, -⟩ | ⟨_, y, -⟩⟩ | ⟨w, u, -, y, g⟩ | ⟨w, u, -, -, g⟩ := o.cases <;> rw [u]; rotate_right; exact (if_pos (.inl g)).trans_le (Nat.zero_le _)
  · have := k s (b s y); rw [y]; exact this
  · rw [y]; exact Nat.zero_le _
  have z := (Sx.un_s u).1; rw [Option.elim_some]; split; omega
  revert b y z; cases R.sh i <;> intro b y z; exacts [k _ (z ▸ b _ rfl), nomatch y.trans (decide_eq_false (not_or.1 ‹_›).2)]
theorem en1 (o : Sx.Ok (R.sh i)) (e : R.nk i ≤ 120) : R.lay.en i 0 = true ∧ R.lay.en i 1 = true := by
  have k : ∀ n ≤ 120, ∀ l, ((steps ((8, false) :: (4 + n, true) :: l)).getD 1 default).1 = true := fun n e l => by
    simp only [steps, List.flatMap_cons]; rw [show (4 + n + 123) / 124 = 1 by omega, show (4 + n - 1) / 124 = 0 by omega]; rfl
  unfold lay ly Sx.ly; unfold nk at e; dsimp only
  obtain ⟨u, ⟨_, y, -⟩ | ⟨_, y, -⟩⟩ | ⟨w, u, y, -, g⟩ | ⟨w, u, -, -, g⟩ := o.cases <;> rw [u] at e ⊢; rotate_right 2; swap
  · rw [Option.elim_some, if_pos g]; exact ⟨rfl, rfl⟩
  · simp only [Option.elim_some, eq_false g, false_or, if_false] at e ⊢; refine ⟨rfl, k _ ?_ _⟩; have := y.2.2; split at e; swap; exact e
    rw [if_pos ‹_›] at this; rw [this.1]; exact e
  all_goals rw [y] at e ⊢; exact ⟨rfl, k _ e _⟩
variable (h : R.Ok)
include h
theorem few (m : i ∈ R.ids) (u e) : ∃ P : Finset Asg, #P ≤ R.L i ∧ ∀ v, R.Near i u e v → v ∈ P := by
  obtain ⟨-, a, -⟩ := h.2.2 i m
  have k : ∀ (P : Finset (ℕ → ℕ → FF)) (g : (ℕ → ℕ → FF) → ℕ → FF) f (v : Asg), f ∈ P → (∀ j, g f j = HiddenFolds.ek (v j)) → v ∈ P.image fun f j => Function.invFun HiddenFolds.ek (g f j) :=
    fun P g f v x y => mem_image.2 ⟨f, x, funext fun j => by rw [y, Function.leftInverse_invFun HiddenFolds.ek_inj]⟩
  unfold Near Tb L Sx.Tb; generalize R.kl i = kl; obtain ⟨z, ⟨s, y, a⟩ | ⟨s, y, a⟩⟩ | ⟨s, z, a, -, g⟩ | ⟨s, z, a, -, g⟩ := a.cases <;> rw [z]; rotate_right
  · simp only [Option.elim_some, g, if_true]; have o := (Shw.ch _ _ s.d0 a.chain).hd; obtain ⟨P, p, q⟩ := list o.1 o.2.2.1 (2 ^ s.l0.R) fun x => (u x).map s.d0
    exact ⟨_, card_image_le.trans p, fun v ⟨_, _, _, _, f, ⟨_, _, c⟩, w⟩ => k P (fun f j => _) f v ((q f).2 c.1) w⟩
  · rw [y]; have o := Shp.builtIop_ok (fun q r => mbL (kl q r)) a; obtain ⟨P, p, q⟩ := list o.pt o.j (2 ^ s.k0 + 1) fun x => (u x).map (s.dc e)
    exact ⟨_, card_image_le.trans p, fun v ⟨_, _, e, _, f, c, w⟩ => k P (fun f j => _) f v ((q f).2 (e ▸ c.1)) w⟩
  · rw [y]; have o := (Shw.ch _ _ s.d0 a.2.1).hd; obtain ⟨P, p, q⟩ := list o.1 o.2.2.1 (2 ^ s.l0.R) fun x => (u x).map s.d0
    exact ⟨_, card_image_le.trans p, fun v ⟨_, _, _, _, f, ⟨_, _, c⟩, w⟩ => k P (fun f j => _) f v ((q f).2 c.1) w⟩
  simp only [Option.elim_some, eq_false g, if_false, Shw.TbU]; split
  · have o := (Shw.chU (w := s) _ _ s.d0 a.1).1; obtain ⟨P, p, q⟩ := list o.1 o.2.2.1 (2 ^ s.l0.R) fun x => (u x).map s.d0
    exact ⟨_, card_image_le.trans p, fun v ⟨_, _, _, _, f, ⟨_, _, c⟩, w⟩ => k P (fun f j => _) f v ((q f).2 c.1) w⟩
  · have o := Shw.bU_ok a fun q r => mbL (kl q r); obtain ⟨P, p, q⟩ := list o.pt o.j (2 ^ s.s.k0 + 1) fun x => (u x).map (s.s.dc e)
    exact ⟨_, card_image_le.trans p, fun v ⟨_, _, e, _, f, c, w⟩ => k P (fun f j => _) f v ((q f).2 (e ▸ c.1)) w⟩
theorem wired (b : LedgerRules.BackendDecider.blkEq R.k = true) (w : LedgerRules.BackendDecider.CarryBlocks.wideEq R.k = true) {x v} (r : RowsX (R.s i) (R.kl i) (Gm (R.C i)) x v) (j) (l : j + (R.s i).zb < 2 ^ (R.s i).nb) (o : R.Off i j) : FirstWires.Wired (R.sh i).isRight (RowChecker.blk v j) := by
  have := r.blk l o; unfold kl at this; revert this; cases R.sh i <;> intro t
  · exact FirstWires.narrow b fun y u => by simpa only [Sum.elim_inl, kr, ProductDecider.pm, u, Nat.reduceLT, and_self, if_true] using t y u
  · exact FirstWires.wide w fun y u => by have := t y u; rwa [Sum.elim_inr, kw_all h.2.1 (by omega) u, kw_all h.2.1 (by omega) u, kw_all h.2.1 (by omega) u] at this
/-- FIRST, a proof: tr, a, v as in Named -/
theorem first (b : LedgerRules.BackendDecider.blkEq R.k = true) (w : LedgerRules.BackendDecider.CarryBlocks.wideEq R.k = true) {tr a v} (t : R.lay.fmt.Acc B i (ver (R.VN i)) [] tr a) (y : R.Tb i (R.lay.fmt.tabs B i tr) a v) :
    First (·.1) (R.nk i) (R.VN i) ∧ ∃ o c u r d s, tr = .msg o :: .coin c :: .msg u :: .root r :: .coin d :: s ∧ a.1.1 = (wds o).take 8 ∧ (∀ e, .coin e ∈ .coin d :: s → Above R.lay B i (r :: (o ++ u)) e) ∧
      (let Λ := R.Near i (R.lay.fmt.tab B i 0 r) (((wds u).drop 4).take (R.nk i)); Λ v ∧ ∃ P : Finset Asg, #P ≤ R.L i ∧ ∀ v, Λ v → v ∈ P) ∧
      (∀ j < 8, v (168 + j) = a.1.1.getD j 0) ∧ ∀ j, j + (R.s i).zb < 2 ^ (R.s i).nb → R.Off i j → FirstWires.Wired (R.sh i).isRight (RowChecker.blk v j) := by
  have m : i ∈ R.ids := by_contra fun n => by rw [VN, if_neg n] at t; cases t with | send t => cases t
  obtain ⟨o, c, u, r, d, s, rfl, e, z, -⟩ := (VN_first m).order t
  exact ⟨VN_first m, o, c, u, r, d, s, rfl, congrArg (·.1) e, z, ⟨⟨_, a, congrArg (·.2) e, by simpa only [Fmt.tabs, roots, List.mapIdx_cons] using y⟩, few h m _ _⟩, y.1.glue.1, wired h b w y.1⟩
theorem first_end (b : LedgerRules.BackendDecider.blkEq R.k = true) (w : LedgerRules.BackendDecider.CarryBlocks.wideEq R.k = true) {n l v} (e1 : R.nk n.id ≤ 120) (f : Fresh l) (x : R.Named (· ∈ l) n v) : R.Early l n v := by
  obtain ⟨tr, p, ⟨t, g⟩, q, k⟩ := x
  have a : n.id ∈ R.ids := by_contra fun n => by rw [VN, if_neg n] at t; cases t with | send t => cases t
  obtain ⟨o, c, u, r, d, s, rfl, e, ab, z, j, m⟩ := (VN_first a).order t
  obtain ⟨y, rfl, rfl, rfl, j⟩ := two (en1 (h.2.2 _ a).2.1 e1).1 (en1 (h.2.2 _ a).2.1 e1).2 j
  obtain ⟨u, o, rfl, no⟩ := oldest m
  have r1 := early no u f ((j.cl (P := sig.W r) (.inl (win _ (by omega)))).mem _ (.head _))
  have e1 : ((ms y).drop 4).take 8 = n.x := by rw [← q, show p.1 = _ from e]; simp [wds]
  have e2 : w4 (ms y) 5 = n.d := by rw [← RareEvents.w4_drop _ 4 1, ← List.take_append_drop 8 ((ms y).drop 4), e1]; rfl
  have tb : R.lay.fmt.tab _ n.id 0 r = R.lay.fmt.tab (· ∈ o) n.id 0 r := congrArg (fun B i => pick (R.lay.Opn B n.id 0 r i)) (funext fun _ => propext ⟨early no u f, .mono fun _ w => by simp [w]⟩)
  cases j with | more j _ j2 => cases j with | start _ j1 =>
  refine ⟨V_first .., (y, c), r, d, u, o, coins s, rfl, no, g.symm, ⟨r1.mem, j1, e1, j2⟩, fun a => (a.cl (.inr ⟨_, r1.mono fun _ w => by simp [w], e2 ▸ win _ (by omega)⟩)).mono fun _ w => (early no u f w).mem,
    ⟨⟨_, p, by rw [show p.1 = _ from e]; simp [wds], by simpa only [Fmt.tabs, roots, List.mapIdx_cons, tb] using k⟩, few h a _ _⟩, fun e m => ?_, wired h b w k.1⟩
  obtain ⟨_, v, w⟩ := List.mem_filterMap.1 m
  exact (ab e (.tail _ (by split at w <;> cases w; exact v))).imp fun _ => .imp fun _ y => ⟨y.1, y.2.1, fun _ m => y.2.2 (.tail _ m)⟩
/-- FIRST, the fold: p, t, o, G, a as in Fold. All coins stand above the first message, which fixes children, claims and pads -/
theorem first_fold (j : i ∈ R.ids) (hc : ¬ sig.Col B) (np : ∀ e, B e → dg e ≠ R.key) {ks p t o G a} {q : IOP (List K) Cell (List K) α} (k : List.Forall₂ (R.Kid B) (R.kids i) ks) (d : R.Pads B i p t) (e : wds o = R.bind ks ++ t)
    (f : (R.flay i).Ex B () q 0 R.key o (wds o) [] false G a) : (∀ y ∈ G, Above (R.flay i) B () o y.2) ∧
      ∀ ks' p' t', List.Forall₂ (R.Kid B) (R.kids i) ks' → R.Pads B i p' t' → wds o = R.bind ks' ++ t' → (ks, p) = (ks', p') := by
  refine ⟨fun y m => ?_, fun _ _ _ k' d' e' => (R.lr h).uniq hc np ⟨k, _, d, e, j⟩ ⟨k', _, d', e', j⟩⟩
  obtain ⟨s, u, g⟩ := f.acc np [] rfl rfl rfl fun _ k => .start rfl k.1
  have := List.mem_map_of_mem (f := (·.2)) m; rw [← g, coins, List.mem_filterMap] at this; obtain ⟨z, v, w⟩ := this
  exact acc_above u (by cases z <;> cases w; exact v) fun _ x => .inr ⟨_, .head _, x⟩
#print axioms Above.early
#print axioms V_first
#print axioms first
#print axioms first_end
#print axioms first_fold
end Rg
end RecursiveGate

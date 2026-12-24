import Ledger.NoStopCondition
import Ledger.NodeKeyTable
import PrunedLedger.PairedRelease
/-! On the ledger no node opens if each rcm is shown before its κ is evaluated. -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} (P : Params) (S : Scheme Nat) (rs : List Nat)
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
inductive KnS (L : List T) : T → Prop
  | w v : KnS L (.w v) | mem {x} : x ∈ L → KnS L x | h t a : (∀ x ∈ a, KnS L x) → KnS L (.h t a)
/-- never known -/
inductive Ps : T → Prop
  | atom i : Ps (.atom i) | vr a : Ps (vrT a) | k2 a (l : List Nat) : l ≠ [5] → Ps (.h .key (vrT a :: l.map .w))
  | co (e : Entry U T) r i : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∧ i = 1 → Ps (e.co ET r i)
  | free t a u : t ∉ [Tag.key, .co, .pk, .nf, .cell, .pad, .cm] → u ∈ a → Ps u → Ps (.h t a)
def Guard (G2 : Entry U T → Prop) (L : List T) (t : Tag) (a : List T) : Prop :=
  ((∃ u ∈ a, Ps (U := U) S rs u) ∧ (t = .out → ∃ e i l, G2 e ∧ a = e.co ET 1 i :: l)) ∨ (∀ x ∈ a, KnS L x) ∨
  ∃ e i, (G2 e ∧ t ≠ .out) ∧ (tt (rcId e i) ∈ a ∨ ∃ y, .h .own [tt (rcId e i), y] ∈ a) ∧ (tt (rcId e i) ∈ L → ∀ x ∈ a, KnS L x)
inductive Fm (G2 : Entry U T → Prop) (L : List T) : T → Prop
  | w v : Fm G2 L (.w v) | atom i : Fm G2 L (.atom i)
  | h t a : Guard P S rs G2 L t a → (∀ x ∈ a, Fm G2 L x) → Fm G2 L (.h t a)
def LeFixed (G2 : Entry U T → Prop) (L L' : List T) : Prop := L ⊆ L' ∧ ∀ e i, G2 e → tt (rcId e i) ∈ L' → tt (rcId e i) ∈ L
def NoteF (G2 : Entry U T → Prop) (L : List T) (N : Note T) : Prop := Fm P S rs G2 L N.pk ∧ Fm P S rs G2 L N.ψ ∧
  Fm P S rs G2 L N.rcm ∧ Fm P S rs G2 L ((N.tri .h).cm .h)
structure EF (G2 : Entry U T → Prop) (L : List T) (e : Entry U T) : Prop where
  z : ∃ i, e.z = .atom i
  n : 1 ≤ e.q.n
  src : ∀ i y v, Src e i y v → PkT (U := U) P S rs y
  ins : ∀ x ∈ e.q.ins, NoteF P S rs G2 L x.2
structure BaseCore (G G2 : Entry U T → Prop) (L : List T) : Prop where
  sub : ∀ e, G2 e → G e
  inj : ∀ e e', G e → G e' → e.z = e'.z → e = e'
  top : ∀ s ∈ L, ∃ x : Id U, x.Wf G ∧ s = tt x
  ef : ∀ e, G e → EF P S rs G2 L e
structure BaseFixed (G G2 : Entry U T → Prop) (L : List T) : Prop extends BaseCore P S rs G G2 L where
  op : ∀ e i y v, G e → Src e i y v → tt (rcId e i) ∈ L → KnS L y ∧ tt (psId P e i) ∈ L
def NK (p : Play Tag) (G2 : Entry U T → Prop) (L : List T) : Prop := ∀ E, (∀ x ∈ E, Fm P S rs G2 L x) → NO p L E
variable {P S rs} {G G2 G3 : Entry U T → Prop} {L L' : List T} {n : T → T}
local notation "FF" => Fm P S rs G2 L
local notation "PS" => Ps (U := U) S rs
theorem KnS.mono (s : L ⊆ L') {x} (k : KnS L x) : KnS L' x := by
  induction k with | w => exact .w _ | mem m => exact .mem (s m) | h t a _ ih => exact .h t a ih
theorem KnS.fm {x} (k : KnS [] x) : FF x := by
  induction k with
  | w => exact .w _ | mem m => cases m
  | h t a g ih => exact .h t a (.inr (.inl fun x m => (g x m).mono (List.nil_subset _))) ih
theorem Fm.mono (g : ∀ e, G2 e → G3 e) (l : LeFixed P S rs G2 L L') {x} (f : FF x) : Fm P S rs G3 L' x := by
  induction f with
  | w => exact .w _ | atom => exact .atom _
  | h t a q _ ih => exact .h t a (q.imp (.imp_right fun q c => let ⟨e, i, l, a, b⟩ := q c; ⟨e, i, l, g e a, b⟩) (.imp (fun q x m => (q x m).mono l.1)
      fun ⟨e, i, a, b, c⟩ => ⟨e, i, ⟨g e a.1, a.2⟩, b, fun m x y => (c (l.2 e i a.1 m) x y).mono l.1⟩)) ih
theorem LeFixed.rfl : LeFixed P S rs G2 L L := ⟨fun _ m => m, fun _ _ _ m => m⟩
theorem LeFixed.trans {L''} (a : LeFixed P S rs G2 L L') (b : LeFixed P S rs G2 L' L'') : LeFixed P S rs G2 L L'' :=
  ⟨fun _ m => b.1 (a.1 m), fun e i g m => a.2 e i g (b.2 e i g m)⟩
theorem LeFixed.cons {x} (h : ∀ e i, G2 e → x = tt (rcId e i) → x ∈ L) : LeFixed P S rs G2 L (x :: L) :=
  ⟨fun _ => .tail _, fun e i g m => (List.mem_cons.1 m).elim (fun q => q ▸ h e i g q.symm) id⟩
theorem NoteF.mono (g : ∀ e, G2 e → G3 e) (l : LeFixed P S rs G2 L L') {N} (f : NoteF P S rs G2 L N) : NoteF P S rs G3 L' N :=
  ⟨f.1.mono g l, f.2.1.mono g l, f.2.2.1.mono g l, f.2.2.2.mono g l⟩
theorem EF.mono (g : ∀ e, G2 e → G3 e) (l : LeFixed P S rs G2 L L') {e} (f : EF P S rs G2 L e) : EF P S rs G3 L' e :=
  ⟨f.z, f.n, f.src, fun x m => (f.ins x m).mono g l⟩
theorem Fm.sub {x y} (s : Sub y x) (f : FF x) : FF y := by
  induction s with | refl => exact f | arg m _ ih => cases f with | h _ _ _ g => exact ih (g _ m)
theorem NK.mono {p} (g : ∀ e, G2 e → G3 e) (h : NK P S rs p G3 L) : NK P S rs p G2 L :=
  fun E f => h E fun x m => (f x m).mono g .rfl
theorem Rds.kn (r : Rds L n) {x} (k : KnS L x) : (n x).IsW := by
  obtain ⟨w, M, an, F, -, g⟩ := r
  induction k with
  | w => rw [F.w]; trivial | mem m => exact g _ m | h t a _ ih => exact F.isW_of_opened ih
theorem BaseCore.ctx (b : BaseCore P S rs G G2 L) (r : Rds L n) : ∃ w D an, Ctx P S rs w G D an n ∧ ∀ y ∈ D, tt y.1 ∈ L := by
  obtain ⟨w, M, an, F, s, -⟩ := r
  obtain ⟨D, rfl, d⟩ : ∃ D : List (Id U × Nat), M = D.map (fun y => (tt y.1, y.2)) ∧ ∀ y ∈ D, y.1.Wf G ∧ tt y.1 ∈ L := by
    clear F; induction M with
    | nil => exact ⟨[], rfl, nofun⟩
    | cons e M ih =>
      obtain ⟨D, rfl, d⟩ := ih fun e m => s e (.tail _ m)
      obtain ⟨x, a, c⟩ := b.top _ (s e (.head _))
      exact ⟨(x, e.2) :: D, by rw [List.map_cons, ← c], List.forall_mem_cons.2 ⟨⟨a, c ▸ s e (.head _)⟩, d⟩⟩
  refine ⟨w, D, an, ⟨F, fun y m => (d y m).1, fun e e' g g' q => b.inj e e' g g' ?_⟩, fun y m => (d y m).2⟩
  have at' : ∀ i, n (.atom i) = .atom i := fun i => F.atom i fun e m s => by
    obtain ⟨y, m, rfl⟩ := List.mem_map.1 m
    obtain ⟨b, g⟩ := tm_tag (P := P) (S := S) (rs := rs) y.1
    simp only [g] at s; exact s
  obtain ⟨i, z⟩ := (b.ef e g).z; obtain ⟨j, z'⟩ := (b.ef e' g').z
  have : n e.z = n e'.z := (List.cons.inj (List.cons.inj q.2).2).1
  rwa [z, z', at', at', ← z, ← z'] at this
theorem same_tag {t a} {y : Id U} (s : Same n (.h t a) (tt y)) : y.tag = t := by
  obtain ⟨b, g⟩ := tm_tag (P := P) (S := S) (rs := rs) y; rw [g] at s; exact s.1.symm
theorem Ctx.ps {w D an} (C : Ctx P S rs w G D an n) {u} (p : PS u) : Sec n u ∧ ∀ y : Id U, y.Wf G → ¬ Same n u (tt y) := by
  have fin : ∀ {t a x}, x ∈ a → Sec n x → (∀ y : Id U, y.Wf G → ¬ Same n (.h t a) (tt y)) →
      Sec n (.h t a) ∧ ∀ y : Id U, y.Wf G → ¬ Same n (.h t a) (tt y) := fun m s h => ⟨C.sec m s fun y d _ => h _ (C.wf y d), h⟩
  induction p with
  | atom i => exact ⟨by simp [Sec, C.atom, Tm.IsW], fun y _ s => by
      obtain ⟨b, g⟩ := tm_tag (P := P) (S := S) (rs := rs) y; rw [g] at s; exact s⟩
  | vr a =>
    refine ⟨C.vr _, fun y _ s => ?_⟩
    have t := same_tag s; cases y <;> cases t
    have := (C.w 4).symm.trans ((List.cons.inj (List.cons.inj s.2).2).1.trans (C.w 5)); simp at this
  | k2 a l ne =>
    refine fin (.head _) (C.vr _) fun y _ s => ?_
    have t := same_tag s; cases y <;> cases t
    have := (List.cons.inj s.2).2
    rw [C.F.ws] at this
    exact ne (List.map_injective_iff.2 (fun _ _ => Tm.w.inj) (this.trans (C.F.ws [5])))
  | co e r i h =>
    refine fin (.head _) (C.hk e.a) fun y wf s => ?_
    have t := same_tag s; cases y <;> cases t
    have := (C.co_same s).1; have := wf.2; omega
  | free t a u nt m _ ih => exact fin m ih.1 fun y _ s => nt (by rw [← same_tag s]; cases y <;> simp [Id.tag])
theorem BaseCore.old (b : BaseCore P S rs G G2 L) {x : Id U} (wx : x.Wf G) (h : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L)
    (r : Rds L n) {t a} (g : Guard P S rs G2 L t a) : Opened n (.h t a) ∨ ∃ u ∈ a, Sec n u ∧ n u ≠ n (tt x) := by
  obtain ⟨w, D, an, C, d⟩ := b.ctx r
  rcases g with ⟨⟨u, m, p⟩, -⟩ | g | ⟨e, i, ⟨g, -⟩, q, k⟩
  · exact .inr ⟨u, m, (C.ps p).1, fun q => (C.ps p).2 x wx (C.F.same_sec (C.ps p).1 q)⟩
  · exact .inl fun x m => r.kn (g x m)
  by_cases c : tt (rcId e i) ∈ L
  · exact .inl fun x m => r.kn (k c x m)
  have w := rc_wf (G := G) (i := i) (b.sub e g)
  have sc := C.fresh w.1 (C.closed (by simp [w.2])) fun y m q => c (by rw [q.eq (.inl (by simp [w.2]))]; exact d y m)
  rcases q with q | ⟨y, q⟩
  · refine .inr ⟨_, q, sc, fun z => ?_⟩
    obtain rfl := (C.same w.1 wx (C.F.same_sec sc z)).eq (.inl (by simp [w.2]))
    exact c (h e i g rfl)
  · refine .inr ⟨_, q, C.own sc, fun z => ?_⟩
    have := same_tag (C.F.same_sec (C.own sc) z); cases x <;> cases this
/-- the nodes of a descriptor shown while notes of its plan may still be opened; x is being drawn -/
inductive Fx (P : Params) (S : Scheme Nat) (rs : List Nat) (G G2 : Entry U T → Prop) (L : List T) (x : T) : T → Prop
  | fm {y} : Fm P S rs G2 L y → Fx P S rs G G2 L x y
  | h t a : (t ≠ .out ∧ (∀ u ∈ a, Fm P S rs G2 L u ∨ Ps (U := U) S rs u ∨ KnS L u) ∨ ∃ e i y v, G e ∧ ¬ G2 e ∧ Src e (some i) y v ∧
      (t = .cm ∧ a = [.h .own [tm P (envT S rs) (rcId e (some i)), y], tm P (envT S rs) (.pad e i), .w v] ∧
        (tm P (envT S rs) (rcId e (some i)) ∈ x :: L → tm P (envT S rs) (.pad e i) ∈ L) ∧ Fm P S rs G2 L (tm P (envT S rs) (.pad e i)) ∨
      t = .out ∧ a = [e.co (envT S rs) 1 (e.q.ins.length + i), tm P (envT S rs) (.cm e (some i) y v)])) →
      (∀ u ∈ a, Fx P S rs G G2 L x u) → Fx P S rs G G2 L x (.h t a)
theorem Fx.sub {z x y} (s : Sub y x) (f : Fx P S rs G G2 L z x) : Fx P S rs G G2 L z y := by
  induction s with
  | refl => exact f
  | arg m _ ih => cases f with
    | h _ _ _ g => exact ih (g _ m)
    | fm f => cases f with | h _ _ _ g => exact ih (.fm (g _ m))
theorem BaseCore.stayX (b : BaseCore P S rs G G2 L) {x : Id U} (wx : x.Wf G) (h : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L)
    {E} (f : ∀ y ∈ E, FF y ∨ Fx P S rs G G2 L (tt x) y ∧ ∀ t a, y = .h t a → ∃ u ∈ a, PS u) : Stay L E (tt x) := by
  intro n r sx
  obtain ⟨w, D, an, C, d⟩ := b.ctx r
  have fo : ∀ u, OpnX n (tt x) u → FF u → (n u).IsW ∨ n u = n (tt x) := by
    intro u o; induction o with
    | kn o => exact fun _ => .inl o
    | eq o => exact fun _ => .inr o
    | h t a _ ih =>
      intro f; cases f with | h _ _ g f => ?_
      rcases b.old wx h r g with o | ⟨u, m, s, ne⟩
      exacts [.inl (C.F.isW_of_opened o), ((ih u m (f u m)).elim s ne).elim]
  have po : ∀ u, OpnX n (tt x) u → ¬ PS u := by
    intro u o; induction o with
    | kn o => exact fun p => (C.ps p).1 o
    | eq o => exact fun p => (C.ps p).2 x wx (C.F.same_sec (C.ps p).1 o)
    | h t a _ ih =>
      intro p; generalize e : Tm.h t a = y at p
      cases p <;> cases e
      exacts [ih _ (.head _) (.atom _), ih _ (.head _) (.vr _), ih _ (.head _) (.k2 _ [3] (by simp)), ih _ ‹_› ‹_›]
  have fx : ∀ y, SubE E y → Fx P S rs G G2 L (tt x) y := fun y ⟨z, m, s⟩ => ((f z m).elim .fm (·.1)).sub s
  refine ⟨fun t a m => ?_, fun t a s => ?_⟩
  · rcases f _ m with f | ⟨-, f⟩
    · cases f with | h _ _ g f => exact (b.old wx h r g).imp_right fun ⟨u, m, s, ne⟩ => ⟨u, m, fun o => (fo u o (f u m)).elim s ne⟩
    · obtain ⟨u, m, p⟩ := f _ _ rfl; exact .inr ⟨u, m, fun o => po u o p⟩
  cases fx _ s with
  | fm f => cases f with | h _ _ _ f => exact .inl fun u m o => fo u o (f u m)
  | h _ _ g _ =>
    rcases g with ⟨-, g⟩ | ⟨e, i, y, v, g, ng, sr, ⟨rfl, rfl, c, fp⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl fun u m o => (g u m).elim (fo u o) fun q => q.elim (fun p => absurd p (po u o)) fun k => .inl (r.kn k)
    · by_cases o : OpnX n (tt x) (.h .own [tt (rcId e (some i)), y])
      · refine .inr (.inl ?_)
        simp only [List.forall_mem_cons]
        refine ⟨o, .kn (r.kn (.mem (c ?_))), .kn (r.kn (.w _)), nofun⟩
        by_contra nm
        have w := rc_wf (G := G) (i := some i) g
        have sc := C.fresh w.1 (C.closed (by simp [w.2])) fun y m q => nm (by rw [q.eq (.inl (by simp [w.2]))]; exact .tail _ (d y m))
        cases o with
        | kn o => exact C.own sc o
        | eq z => have := same_tag (C.F.same_sec (C.own sc) z); cases x <;> cases this
        | h _ _ o =>
          cases o _ (.head _) with
          | kn o => exact sc o
          | eq z => exact nm (by rw [(C.same w.1 wx (C.F.same_sec sc z)).eq (.inl (by simp [w.2]))]; exact .head _)
          | h _ _ o => exact po _ (o _ (.head _)) (.k2 _ [3] (by simp))
      · refine .inl ?_
        simp only [List.forall_mem_cons]
        exact ⟨fun q => absurd q o, fun q => fo _ q fp, fun _ => .inl (r.kn (.w _)), nofun⟩
    · have p : PS (e.co ET 1 (e.q.ins.length + i)) := .co e 1 _ (by simp)
      refine .inr (.inr ⟨_, _, rfl, fun o => po _ o p, fun θ l s' q => ?_⟩)
      have sm := C.F.same_sec (C.ps p).1 q.symm
      cases fx _ s' with
      | fm f =>
        cases f with | h _ _ g' _ => ?_
        rcases g' with ⟨-, g'⟩ | g' | ⟨_, _, ⟨_, g'⟩, _⟩
        · obtain ⟨e', _, _, g2, ⟨⟩⟩ := g' rfl; exact absurd ((C.co_same sm).2 g (b.sub _ g2) ▸ g2) ng
        · exact absurd (q ▸ r.kn (g' θ (.head _))) (C.ps p).1
        · exact absurd rfl g'
      | h _ _ g' _ =>
        rcases g' with ⟨g', -⟩ | ⟨e', i', y', v', g', -, sr', ⟨⟨⟩, -⟩ | ⟨-, ⟨⟩⟩⟩
        · exact absurd rfl g'
        · obtain ⟨a1, a2⟩ := C.co_same sm
          obtain rfl := a2 g g'
          obtain rfl : i = i' := by omega
          cases (show _ = _ from sr).symm.trans sr'; rfl
theorem BaseCore.stay (b : BaseCore P S rs G G2 L) {x : Id U} (wx : x.Wf G) (h : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L)
    {E} (f : ∀ y ∈ E, FF y) : Stay L E (tt x) := b.stayX wx h fun y m => .inl (f y m)
theorem nk_show (b : BaseCore P S rs G G2 L) {x : Id U} (wx : x.Wf G) (f : FF (tt x))
    (h : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L) {k} (g : ∀ v, NK P S rs (k v) G2 (tt x :: L)) :
    NK P S rs (.shw (tt x) k) G2 L := fun E fe =>
  have := List.forall_mem_cons.2 ⟨f, fe⟩
  .inr ⟨b.stay wx h this, fun v => g v _ fun y m => (this y m).mono (fun _ => id) (.cons h)⟩
theorem nk_known {x} (kn : KnS L x) (f : FF x) {k} (g : ∀ v, NK P S rs (k v) G2 L) : NK P S rs (.shw x k) G2 L :=
  fun _ fe => .inl ⟨fun _ r => r.kn kn, fun v => g v _ (List.forall_mem_cons.2 ⟨f, fe⟩)⟩
theorem BaseCore.add (b : BaseCore P S rs G G2 L) {x : Id U} (wx : x.Wf G) (h : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L) :
    BaseCore P S rs G G2 (tt x :: L) :=
  ⟨b.sub, b.inj, List.forall_mem_cons.2 ⟨⟨x, wx, rfl⟩, b.top⟩, fun e g => (b.ef e g).mono (fun _ => id) (.cons h)⟩
theorem BaseFixed.add (b : BaseFixed P S rs G G2 L) {x : Id U} (wx : x.Wf G) (h : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L)
    (h' : ∀ e i y v, G e → Src e i y v → tt (rcId e i) = tt x → KnS L y ∧ tt (psId P e i) ∈ L) : BaseFixed P S rs G G2 (tt x :: L) :=
  ⟨b.toBaseCore.add wx h,
    fun e i y v g s m => ((List.mem_cons.1 m).elim (h' e i y v g s) (b.op e i y v g s)).imp (.mono fun _ => .tail _) (.tail _)⟩
/-- running m keeps BaseFixed and shows ts -/
def ShFixed (P : Params) (S : Scheme Nat) (rs : List Nat) (G G2 : Entry U T → Prop) (L : List T) {α} (m : M α) (ts : List T) : Prop := ∀ L', BaseFixed P S rs G G2 L' →
  LeFixed P S rs G2 L L' → ∀ k, (∀ a L'', BaseFixed P S rs G G2 L'' → LeFixed P S rs G2 L' L'' → ts ⊆ L'' → NK P S rs (k a) G2 L'') →
  NK P S rs (m k) G2 L'
local notation "SH" => ShFixed P S rs G G2 L
theorem ShFixed.pure {α} (a : α) : SH (pure a) [] := fun _ b _ _ h => h a _ b .rfl (List.nil_subset _)
theorem ShFixed.bind {α β} {m : M α} {f : α → M β} {a c} (h : SH m a) (g : ∀ x, SH (f x) c) : SH (m >>= f) (a ++ c) :=
  fun L1 b l k q => h L1 b l _ fun x L2 b2 l2 s => g x L2 b2 (l.trans l2) k fun y L3 b3 l3 s3 =>
    q y L3 b3 (l2.trans l3) (List.append_subset.2 ⟨fun _ m => l3.1 (s m), s3⟩)
theorem ShFixed.weak {α} {m : M α} {a c} (h : SH m a) (s : c ⊆ a) : SH m c :=
  fun L1 b l k q => h L1 b l k fun x L2 b2 l2 s2 => q x L2 b2 l2 fun _ m => s2 (s m)
theorem ShFixed.each {α β} {f : α → M β} (ts : α → List T) : ∀ l : List α, (∀ a ∈ l, SH (f a) (ts a)) → SH (each f l) (l.flatMap ts)
  | [], _ => .pure _
  | a :: l, h => ((h a (.head _)).bind fun _ => (ShFixed.each ts l fun a m => h a (.tail _ m)).bind fun _ => .pure _).weak (by simp)
theorem ShFixed.each0 {α β} {f : α → M β} {l : List α} (h : ∀ a ∈ l, SH (f a) []) : SH (PrunedLedger.each f l) [] :=
  (ShFixed.each _ l h).weak (List.nil_subset _)
theorem ShFixed.seq {α β} {m : M α} {f : α → M β} (h : SH m []) (g : ∀ x, SH (f x) []) : SH (m >>= f) [] := h.bind g
theorem ShFixed.eqT {x y} (a : FF x) (c : FF y) : SH (eqT x y) [] := fun L1 b l k q E fe v =>
  q v L1 b .rfl (List.nil_subset _) _ (List.forall_mem_cons.2 ⟨a.mono (fun _ => id) l, List.forall_mem_cons.2 ⟨c.mono (fun _ => id) l, fe⟩⟩)
theorem ShFixed.memT {x l} (a : FF x) (c : ∀ y ∈ l, FF y) : SH (memT x l) [] := .seq (.each0 fun y m => .eqT a (c y m)) fun _ => .pure _
theorem fm_ws (l : List Nat) : ∀ y ∈ l.map Tm.w, FF y := fun y m => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 m; exact .w v
theorem ShFixed.nodupT : ∀ l, (∀ y ∈ l, FF y) → SH (nodupT l) []
  | [], _ => .pure _
  | x :: l, h => .seq (.memT (h x (.head _)) fun y m => h y (.tail _ m)) fun _ =>
      .seq (ShFixed.nodupT l fun y m => h y (.tail _ m)) fun _ => .pure _
theorem ShFixed.id (x : Id U) (wx : x.Wf G) (f : FF (tt x)) (h : kindT (tt x) ≠ 11) : SH (shw (tt x)) [tt x] := fun L1 b l k q =>
  have h1 : ∀ e i, G2 e → tt x = tt (rcId e i) → tt x ∈ L1 := fun e i _ c => absurd (c ▸ kind_rc e i) h
  nk_show b.toBaseCore wx (f.mono (fun _ => _root_.id) l) h1 fun v =>
    q v _ (b.add wx h1 fun e i _ _ _ _ c => absurd (c ▸ kind_rc e i) h) (.cons h1) (by simp)
theorem ShFixed.kn {x} (kn : KnS L x) (f : FF x) : SH (shw x) [] := fun L1 b l k q =>
  nk_known (kn.mono l.1) (f.mono (fun _ => _root_.id) l) fun v => q v L1 b .rfl (List.nil_subset _)

/-! The terms of a row. -/
theorem Fm.ps {t a} (u) (m : u ∈ a) (p : PS u) (g : ∀ x ∈ a, FF x)
    (ht : t = .out → ∃ e i l, G2 e ∧ a = e.co ET 1 i :: l := by exact nofun) : FF (.h t a) := .h t a (.inl ⟨⟨u, m, p⟩, ht⟩) g
theorem fm_k2 (a) (l : List Nat) : FF (.h .key (vrT a :: l.map .w)) := .ps _ (.head _) (.vr a) (List.forall_mem_cons.2
  ⟨.ps _ (.head _) (.atom _) (List.forall_mem_cons.2 ⟨.atom _, fm_ws [4]⟩), fm_ws l⟩)
theorem fm_ak {a : Fin U} {b} (p : PS b) (f : FF b) : FF (.h .ak [((ET).K a).avk, b]) :=
  .ps _ (.tail _ (.head _)) p (by simp only [List.forall_mem_cons]; exact ⟨.w _, f, nofun⟩)
theorem ps_nk (a : Fin U) (k) : PS (((ET).K a).nk k) := .k2 a [2, k] (by simp)
theorem ps_β (a : Fin U) (k) : PS (((ET).K a).β k) := .k2 a [1, k] (by simp)
theorem fm_pk (a k) : FF (tt (.pk a k)) := .ps _ (.tail _ (.head _)) (.free _ _ _ (by simp) (.head _) (ps_nk a k)) (by
  simp only [List.forall_mem_cons]
  exact ⟨fm_ak (ps_β a k) (fm_k2 a [1, k]), .ps _ (.head _) (ps_nk a k) (List.forall_mem_singleton.2 (fm_k2 a [2, k])), nofun⟩)
theorem PkT.fm {y} (h : PkT (U := U) P S rs y) : FF y := by
  rcases h with h | ⟨a, k, rfl⟩; obtain ⟨v, rfl⟩ := isW_iff.1 h; exact .w v; exact fm_pk a k
theorem fm_nf (a k f) {r p} (h : FF r) (g : FF p) : FF (tt (.nf a k r p f)) :=
  .ps _ (.head _) (.free _ _ _ (by simp) (.head _) (ps_nk a k)) (List.forall_mem_cons.2 ⟨.ps _ (.head _) (ps_nk a k) (by
    simp only [List.forall_mem_cons]; exact ⟨fm_k2 a [2, k], fm_ak (ps_β a k) (fm_k2 a [1, k]), h, g, nofun⟩), fm_ws [f]⟩)
theorem EF.co {e} (k : EF P S rs G2 L e) (r i) : FF (e.co ET r i) := by
  refine .ps _ (.head _) (.k2 e.a [3] (by simp)) (List.forall_mem_cons.2 ⟨fm_k2 e.a [3], fun x m => ?_⟩)
  obtain ⟨⟨j, z⟩, -, c, d⟩ := k
  change x ∈ e.z :: (e.q.args ++ [_]) at m
  simp only [Req.args, nats, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
    List.not_mem_nil, or_false, List.cons_append] at m
  rcases m with rfl | rfl | ((((⟨y, m, rfl | rfl | rfl | rfl | rfl⟩ | rfl | ⟨y, m, rfl | rfl⟩) |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | ⟨_, -, rfl⟩) | rfl | ⟨_, -, rfl⟩) | rfl <;>
    try exact .w _
  exacts [z ▸ .atom _, (d y m).1, (d y m).2.1, (d y m).2.2.1,
    let ⟨i, m⟩ := List.mem_iff_getElem?.1 m; (c (some i) _ _ m).fm, (c none _ 0 rfl).fm]
theorem EF.rc {e} (k : EF P S rs G2 L e) (i) : FF (tt (rcId e i)) := by cases i <;> exact k.co ..
theorem EF.ρ {e} (k : EF P S rs G2 L e) : FF (rho (ET).H ((ET).K e.a) e.q e.z e.dec) := by
  refine .ps _ (.head _) (.co e 7 1 (by simp)) ?_
  simp only [List.forall_mem_cons]
  refine ⟨k.co .., ?_, nofun⟩
  unfold ground; split
  · exact KnS.fm (.h _ _ (List.forall_mem_singleton.2 (.w _)))
  · split
    · rename_i x h
      obtain ⟨⟨y | y, i⟩, m, q⟩ := List.exists_of_findSome?_eq_some h <;> cases q
      exact (k.ins _ (by simpa [Req.acts] using List.mem_of_getElem? (mem_order.1 m))).2.2.2
    · exact .w _
theorem EF.pad {e} (k : EF P S rs G2 L e) (i) : FF (tt (.pad e i)) :=
  .ps _ (.tail _ (.head _)) (.co e 2 _ (by simp)) (by simp only [List.forall_mem_cons]; exact ⟨k.ρ, k.co .., nofun⟩)
section
variable (b : BaseCore P S rs G G2 L) {e : Entry U T} (g : G2 e)
  (o : ∀ i y v, Src e i y v → tm P (envT S rs) (rcId e i) ∈ L → KnS L y ∧ (i.isSome → tm P (envT S rs) (psId P e i) ∈ L))
include b g o
theorem BaseCore.κ {i y v} (s : Src e i y v) : FF (.h .own [tt (rcId e i), y]) ∧ (tt (rcId e i) ∈ L → KnS L (.h .own [tt (rcId e i), y])) := by
  have k := b.ef e (b.sub e g)
  have : tt (rcId e i) ∈ L → ∀ x ∈ [tt (rcId e i), y], KnS L x := fun m => by
    simp only [List.forall_mem_cons]; exact ⟨.mem m, (o i y v s m).1, nofun⟩
  exact ⟨.h _ _ (.inr (.inr ⟨e, i, ⟨g, nofun⟩, .inl (.head _), this⟩)) (by
    simp only [List.forall_mem_cons]; exact ⟨k.rc i, (k.src _ _ _ s).fm, nofun⟩), fun m => .h _ _ (this m)⟩
theorem BaseCore.cm0 {i y v} (s : Src e i y v) (p : FF (tt (psId P e i))) (q : tt (rcId e i) ∈ L → tt (psId P e i) ∈ L) : FF (tt (.cm e i y v)) := by
  rw [tm, tm_rc, tm_ps]
  refine .h _ _ (.inr (.inr ⟨e, i, ⟨g, nofun⟩, .inr ⟨y, .head _⟩, fun m => ?_⟩)) ?_ <;> simp only [List.forall_mem_cons]
  exacts [⟨(b.κ g o s).2 m, .mem (q m), .w _, nofun⟩, ⟨(b.κ g o s).1, p, .w _, nofun⟩]
theorem BaseCore.item {it} (m : it ∈ items (ET).H ((ET).K e.a) e.q e.z e.dec) : (PS it.β ∧ FF it.β) ∧
    PS (alpha (ET).H it.d.spend it.d.θ ((it.d.N.tri (ET).H).cm (ET).H)) ∧
    FF (alpha (ET).H it.d.spend it.d.θ ((it.d.N.tri (ET).H).cm (ET).H)) := by
  have k := b.ef e (b.sub e g)
  obtain ⟨x, m0, rfl⟩ := List.mem_map.1 m
  obtain ⟨q, m'⟩ := List.mem_iff_getElem?.1 m0
  rcases ord_cases (E := ET) e (ord_lt m') with ⟨i, y, a, c⟩ | ⟨i, y, a, c⟩ <;> cases m'.symm.trans c
  · exact ⟨⟨ps_β _ _, fm_k2 e.a [1, _]⟩, .free _ _ _ (by simp) (.head _) (.co e 1 _ (by simp)), .ps _ (.head _) (.co e 1 _ (by simp)) (by
      simp only [List.forall_mem_cons]; exact ⟨k.co .., (k.ins _ (List.mem_of_getElem? a)).2.2.2, nofun⟩) fun _ => ⟨e, _, _, g, rfl⟩⟩
  · exact ⟨⟨.co e 4 _ (by simp), k.co ..⟩, .free _ _ _ (by simp) (.head _) (.co e 1 _ (by simp)), .ps _ (.head _) (.co e 1 _ (by simp)) (by
      simp only [List.forall_mem_cons]; exact ⟨k.co .., b.cm0 g o (i := some i) a (k.pad i) (fun m => (o (some i) _ _ a m).2 rfl), nofun⟩) fun _ => ⟨e, _, _, g, rfl⟩⟩
theorem BaseCore.A0 (hP : P.Ok) {j} (hj : j < e.q.c P) : FF (tt (.A e j)) := by
  have k := b.ef e (b.sub e g)
  have γ : PS (.h .rng [e.co ET 6 j, .w 0, .w (e.q.c P)]) := .free _ _ _ (by simp) (.head _) (.co e 6 j (by simp))
  refine .ps _ (.head _) (.free _ _ _ (by simp) (.head _) γ) ?_
  simp only [List.forall_mem_cons]
  refine ⟨.ps _ (.head _) γ (List.forall_mem_cons.2 ⟨.ps _ (.head _) (.co e 6 j (by simp))
    (List.forall_mem_cons.2 ⟨k.co .., fm_ws [_, _]⟩), fun x m => ?_⟩),
    .ps _ (.tail _ (.head _)) (.free _ _ _ (by simp) (.head _) (.co e 7 1 (by simp))) ?_, nofun⟩
  · obtain ⟨β, m0, rfl⟩ := List.mem_map.1 m
    rcases List.mem_append.1 m0 with m1 | m1 <;> obtain ⟨it, m', rfl⟩ := List.mem_map.1 m1
    exacts [fm_ak (b.item g o (chunk_sub m')).1.1 (b.item g o (chunk_sub m')).1.2, fm_ak (.co e 5 _ (by simp)) (k.co ..)]
  simp only [List.forall_mem_cons]
  refine ⟨?_, k.ρ, .w _, .w _, .w _, nofun⟩
  have lt : j * P.C < (items (ET).H ((ET).K e.a) e.q e.z e.dec).length := by
    rw [items, List.length_map, show (order ..).length = _ from ord_len (E := ET) e]
    have := (Nat.le_div_iff_mul_le hP.C).1 (show j + 1 ≤ (e.q.n + P.C - 1) / P.C from hj)
    have := hP.C; rw [Nat.succ_mul] at *; omega
  have m0 := mem_chunk hP lt; rw [Nat.mul_div_cancel _ hP.C] at m0
  refine .ps _ ?_ (b.item g o (chunk_sub m0)).2.1 fun x m => ?_
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m0, rfl⟩, rfl⟩))
  simp only [DCell.bArgs, bArgs, dcell, List.mem_append, List.mem_map, List.mem_singleton] at m
  rcases m with (⟨_, ⟨it, m, rfl⟩, rfl⟩ | m) | rfl
  · exact (b.item g o (chunk_sub m)).2.2
  · exact List.eq_of_mem_replicate m ▸ .w _
  · split_ifs
    · have := b.κ g o (i := none) (v := 0) rfl
      exact .h _ _ (.inr (.inr ⟨e, none, ⟨g, nofun⟩, .inr ⟨_, .head _⟩, fun m => by
        simp only [List.forall_mem_cons]; exact ⟨this.2 m, .w _, .w _, nofun⟩⟩)) (List.forall_mem_cons.2 ⟨this.1, fm_ws [_, _]⟩)
    · exact .w _
omit o in
theorem BaseCore.cpos (hP : P.Ok) : e.q.c P - 1 < e.q.c P :=
  Nat.sub_lt (Nat.div_pos (by have := (b.ef e (b.sub e g)).n; omega) hP.C) Nat.one_pos
end
theorem BaseCore.Ax (b : BaseCore P S rs G G2 L) (hP : P.Ok) {e x} (g : G e) (ng : ¬ G2 e) (kr : tt (rcId e none) ∈ L) (kp : KnS L e.q.pks)
    (o : ∀ i y v, Src e (some i) y v → tt (rcId e (some i)) ∈ x :: L → tt (.pad e i) ∈ L) :
    Fx P S rs G G2 L x (tt (.A e (e.q.c P - 1))) ∧ ∀ t a, tt (.A e (e.q.c P - 1)) = .h t a → ∃ u ∈ a, PS u := by
  have k := b.ef e g
  have hj : e.q.c P - 1 < e.q.c P := Nat.sub_lt (Nat.div_pos (by have := k.n; omega) hP.C) Nat.one_pos
  generalize e.q.c P - 1 = j at hj
  have κ : ∀ i y v, Src e i y v → Fx P S rs G G2 L x (.h .own [tt (rcId e i), y]) := fun i y v s =>
    have : ∀ u ∈ [tt (rcId e i), y], FF u := by simp only [List.forall_mem_cons]; exact ⟨k.rc i, (k.src _ _ _ s).fm, nofun⟩
    .h _ _ (.inl ⟨nofun, fun u m => .inl (this u m)⟩) fun u m => .fm (this u m)
  have item : ∀ it ∈ items (ET).H ((ET).K e.a) e.q e.z e.dec, (PS it.β ∧ FF it.β) ∧
      PS (alpha (ET).H it.d.spend it.d.θ ((it.d.N.tri (ET).H).cm (ET).H)) ∧
      Fx P S rs G G2 L x (alpha (ET).H it.d.spend it.d.θ ((it.d.N.tri (ET).H).cm (ET).H)) := fun it m => by
    obtain ⟨z, m0, rfl⟩ := List.mem_map.1 m
    obtain ⟨q, m'⟩ := List.mem_iff_getElem?.1 m0
    rcases ord_cases (E := ET) e (ord_lt m') with ⟨i, y, a, c⟩ | ⟨i, y, a, c⟩ <;> cases m'.symm.trans c
    · exact ⟨⟨ps_β _ _, fm_k2 e.a [1, _]⟩, .free _ _ _ (by simp) (.head _) (.co e 1 _ (by simp)), .fm (.ps (t := .sp) _ (.head _) (.co e 1 _ (by simp)) (by
        simp only [List.forall_mem_cons]; exact ⟨k.co .., (k.ins _ (List.mem_of_getElem? a)).2.2.2, nofun⟩))⟩
    · exact ⟨⟨.co e 4 _ (by simp), k.co ..⟩, .free _ _ _ (by simp) (.head _) (.co e 1 _ (by simp)),
        .h .out _ (.inr ⟨e, i, y.1, y.2, g, ng, a, .inr ⟨rfl, rfl⟩⟩) (by
          simp only [List.forall_mem_cons]
          exact ⟨.fm (k.co ..), .h .cm _ (.inr ⟨e, i, y.1, y.2, g, ng, a, .inl ⟨rfl, rfl, o i _ _ a, k.pad i⟩⟩) (by
            simp only [List.forall_mem_cons]; exact ⟨κ (some i) _ _ a, .fm (k.pad i), .fm (.w _), nofun⟩), nofun⟩)⟩
  have γ : PS (.h .rng [e.co ET 6 j, .w 0, .w (e.q.c P)]) := .free _ _ _ (by simp) (.head _) (.co e 6 j (by simp))
  have ρ : PS (rho (ET).H ((ET).K e.a) e.q e.z e.dec) := .free _ _ _ (by simp) (.head _) (.co e 7 1 (by simp))
  have lt : j * P.C < (items (ET).H ((ET).K e.a) e.q e.z e.dec).length := by
    rw [items, List.length_map, show (order ..).length = _ from ord_len (E := ET) e]
    have := (Nat.le_div_iff_mul_le hP.C).1 (show j + 1 ≤ (e.q.n + P.C - 1) / P.C from hj)
    have := hP.C; rw [Nat.succ_mul] at *; omega
  have m0 := mem_chunk hP lt; rw [Nat.mul_div_cancel _ hP.C] at m0
  have ba : ∀ u ∈ (dcell P (ET).H ((ET).K e.a) e.q e.z e.dec j).bArgs P (ET).H, (PS u ∨ KnS L u) ∧ Fx P S rs G G2 L x u := fun u m => by
    simp only [DCell.bArgs, bArgs, dcell, List.mem_append, List.mem_map, List.mem_singleton] at m
    rcases m with (⟨_, ⟨it, m, rfl⟩, rfl⟩ | m) | rfl
    · exact (item _ (chunk_sub m)).2.imp_left .inl
    · exact List.eq_of_mem_replicate m ▸ ⟨.inr (.w _), .fm (.w _)⟩
    · split_ifs
      · have : ∀ u ∈ [Tm.h .own [tt (rcId e none), e.q.pks], .w e.q.w, .w e.q.cap], KnS L u := by
          simp only [List.forall_mem_cons]
          exact ⟨.h _ _ (by simp only [List.forall_mem_cons]; exact ⟨.mem kr, kp, nofun⟩), .w _, .w _, nofun⟩
        exact ⟨.inr (.h _ _ this), .h _ _ (.inl ⟨nofun, fun u m => .inr (.inr (this u m))⟩) (by
          simp only [List.forall_mem_cons]; exact ⟨κ none _ 0 rfl, .fm (.w _), .fm (.w _), nofun⟩)⟩
      · exact ⟨.inr (.w _), .fm (.w _)⟩
  refine ⟨.h _ _ (.inl ⟨nofun, ?_⟩) ?_, by rintro _ _ ⟨⟩; exact ⟨_, .head _, .free _ _ _ (by simp) (.head _) γ⟩⟩ <;>
    simp only [List.forall_mem_cons]
  · exact ⟨.inr (.inl (.free _ _ _ (by simp) (.head _) γ)), .inr (.inl (.free _ _ _ (by simp) (.tail _ (.head _)) ρ)), nofun⟩
  refine ⟨.fm (.ps _ (.head _) γ (List.forall_mem_cons.2 ⟨.ps _ (.head _) (.co e 6 j (by simp))
    (List.forall_mem_cons.2 ⟨k.co .., fm_ws [_, _]⟩), fun x m => ?_⟩)), .h _ _ (.inl ⟨nofun, ?_⟩) ?_, nofun⟩
  · obtain ⟨β, m0, rfl⟩ := List.mem_map.1 m
    rcases List.mem_append.1 m0 with m1 | m1 <;> obtain ⟨it, m', rfl⟩ := List.mem_map.1 m1
    exacts [fm_ak (item _ (chunk_sub m')).1.1 (item _ (chunk_sub m')).1.2, fm_ak (.co e 5 _ (by simp)) (k.co ..)]
  all_goals simp only [List.forall_mem_cons]
  · exact ⟨.inr (.inl (.free _ _ _ (by simp) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m0, rfl⟩, rfl⟩))) (item _ (chunk_sub m0)).2.1)), .inl k.ρ, .inl (.w _), .inl (.w _), .inl (.w _), nofun⟩
  · exact ⟨.h _ _ (.inl ⟨nofun, fun u m => .inr (ba u m).1⟩) fun u m => (ba u m).2, .fm k.ρ, .fm (.w _), .fm (.w _), .fm (.w _), nofun⟩
theorem BaseFixed.A (b : BaseFixed P S rs G G2 L) {e} (g : G2 e) (hP : P.Ok) {j} (hj : j < e.q.c P) : FF (tt (.A e j)) :=
  b.A0 g (fun i y v s m => (b.op e i y v (b.sub e g) s m).imp_right fun q _ => q) hP hj
theorem BaseFixed.cm (b : BaseFixed P S rs G G2 L) {e} (g : G2 e) {i y v} (s : Src e i y v) (p : FF (tt (psId P e i))) : FF (tt (.cm e i y v)) :=
  b.cm0 g (fun i y v s m => (b.op e i y v (b.sub e g) s m).imp_right fun q _ => q) s p fun m => (b.op e i y v (b.sub e g) s m).2
theorem BaseFixed.ps (b : BaseFixed P S rs G G2 L) {e} (g : G2 e) (hP : P.Ok) (i) : FF (tt (psId P e i)) := by
  cases i; exacts [b.A g hP (b.cpos g hP), (b.ef e (b.sub e g)).pad _]
end PrunedLedger

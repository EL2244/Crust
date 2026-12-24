import WalletProgram.EqualPicksEngine
import WalletProgram.BlindnessLaw
import WalletProgram.ReadKidCalls
/-! LawEn on the recursive design: the engine holds the node's blocks. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames List
variable {cf : Conf} {X : Xt} {st : Bool} (F : Fit cf X) (U : Univ (linkK cf X st).prog)
def EgOn (e : Eg) (c : List OnceLinks.Blk) : Prop := U.ch c ∧ e.ids = c.map (netW cf X).id ∧ blks e.ch = nodeK cf X c
variable {U}
theorem node_drop : ∀ n c, (nodeK cf X c).drop n = nodeK cf X (c.drop n) | 0, _ => rfl | _ + 1, [] => rfl | n + 1, _ :: c => node_drop n c
theorem node_len : ∀ c, (nodeK cf X c).length = c.length | [] => rfl | _ :: c => congrArg (· + 1) (node_len c)
theorem ch_drop : ∀ n {c}, U.ch c → U.ch (c.drop n) | 0, _, h => h | _ + 1, [], h => h | n + 1, _ :: _, h => ch_drop n h.2
theorem EgOn.cut {e c} (h : EgOn U e c) (f) : EgOn U (e.cut f) (c.drop (c.length - f)) := by
  have l : e.ch.length = c.length := by simpa [blks, node_len] using congrArg length h.2.2
  exact ⟨ch_drop _ h.1, by simp [Eg.cut, h.2.1], by rw [← node_drop, ← h.2.2]; simp [Eg.cut, blks, l]⟩
theorem EgOn.top {e c} (h : EgOn U e c) : e.ids.headD initId = HushGames.tipOf (N := netW cf X) c := by rw [h.2.1]; cases c <;> rfl
include F
theorem EgOn.take (uq : ∀ a b, U.ch a → U.ch b → HushGames.tipOf a = HushGames.tipOf b → a = b) {e y c b d x} (h : EgOn U e c) (u : U.ch (b :: d)) (far : Far cf x.2 b) (z : hxK x.1 = b.1) (t : egTake cf e x = some y) :
    EgOn U y (b :: d) ∧ y.lie = e.lie ∧ y.ids.headD initId = x.1.id := by
  simp only [egTake, Option.ite_none_right_eq_some, Option.map_eq_some_iff, beq_iff_eq] at t; obtain ⟨p, B, r, rfl⟩ := t; have hd := law_hd F u z
  cases uq c d h.1 u.2 (h.top.symm.trans (p.symm.trans (congrArg (·.2.1) hd))); refine ⟨⟨u, congr (congrArg _ (congrArg (·.1) hd)) h.2.1, congr (congrArg _ ?_) h.2.2⟩, rfl, rfl⟩
  obtain ⟨h', x⟩ := x; have T := (took F u).2.2 _ _ rfl; obtain ⟨i, n, -⟩ := took F u.2
  have ds (w : (lnK cf.d).word (cutB x).2.toList = h'.laneH) := ds_bind (d := cf.d) (a := (cutB x).2) (b := ⟨b.2.2.toArray⟩) ((ba_list b.2.2).symm ▸ T.word.2)
    (by rw [ba_list b.2.2, w, T.word.1, ← z]; rfl) ((ba_list b.2.2).symm ▸ far.2.1) ((ba_list b.2.2).symm ▸ far.2.2)
  have hw : (b.1.anc, b.1.wtx) = (h'.anc, h'.wtx) := by rw [← z]; rfl
  have pl := T.pool; rw [hw] at pl
  obtain ⟨y, dy, r⟩ := Option.bind_eq_some_iff.1 r; obtain ⟨z, sz, r⟩ := Option.bind_eq_some_iff.1 r; cases r
  have s : (netK cf.d).stOf (nodeK cf X c) = (OnceLinks.state (setup cf X) c).1 := by show (archM _ _).st = _; rw [archM_eq]; exact i.arch.1
  have ln : (OnceLinks.state (setup cf X) c).1.n = c.length := by simpa [n] using (idx_le (fun t => F.ok _) i).1
  erw [h.2.2, s] at sz; have sz := spv_inv (d := cf.d) sz; rw [show cutX cf.d x = cutB x by simp only [cutX, F.builtLane, ite_true, cutB]] at sz
  obtain ⟨_, q, a, rfl, -⟩ := acc_inv sz.2; rw [ln] at a; have d := ds (sz.1 F.builtLane)
  cases ((full_sound F.num (F.ok _).on (F.ok _).C.1 a pl).resolve_right (far.1 _)).2
  simp [keep, addM, d.1]
def lawEn (uq : ∀ a b, U.ch a → U.ch b → HushGames.tipOf a = HushGames.tipOf b → a = b) (far : ∀ m b c, U.msg (.eng m) → U.ch (b :: c) → ∀ x ∈ m.2.1, Far cf x.2 b) : ConsentProgram.LawEn U (lawB cf X st) where
  Gd e := e.lie = none ∧ ∃ c, EgOn U e c; top e := e.ids.headD initId
  new _ := ⟨rfl, [], trivial, rfl, rfl⟩; boot _ _ := id; start _ _ _ h := ⟨h.1, _, h.2.choose_spec.cut _⟩
  lane e _ m h t := by
    rcases m with _ | ⟨hs, f, bs, _⟩; exact ⟨h, rfl⟩
    dsimp only [lawB, laneK]; split; rotate_left; exact ⟨h, rfl⟩
    rename_i y z; obtain ⟨z, w⟩ := Option.filter_eq_some_iff.1 z; simp only [Bool.and_eq_true, decide_eq_true_eq, all_eq_true, contains_iff_mem] at w; obtain ⟨t1, t2⟩ := t _ rfl
    have a : ∀ (l : List _) e, l ⊆ bs → (e.lie = none ∧ ∃ c, EgOn U e c) → l.foldlM (egTake cf) e = some y → (y.lie = none ∧ ∃ c, EgOn U y c) ∧ (l.getLast?.map (·.1.id)).getD (e.ids.headD initId) = y.ids.headD initId := fun l => by
      induction l with
      | nil => rintro _ _ h ⟨⟩; exact ⟨h, rfl⟩
      | cons x l i =>
        intro e s ⟨h, c, o⟩ z; obtain ⟨u, z, r⟩ := Option.bind_eq_some_iff.1 z; obtain ⟨b, d, p, q⟩ := t2 _ (w.2 x (s mem_cons_self)); obtain ⟨v1, v2, v3⟩ := o.take F uq p (far _ b d t1 p x (s mem_cons_self)) q.symm z
        refine (i u (subset_of_cons_subset s) ⟨v2.trans h, _, v1⟩ r).imp_right fun j => ?_; rw [← j, getLast?_cons, v3]; cases l.getLast? <;> rfl
    refine (a bs (Eg.cut e f) (fun _ => id) ⟨h.1, _, h.2.choose_spec.cut f⟩ z).imp_right fun j => ?_; rw [← j]
    obtain rfl | ⟨l, x, rfl⟩ := eq_nil_or_concat bs; (cases z; have := w.1.2; simp [Eg.cut] at this; omega)
    simp [zipIdx_append, hd]
  park e e' h h' t _ _ := by
    obtain ⟨n, c, o⟩ := h; obtain ⟨n', c', o'⟩ := h'; cases uq c c' o.1 o'.1 (o.top.symm.trans (t.trans o'.top)); cases st; rfl
    show parked cf (oraK ..) = parked cf (oraK ..); funext k ch x b; simp only [oraK, show e.lie = _ from n, show e'.lie = _ from n', show blks e.ch = _ from o.2.2, show blks e'.ch = _ from o'.2.2]; cases x <;> rfl
theorem gives_en : OnceLinks.Gives (callsC cf X st) fun _ U => (∀ a b, U.ch a → U.ch b → HushGames.tipOf a = HushGames.tipOf b → a = b) → Nonempty (ConsentProgram.LawEn U (lawB cf X st)) := by
  refine ⟨(gives_read F).1, fun G ms a _ s k uq => ⟨lawEn F uq fun m b c v u x w => ?_⟩⟩
  have I := of_in G ms; obtain ⟨⟨_, _, m, -⟩, -⟩ := u
  have mb : b.2 ∈ raws cf X st (.of G ms) := mem_append_right _ (mem_map_of_mem (I.blk m))
  have mx : cutL x ∈ raws cf X st (.of G ms) := mem_append_left _ <| mem_map_of_mem <| mem_flatMap.2 ⟨_, I.msg v, w⟩
  have d {y c t} (m : y ∈ raws cf X st (.of G ms)) (u : t ∈ HeaderBytes.calls (cf.d.sel c).P cf.d.o y.1) : t ∈ a.D := s.D (mem_flatMap.2 ⟨y, m, mem_flatMap.2 ⟨c, by cases c <;> simp, u⟩⟩)
  have l {y t} (m : y ∈ raws cf X st (.of G ms)) (u : t ∈ laneD y.2) : OnceLinks.Call.lane t.1 t.2 ∈ a.list := mem_append_right _ (s.X (mem_append_left _ (mem_flatMap.2 ⟨y, m, mem_map_of_mem u⟩)))
  refine ⟨fun c ⟨_, p, _, q, n, e⟩ => n (k.nc.1 _ (d mx p) _ (d mb q) e), fun _ p _ q e => ?_, fun _ p e => ?_⟩
  · have := OnceLinks.Call.lane.inj (k.same _ (l mx p) _ (l mb q) _ rfl rfl (congrArg some e.symm)); exact Prod.ext this.1 this.2
  · exact absurd (k.big _ (l mb p) rfl _ (congrArg some e)) (by decide)
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.gives_en

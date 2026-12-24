import TowerZeroKnowledge.HonestProverMeaning
import TowerZeroKnowledge.TowerNodeHiding
import TowerZeroKnowledge.PostProcessing
/-! Release: on coins that parse and avoid 0, 1, neither the prover nor VMX's tree stops before fold 8, and the view is released iff the three rank tests (on coins only) pass. The bundle. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (PR pinm D2 m8 TTests T4')
section
variable {K A B Msg Cell α β C : Type} {G : Cell → Prop}
/-- no abort while all coins are in G -/
def Tot (G : Cell → Prop) (φ : α → Prop) : PT A Cell α → Prop
  | .ret a => φ a
  | .abort => False
  | .send _ k => Tot G φ k
  | .coin k => ∀ y, G y → Tot G φ (k y)
theorem Tot.bind {φ : α → Prop} {ψ : β → Prop} {p : PT A Cell α} {f} (a : Tot G φ p) (b : ∀ x, φ x → Tot G ψ (f x)) : Tot G ψ (p.bind f) := by
  induction p with
  | ret x => exact b x a
  | abort => exact a
  | send _ _ ih => exact ih a
  | coin _ ih => exact fun y g => ih y (a y g)
theorem Tot.map {φ : α → Prop} {g : A → B} {p : PT A Cell α} (a : Tot G φ p) : Tot G φ (p.map g) := by
  induction p with
  | ret x => exact a
  | abort => exact a
  | send _ _ ih => exact ih a
  | coin _ ih => exact fun y g => ih y (a y g)
theorem Tot.chal' {φ : α → Prop} {π : Cell → Option C} {ψ : C → Prop} {k : C → PT A Cell α} (h : ∀ y, G y → ∃ c, π y = some c ∧ ψ c) (a : ∀ c, ψ c → Tot G φ (k c)) : Tot G φ (chal π k) := fun y g => by
  obtain ⟨c, e, s⟩ := h y g; simp only [e]; exact a c s
theorem Tot.chal {φ : α → Prop} {π : Cell → Option C} {k : C → PT A Cell α} (h : ∀ y, G y → π y ≠ none) (a : ∀ c, Tot G φ (k c)) : Tot G φ (chal π k) :=
  .chal' (ψ := fun _ => True) (fun y g => (Option.ne_none_iff_exists'.mp (h y g)).imp fun _ e => ⟨e, trivial⟩) fun c _ => a c
theorem Tot.join {enc : List K → Msg} {φ : β → α → Prop} {ψ} {p : PT K Cell β} {V} (s : Fq enc id φ p V) : Tot G ψ p → Tot G (fun o => φ o.1 o.2) (join enc p V) := by
  induction s with
  | ret h => exact fun _ => h
  | abort => exact False.elim
  | send _ ih => rw [List.map_id] at ih; exact ih
  | coin _ ih => exact fun a y g => ih y (a y g)
theorem Tot.play {φ : α → Prop} {p : PT A Cell α} {S} (g : ∀ h, G (S h)) : ∀ h, Tot G φ p → play S p h ≠ none := by
  induction p with
  | ret x => exact fun _ _ => Option.some_ne_none _
  | abort => exact fun _ => False.elim
  | send _ _ ih => exact fun _ => ih _
  | coin _ ih => exact fun _ a => ih _ _ (a _ (g _))
end
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] {G : Cell → Prop}
def Gc (G : Cell → Prop) (π : Cell → Option K) : Prop := ∀ y, G y → ∃ c, π y = some c ∧ c ≠ 0 ∧ c ≠ 1
theorem Gc.ne {π : Cell → Option K} (h : Gc G π) (y) (g : G y) : π y ≠ none := let ⟨_, e, _⟩ := h y g; e ▸ Option.some_ne_none _
theorem rT_tot {π : Cell → Option K} (h : Gc G π) {D w ix k N T u} : Tot G (fun r => r.length = N ∧ ∀ c ∈ r, c ≠ 0 ∧ c ≠ 1) (rT π D w ix k N T u) := by
  suffices ∀ m rs, rs.length + m = N → (∀ c ∈ rs, c ≠ 0 ∧ c ≠ 1) → Tot G (fun r => r.length = N ∧ ∀ c ∈ r, c ≠ 0 ∧ c ≠ 1) (rq π _ m rs) from this N [] (by simp) (by simp)
  intro m; induction m with
  | zero => exact fun _ e a => ⟨e, a⟩
  | succ m ih => exact fun rs e a => Tot.chal' h fun c s => ih _ (by simp; omega) (List.forall_mem_append.mpr ⟨a, by simpa using s⟩)
theorem eqT_nz2 : ∀ (r : List K) i, i < 2 ^ r.length → (∀ c ∈ r, c ≠ 0 ∧ c ≠ 1) → eqT r i ≠ 0
  | [], i, l, _ => by simp at l; simp [eqT, l]
  | c :: r, i, l, a => mul_ne_zero (by have := a c (by simp); split_ifs; exacts [sub_ne_zero.mpr this.2.symm, this.1]) (eqT_nz2 r _ (by rw [List.length_cons, pow_succ] at l; omega) fun x m => a x (.tail _ m))
theorem qlayers_tot {s : Src K Cell} (h : ∀ g, Gc G (s.ch g)) {Y : Sys K} {ni fi nJ W kl} : ∀ l c, Tot G (fun _ => True) (Y.qlayers s ni fi nJ W kl l c) := by
  have f : ∀ k l c, Tot G (fun _ => True) (Y.qfront s ni fi nJ W k l c) := fun _ _ _ => (rT_tot (h _)).bind fun _ _ => Tot.chal (h _).ne fun _ => trivial
  have g : ∀ k l c, Tot G (fun _ => True) (Y.qslot s ni fi nJ W k l c) := fun _ _ _ => (rT_tot (h _)).bind fun _ _ => trivial
  intro l; induction l with
  | zero => intro _; rw [Sys.qlayers]; exact (f _ _ _).bind fun _ _ => (g _ _ _).bind fun _ _ => trivial
  | succ l ih => intro _; rw [Sys.qlayers]; exact (f _ _ _).bind fun _ _ => (rT_tot (h _)).bind fun _ _ => (g _ _ _).bind fun _ _ => (ih _).bind fun _ _ => trivial
namespace Mk
/-- cells in G parse at every draw, single coins avoid 0 and 1 -/
def Gs {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (G : Cell → Prop) : Prop :=
  (∀ g, Gc G (N.s.ch g)) ∧ Gc G N.L0.fch ∧ ∀ y, G y → (∀ g n, N.s.chv g n y ≠ none) ∧ Z.top y ≠ none ∧ Z.c0 y ≠ none ∧ Z.c1 y ≠ none ∧ Z.cb y ≠ none ∧ Z.cb2 y ≠ none ∧ N.L0.pin y ≠ none ∧ N.L0.qch y ≠ none
variable {P : Slot K} {A : Clms K} {Z : Mk K Cell P A} {N : Core K Msg Cell S} {dX : S → T3 K} {x : S} {f p : ℕ → K} {enc ε Fq Mc Ac Rc JR p0}
  (z : Z.g.TZ N (Z.Y N) Fq Mc Ac Rc JR p0) (h : Z.OK N ε ∧ Z.YOK N enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : Z.g.Hon N dX Z.Rel (Z.Y N) x f)
  (g : Z.Gs N G)
include z h hd H g
theorem JJoin_tot (η) : Tot G (fun _ => True) (Z.JJoin N dX x enc p0 η f p) := by
  obtain ⟨a, b, c⟩ := g
  have t := Tot.join (G := G) (ψ := fun _ => True) (P0_fq (T0 := (eqT · p0 ≠ 0)) (p := p) (sl := MkT.slp N η (PR N η f p)) h hd z.tf.2.1 H z.k.2.2.2.2.1 z.k.2.2.2.1
    ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩) ((Tot.join (ψ := fun _ => True) (q1_fq h hd H).map (Tot.map ?_)).bind fun _ _ => Tot.map ?_)
  · have := t.bind (f := .ret) (ψ := fun _ => True) fun _ _ => trivial
    rwa [show ∀ q : PT K Cell _, q.bind .ret = q from fun q => by induction q <;> simp_all [PT.bind]] at this
  · exact (Tot.chal (c · · |>.2.1) fun _ => qlayers_tot a _ _).bind fun _ _ => Tot.bind (φ := fun _ => True)
      (Tot.chal (c · · |>.2.2.1) fun _ => (rT_tot (a _)).bind fun _ _ => Tot.chal (c · · |>.2.2.2.1) fun _ => Tot.chal (a _).ne fun _ => trivial) fun _ _ => trivial
  refine Tot.bind (φ := fun _ => True) (Tot.chal (c · · |>.2.2.2.2.1) fun _ => Tot.bind (φ := fun _ => True) ((rT_tot (a _)).bind fun r l => ?_) fun _ _ => Tot.bind (φ := fun _ => True)
    (Tot.chal (a _).ne fun _ => (rT_tot (a _)).bind fun _ _ => Tot.chal (a _).ne fun _ => Tot.chal (c · · |>.1 _ _) fun _ => trivial) fun _ _ => trivial)
    fun _ _ => (rT_tot b).bind fun _ _ => Tot.chal (c · · |>.2.2.2.2.2.1) fun _ => trivial
  rw [check, if_pos (eqT_nz2 r _ (l.1 ▸ z.k.2.2.2.2.2) l.2)]
  exact Tot.chal (c · · |>.1 _ _) fun _ => (rT_tot (a _)).bind fun _ _ => trivial
theorem join_tot (η) : Tot G (fun _ => True) ((Z.JJoin N dX x enc p0 η f p).bind fun o => .send (m8 N η f p o.1 o.2.2.2.1) <| chal N.L0.fch fun y => .ret (D2 f p o.1.2.2 y)) :=
  (JJoin_tot z h hd H g η).bind fun _ _ => Tot.chal g.2.1.ne fun _ => trivial
theorem release {cs} (k : ∀ n, G (cs n)) : ∃ η X1 X2 o1 b1 o2 F w, N.L0.pin (cs 1) = some η ∧ Z.Run N dX x enc p0 η f p cs X1 X2 o1 b1 o2 F ∧ N.L0.qch (cs (X1.length + X2.length + 6)) = some w ∧
    (view (fx cs) (Z.prover N dX x enc Fq Mc JR p0 f p) ≠ none ↔ TTests Fq JR o2 ∧ T4' N Fq Mc η w.1) := by
  obtain ⟨η, e⟩ := Option.ne_none_iff_exists'.mp (g.2.2 _ (k 1)).2.2.2.2.2.2.1
  obtain ⟨X1, X2, _, _, _, _, r⟩ := run_ex (η := η) (p := p) (cs := cs) z h hd H ((JJoin_tot z h hd H g η).play (fun _ => k _) _)
  obtain ⟨w, q⟩ := Option.ne_none_iff_exists'.mp (g.2.2 _ (k (X1.length + X2.length + 6))).2.2.2.2.2.2.2
  obtain ⟨y, u, v⟩ := g.2.1 _ (k (X1.length + X2.length + 4))
  refine ⟨η, _, _, _, _, _, _, w, e, r, q, ?_⟩
  rw [view_run e r]; simp only [u, q, Option.bind_some, if_pos v]; split_ifs <;> simp [*]
end Mk
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
variable (c : Coin Cell) (dK un : Msg → ℕ → Q) (enc : List Q → Msg) (f : Fmt) (P : SlotProgramsModel.Prog) (TB : TowerProofs.T2 Q) (D : Pads) (q : Lv) (p : LvC) (p0 : ℕ)
/-- cells whose ground word is 0 and whose first word is not 0 or 1 -/
def Gz (y : Cell) : Prop := c.tw y = 0 ∧ c.wd (c.cw y) 0 ≠ 0 ∧ c.wd (c.cw y) 0 ≠ 1
/-- for every table of symbols in the relation of Mk.sound: honest; the joint run with VMX's own tree does not stop and ends in a true claim on D''; released iff the three rank tests pass -/
def Rls : Prop := let Z := mkV c f P TB D; let L0 := lvM c un f q p; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg)); let dX := fun x => (kl f).x (pubV f (words dK f x))
  let S := shS ((kl f).slot P); let JR := Ico (128 * (256 * (f.nU - 1) + 192)) (128 * (256 * (f.nU - 1) + 256))
  (∀ x (w : ℕ → Q), (∀ i, w i ^ 2 ^ 32 = w i) → N.Y.Rows N.nJ (N.bits w) 3 ∧ S.Rows (dX x) N.nJ (N.bits w) ∧ (∀ j < 2 ^ S.ln, (clms f TB).Holds S.n (S.val (S.env (dX x) N.nJ (N.bits w) j) 3)) → Z.g.Hon N dX Z.Rel (Z.Y N) x w) ∧
  ∀ x w t, Z.g.Hon N dX Z.Rel (Z.Y N) x w → (∀ η, Tot (Gz c) (fun o => ∃ A, Ext L0.nv o.2.2.1 A ∧ o.2.2.2.1 = TowerProofs.ip L0.nv A o.1) (join enc
      ((Z.JJoin N dX x enc p0 η w t).bind fun o => .send (m8 N η w t o.1 o.2.2.2.1) <| chal N.L0.fch fun y => .ret (D2 w t o.1.2.2 y))
      ((((Z.midX dK (c.src f.X) f.X IndexMaps.ns (plM f P) (slotM f P TB (words dK f x)) (w1s (f.nU - 1)) (D.gb + f.X + 64) L0.nv (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) tfQ).bind fun b => IP.check (b.2.length ≤ 3) (.ret b)).bind
        fun b => mfoldX dK f.X Z.sq L0 Z.cb2 Z.k4 ⟨N.L0.eta η, dK (enc (pinm N η (PR N η w t))), sh N.L0.np (dK (enc (pinm N η (PR N η w t))))⟩ b.1.1 b.1.2 fun i => (b.2.getD i (AV.c 0)).1).bind .ret))) ∧
    ∀ cs, (∀ n, Gz c (cs n)) → ∃ η X1 X2 o1 b1 o2 F u, N.L0.pin (cs 1) = some η ∧ Z.Run N dX x enc p0 η w t cs X1 X2 o1 b1 o2 F ∧ N.L0.qch (cs (X1.length + X2.length + 6)) = some u ∧
      (view (fx cs) (Z.prover N dX x enc (fix Q 32) (· < 1024) JR p0 w t) ≠ none ↔ TTests (fix Q 32) JR o2 ∧ T4' N (fix Q 32) (· < 1024) η u.1)
variable {c enc f P TB D q p p0} {u r v s}
theorem rd_gz {C : Type} (j) (π : _ → C) (y) (b : Gz c y) : c.rd j π y = some (π (c.wd (c.cw y))) := if_pos fun i _ => by rw [b.1]; exact BitVec.getLsbD_zero
theorem rd_ne {C : Type} (j) (π : _ → C) (y) (b : Gz c y) : c.rd j π y ≠ none := by rw [rd_gz j π y b]; exact Option.some_ne_none _
attribute [local irreducible] Coin.rd in
theorem gsM : (mkV c f P TB D).Gs (c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) (lvM c un f q p) ([] : List (LvX Q Cell Msg))) (Gz c) := by
  have d : ∀ j, Gc (Gz c) (c.rd j (· 0)) := fun j y b => ⟨_, rd_gz _ _ y b, b.2⟩
  refine ⟨fun _ => d _, d _, fun y b => ⟨fun _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> exact rd_ne _ _ y b
theorem live (h : GoodM f P TB D q u r p v s) (g : GoodX f P) (m : 4096 ≤ c.n) (hd : ∀ m, dK (enc m) = (m.getD · 0)) (k : mzOK f D p.k p0) (o : rpOK f D) (l : ∀ t ∈ D.rl, Leaf f P D (k2M f + t.2.1) (k2M f + t.2.2)) :
    Rls c dK un enc f P TB D q p p0 := by
  have z := mz dK un h m k; have a := mkV_ok dK h m (lvM c un f q p); have H := And.intro a (Mk.yok a (mrp h o l) hd)
  unfold Rls; intro Z L0 N dX S JR
  refine ⟨fun x => ?_, fun x w t W => ⟨fun η => ?_, fun cs => ?_⟩⟩
  · exact honM dK un h dX x
  · have := Tot.join (accM dK un h g m hd k o l x η w t W) (Mk.join_tot z H hd W (gsM dK un) η)
    exact this
  · exact Mk.release z H hd W (gsM dK un)
theorem gz_ex [Nonempty Cell] (m : 0 < c.n) : ∃ y, Gz c y := by_contra fun n => by
  have k : ∀ (X : Type) [Fintype X] [Nonempty X] (p : X → Prop), 1 ≤ pr p ↔ ∀ x, p x := fun X _ _ p => by
    rw [pr, one_le_div (Nat.cast_pos.mpr Fintype.card_pos), Nat.cast_le, ← card_univ]
    exact ⟨fun a x => (mem_filter.mp ((eq_of_subset_of_card_le (filter_subset _ _) a).symm ▸ mem_univ x)).2, fun a => by rw [filter_true_of_mem fun x _ => a x]⟩
  exact (k _ _).1 (((k _ _).2 fun y g => n ⟨y, g⟩).trans (c.unif fun w => ¬ (w.1 = 0 ∧ c.wd w.2 0 ≠ 0 ∧ c.wd w.2 0 ≠ 1))) ((0 : Q), fun _ => Q.of 2) ⟨rfl, by simp only [Coin.wd, dif_pos m]; decide⟩
#print axioms gz_ex
end ReferenceVerifier
namespace ByteImages.MergeTowerImage.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier ReferenceVerifier.WeightExact ReferenceVerifier.Fmt
open Rgs (dK0)
/-- The bundle -/
theorem hides2 {I : Im} {σ τ ρ : Type} {a : Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {pin ad} (o : I.ok a f aL pin = true) (z : I.hide a f ad = true) : hash I.m = pin ∧ ∃ t, I.Sound f t ∧ ∀ x, t.node x → let F := t.f x; let m := t.ms x
    t.pM x = mapRead cut38 (VMX (coin0 1024) dK0 (unK dK0) F (t.P x) (t.tb F) (t.pad x) (t.q x) (t.q1 x) (F.lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2) ∧
    ∃ adv s0, ∀ ky, Hides (coin0 1024) dK0 (unK dK0 ky) SlotProgramsModel.fl (fun y => pubV F (words dK0 F y)) F (t.P x) (t.tb F) (t.pad x) (t.q x) m.lm.1 adv s0 ∧
      Rls (coin0 1024) dK0 (unK dK0 ky) SlotProgramsModel.fl F (t.P x) (t.tb F) (t.pad x) (t.q x) m.lm.1 (IndexMaps.brev F.sp s0) := by
  obtain ⟨e, t, s, h⟩ := hide_all o z
  refine ⟨e, t, s, fun x n => ?_⟩
  obtain ⟨s0, z, ⟨c, d⟩, g, k, o, l, y, w⟩ := h x n
  have hd : ∀ m, dK0 (SlotProgramsModel.fl m) = (m.getD · 0) := fun m => by have := SlotProgramsModel.toQ_fl m []; rw [List.append_nil] at this; funext i; simp only [dK0, this]; simp [SlotProgramsModel.toQ]
  have m : 4096 ≤ (coin0 1024).n := by show 4096 ≤ 1 + 4 * 1024; omega
  have n' := n; simp only [TU.node, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at n'
  exact ⟨by simp only [TU.pM, TU.cut, n, c, if_true], _, s0, fun ky => ⟨ReferenceVerifier.hides _ _ _ (g _) m hd d k o l y w, ReferenceVerifier.live _ _ (g _) ((if_neg n'.2).mp ((s.ok.1.2.2.1 x n'.1).good 0)).2.1 m hd k.1 o l⟩⟩
#print axioms hides2
end ByteImages.MergeTowerImage.Im
end TowerProofs

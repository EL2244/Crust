import TowerZeroKnowledge.MaskedNodeCompleteness
import TowerProofs.MaskedVerifier
/-! Lockstep: between the pins and the second commitment the labelled verifier (VMX) and Mk.V are one tree up to labels, with related outputs; so VMX accepts what Mk.V accepts. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV
section
variable {Msg Cell α β γ δ C σ : Type}
inductive LS (R : α → β → Prop) : IP Msg Cell α → IP Msg Cell β → Prop
  | ret {a b} : R a b → LS R (.ret a) (.ret b)
  | rej : LS R .rej .rej
  | send {n n' k k'} : (∀ m, LS R (k m) (k' m)) → LS R (.send n k) (.send n' k')
  | coin {n n' k k'} : (∀ y, LS R (k y) (k' y)) → LS R (.coin n k) (.coin n' k')
variable {R : α → β → Prop}
theorem ls_ret {a b} (h : R a b) : LS (Msg := Msg) (Cell := Cell) R (ret a) (ret b) := .ret h
theorem ls_send {n n'} {k : Msg → IP Msg Cell α} {k'} (h : ∀ m, LS R (k m) (k' m)) : LS R (send n k) (send n' k') := .send h
theorem ls_chal {n} {π : Cell → Option C} {k : C → IP Msg Cell α} {k'} (h : ∀ c, LS R (k c) (k' c)) : LS R (chalL n π k) (chal π k') := .send fun _ => .coin fun y => by cases π y; exacts [.rej, h _]
theorem ls_check {p q : Prop} {_ : Decidable p} {_ : Decidable q} {k : IP Msg Cell α} {k'} (e : p ↔ q) (h : q → LS R k k') : LS R (check p k) (check q k') := by
  unfold check; by_cases c : q; exacts [by rw [if_pos c, if_pos (e.2 c)]; exact h c, by rw [if_neg c, if_neg (mt e.1 c)]; exact .rej]
theorem LS.bind {R' : γ → δ → Prop} {p : IP Msg Cell α} {q f g} (s : LS R p q) (h : ∀ a b, R a b → LS R' (f a) (g b)) : LS R' (p.bind f) (q.bind g) := by
  induction s with
  | ret x => exact h _ _ x
  | rej => exact .rej
  | send _ ih => exact .send ih
  | coin _ ih => exact .coin ih
theorem ls_rounds' {lab len len'} {π : Cell → Option C} {st : List C → σ → Msg → C → σ} : ∀ n rs s,
    LS (fun a b => a = b ∧ a.1.length = rs.length + n) (roundsL lab π len st n rs s) (rounds π len' st n rs s)
  | 0, _, _ => ls_ret ⟨rfl, rfl⟩
  | n + 1, rs, s => ls_send fun m => ls_chal fun r => by simpa [add_assoc, add_comm 1] using ls_rounds' n (rs ++ [r]) _
theorem ls_rounds {R' : γ → δ → Prop} {lab len len' n s f g} {π : Cell → Option C} {st : List C → σ → Msg → C → σ}
    (h : ∀ a, a.1.length = n → LS R' (f a) (g a)) : LS R' ((roundsL lab π len st n [] s).bind f) ((rounds π len' st n [] s).bind g) :=
  (ls_rounds' n [] s).bind fun a _ x => x.1 ▸ h a (by simpa using x.2)
theorem LS.fq {K A} {enc : List K → Msg} {g : A → K} {φ : γ → β → Prop} {p : PT A Cell γ} {V : IP Msg Cell β} (s : PT.Fq enc g φ p V) : ∀ {U}, LS R U V → PT.Fq enc g (fun c a => ∃ b, R a b ∧ φ c b) p U := by
  induction s with
  | ret x => intro U l; cases l; exact .ret ⟨_, ‹_›, x⟩
  | abort => exact fun _ => .abort
  | send _ ih => intro U l; cases l with | send l => exact .send (ih (l _))
  | coin _ ih => intro U l; cases l with | coin l => exact .coin fun y => ih y (l y)
end
variable {K Msg Cell S α β γ δ V σ : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {dK : Msg → ℕ → K} {s : Src K Cell} {X : ℕ} {n : ℕ} {sw : ℕ → ℕ} {sp : ℕ → ℕ → ℕ} [Fintype Cell] {R : α → β → Prop}
theorem ls_resid {r r' : V} {k : IP Msg Cell (α × List V)} {k'} (e : r = r') (h : LS (RR R) k k') : LS (RR R) (resid r k) (resid r' k') := h.bind fun _ _ y => ls_ret ⟨y.1, by rw [e, y.2]⟩
theorem LS.bindR {R' : γ → δ → Prop} {p : IP Msg Cell (α × List V)} {q f g} (t : LS (RR R) p q) (h : ∀ a b, R a b → LS (RR R') (f a) (g b)) : LS (RR R') (bindR p f) (bindR q g) :=
  t.bind fun _ _ x => (h _ _ x.1).bind fun _ _ y => ls_ret ⟨y.1, by rw [x.2, y.2]⟩
theorem ls_inv {lab a len} {π : Cell → Option K} {st st' : List K → σ → Msg → K → σ} (e : st = st') (I : σ → Prop) (h : ∀ rs s m r, I s → I (st rs s m r)) :
    ∀ n rs s, I s → LS (fun a b => a = b ∧ a.1.length = rs.length + n ∧ I a.2) (roundsL lab π len st n rs s) (rounds π a st' n rs s)
  | 0, _, _, i => ls_ret ⟨rfl, rfl, i⟩
  | n + 1, rs, s, i => ls_send fun m => ls_chal fun r => by subst e; simpa [add_assoc, add_comm 1] using ls_inv rfl I h n (rs ++ [r]) _ (h rs s m r i)
theorem mlayersX_ls {e : PlE K} {Y : Sys K} {ni fi nJ kl} (he : e.Exact Y ni fi nJ) (l) : ∀ x (v : AV K n),
    LS (RR fun a b => ∀ j, (a j).1.Rep nJ 0 (b j).1.U (b j).1.w 0 ∧ (a j).2 = (b j).2) (mlayersX dK s X sw sp ni Y.ns e kl l x v) (Y.mlayers dK s sw sp ni fi kl l x v) := by
  have f : ∀ k l x (v : AV K n), LS (RR fun a b => a.1.2.1.length = 13 ∧ a.1.1.length = ni ∧ b = (⟨0, a.1.1, Sys.tp (Y.w l) a.1.2.2 a.1.2.1,
      fun x => Sys.tp (Y.t l) a.1.2.2 a.1.2.1 x + a.1.2.2 ^ 3 * if Y.out x then eqT a.1.2.1 x else 0, 0⟩, a.2)) (mfrontX dK s X sw sp ni e k l x v) (Y.mfront dK s sw sp ni fi k l x v) := fun k l x v => by
    unfold mfrontX Sys.mfront
    exact ls_rounds fun a x => ls_send fun _ => ls_resid rfl (ls_chal fun _ => ls_ret ⟨⟨by simp [x], by simp [x], by simp only; rw [he.c _ _ _ _ (by simp [x]) (by simp [x])]⟩, rfl⟩)
  have g : ∀ k l a (v : AV K n) UW, a.2.1.length = 13 → a.1.length = ni → LS (RR fun a b => a.1.Rep nJ 0 b.1.U b.1.w 0 ∧ a.2 = b.2) (mslotX dK s X sw Y.ns e k l a v)
      (Y.mslot dK s sw ni fi k l ⟨0, a.1, Sys.tp (Y.w l) a.2.2 a.2.1, UW, 0⟩ v) := fun k l a v _ h h' => by
    unfold mslotX Sys.mslot mqX mq
    exact ls_rounds fun b hb => ls_ret ⟨⟨⟨rfl, fun r hr => by simp only; rw [he.U _ _ _ h _ (by simp [hb, hr]), mle, mle, folds_append], fun j => he.w _ _ _ j h' hb, fun r _ => by simp [mle_eq, ip]⟩, rfl⟩, rfl⟩
  induction l with
  | zero => intro x v; rw [mlayersX, Sys.mlayers]; refine (f _ 0 x v).bindR ?_; rintro a _ ⟨x, y, rfl⟩; exact (g _ _ _ _ _ x y).bindR fun _ _ z => ls_ret ⟨fun _ => z, rfl⟩
  | succ l ih =>
    intro x v; rw [mlayersX, Sys.mlayers]; refine (f _ _ x v).bindR ?_; rintro a _ ⟨x, y, rfl⟩
    unfold mqX mq
    exact ls_send fun m => ls_rounds fun q hq => ls_send fun b => ls_resid (by rw [he.W _ _ _ x _ hq]) ((g _ _ _ _ _ x y).bindR fun _ _ z => (ih _ _).bindR fun _ _ w => ls_ret ⟨fun j => by
      dsimp only; split_ifs; exacts [z, w j], rfl⟩)
theorem mbatchX_ls {sp : Split K} (hx : ∀ r, r.length = 11 → (sp.xg r).length = 6) {TF k n nJ nv} {CL : ℕ → AV K nv} {P : ℕ → ClX K} {P' : ℕ → Pair K}
    (h : ∀ k, (P k).Rep nJ 0 (P' k).U (P' k).w (P' k).pb ∧ (P' k).c = k) : LS (RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) (mbatchX dK s X sw sp.xg sp.xc TF k n CL P) (mbatch dK s sw sp TF k n CL P') := by
    unfold mbatchX mbatch mqX mq
    refine ls_chal fun mu => ls_rounds fun r hr => ls_send fun _ => ls_resid (by simp only [(h _).2, (h _).1.2.1 _ hr, (h _).1.2.2.2 _ hr])
      (ls_chal fun nu => ls_send fun _ => ls_resid rfl (ls_chal fun sg => ls_ret ⟨⟨fun p hp => ?_, rfl⟩, rfl⟩))
    rw [mle, folds_sum]; dsimp only
    refine sum_congr rfl fun j _ => congrArg _ ?_
    have l : (p.take 6).length = 6 := by simp; omega
    have := folds_flat (p.take 6) (p.drop 6) (fun g J => ((∑ k ∈ range n, nu ^ k * (P' k).w J) * eqT (sp.xg r.1) g) ^ 2 ^ (j : ℕ)) 0
    rw [List.take_append_drop, l] at this
    refine Eq.trans ?_ this.symm
    rw [eqP_ext _ (l.trans (hx _ hr).symm), mle_eq, l, sum_congr rfl fun k _ => by rw [(h k).1.2.2.1 j _ (by simp; omega), mle], ← folds_sum, mul_comm, ← mle, ← mle_cmul, mle]
    congr; funext J
    simp only [ip, sum_mul, mul_pow, fr_sum (range n)]
    exact sum_congr rfl fun _ _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem Mk.vx_ls {P : Slot K} {A : Clms K} {Z : Mk K Cell P A} {N : Core K Msg Cell S} {dX e w1 lb} {g : S → SlotE K} (ln : P.ln = 0) (he : e.Exact N.Y Z.ni Z.fi N.nJ)
    (hg : ∀ x, (g x).Exact P (dX x) N.nJ ∧ (g x).ExactA A P.n) (hw : ∀ r j, r.length = P.no → Ext N.nJ (w1 r j) fun J => Z.w1 r J ^ 2 ^ j) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6)
    {L0 : LvX K Cell S} (e0 : N.L0 = L0.toLv) (R8 : L0.R = 8 ∧ 7 + L0.nv = 6 + N.nJ) (x D) :
    LS (fun a b => a.1.length = 8 ∧ Ext L0.nv a.2.1 b.2.1 ∧ a.1 = b.1 ∧ a.2.2 = b.2.2)
      (((Z.midX N.dK N.s X N.Y.ns e (g x) w1 lb L0.nv N.sp.xg N.sp.xc N.TF).bind fun b => check (b.2.length ≤ 3) (.ret b)).bind fun b => mfoldX N.dK X Z.sq L0 Z.cb2 Z.k4 D b.1.1 b.1.2 fun i => (b.2.getD i (c 0)).1)
      (((Z.mid N dX x).bind fun b => check (b.2.length ≤ 3) (.ret b)).bind fun b => mfold N.dK N.L0 Z.cb2 Z.sq Z.k4 D b.1.1 b.1.2 3 fun i => (b.2.getD i (c 0)).1) := by
  obtain ⟨dK, s, _, sp, TF, _, Y, _, _, _, nJ, _, _⟩ := N
  subst e0
  refine LS.bind (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) (LS.bind (R := RR fun a b => Ext (6 + nJ) a.1 b.1 ∧ a.2 = b.2) ?_ fun a b y => ls_check (y.2 ▸ .rfl) fun _ => ls_ret y) fun a b y => ?_
  · unfold Mk.midX Mk.mid
    refine ls_chal fun t => (mlayersX_ls he 3 _ _).bind fun l l' y => LS.bind (R := RR fun a b => a.1.length = P.n ∧ a.1 = b.1 ∧ Ext P.n a.2.1 b.2.1 ∧ a.2.2 = b.2.2) ?_ fun a a' z => ls_send fun u => ?_
    · unfold Mk.preX Mk.pre mqX mq
      exact ls_chal fun _ => ls_send fun _ => ls_rounds fun a ha => ls_chal fun _ => ls_send fun _ => ls_chal fun _ => ls_ret ⟨⟨by simp, rfl, fun r h => by
        dsimp only; rw [mle, folds_sum]; exact sum_congr rfl fun m _ => by rw [(hg x).2.kt _ _ m (by simp) ha r h, mle], rfl⟩, rfl⟩
    simp only [← y.2, ← z.2, ← z.1.2.1, ← z.1.2.2.2, ← fun j => (y.1 j).2]
    refine ls_check .rfl fun _ => ls_chal fun b => LS.bindR (R := fun a b => a.1.1.Rep nJ 0 b.1.1.U b.1.1.w b.1.1.pb ∧ a.1.2.length = P.no ∧ a.1.2 = b.1.2 ∧ a.2 = b.2) ?_ fun t t' w => ?_
    · unfold mtailX Slot.mtail mqX mq
      exact ls_rounds fun r hr => ls_send fun _ => ls_resid (by rw [(hg x).1.om _ z.1.1 _ hr, mle.eq_1 r.1 fun p => _ + _, mle_add, ← mle, ← mle, ← z.1.2.2.1 _ hr, ← cfx _ _ hr])
        (ls_chal fun _ => ls_rounds fun _ hc => ls_ret ⟨⟨⟨rfl, (hg x).1.F _ _ _ (by simp) hr hc, fun j => (hg x).1.w _ _ j hc ln.symm, (hg x).1.pb _ _ hc ln.symm⟩, hc, rfl, rfl⟩, rfl⟩)
    · rw [← w.2.2.1, ← w.2.2.2]
      refine mbatchX_ls hx fun k => ?_
      split_ifs; exacts [⟨w.1, rfl⟩, ⟨⟨rfl, fun r _ => by simp [mle_eq, ip], fun j => hw _ j w.2.1, fun r _ => by simp [mle_eq, ip]⟩, rfl⟩, ⟨(y.1 _).1, rfl⟩]
  · unfold mfoldX mfold; rw [← y.2, ← y.1.2]
    refine (ls_inv (by congr!) (fun s => Aff L0.nv s.1) (fun _ _ _ r i => i.quad (Aff.pm _ _ _ _ _) (Aff.pm _ _ _ _ _) r) 7 [] _ (Aff.const _ _)).bind ?_
    rintro t _ ⟨rfl, l, i⟩
    refine ls_chal fun be => ls_send fun _ => ls_chal fun z => ls_ret ⟨by simp [l], fun r hr => ?_, rfl, rfl⟩
    have := cf_ext ((Aff.sum (range 3) fun j => (a.2.getD j (c 0)).2.cmul (be ^ (j + 1))).add i) r hr
    simp only [CharTwo.sub_eq_add, y.1.1 (t.1 ++ r) (by have := R8.2; simp [l, hr]; omega), mle, mle_add, folds_append]
    exact congrArg _ (((mle_cmul r z _).trans (congrArg _ ((mle_add _ _ _).trans (congrArg (· + _) this.symm)))).symm)
namespace ReferenceVerifier
open WeightExact Fmt IndexMaps
attribute [local irreducible] instFintypeQ
/-- at the built format; the left tree is the one inside VMX (Mk.VX) -/
theorem lsM {c : Coin Cell} (dK un : Msg → ℕ → Q) {f P TB D q u r p v s} (h : GoodM f P TB D q u r p v s) (g : GoodX f P) (x E) :
    let Z := mkV c f P TB D; let L0 := lvM c un f q p; let N := c.core f.X dK (shY ((kl f).sys P)) (f.LN + 10) L0 ([] : List (LvX Q Cell Msg))
    LS (fun a b => a.1.length = 8 ∧ Ext L0.nv a.2.1 b.2.1 ∧ a.1 = b.1 ∧ a.2.2 = b.2.2)
      (((Z.midX dK (c.src f.X) f.X IndexMaps.ns (plM f P) (slotM f P TB (words dK f x)) (w1s (f.nU - 1)) (D.gb + f.X + 64) L0.nv (pick 0 · [7, 6, 5, 2, 1, 0]) (pick 0 · [10, 9, 8, 4, 3]) tfQ).bind fun b => check (b.2.length ≤ 3) (.ret b)).bind
        fun b => mfoldX dK f.X Z.sq L0 Z.cb2 Z.k4 E b.1.1 b.1.2 fun i => (b.2.getD i (AV.c 0)).1)
      ((Z.V7 N (fun x => (kl f).x (pubV f (words dK f x))) x E).bind fun a => .send 0 fun m => IP.chal N.L0.fch fun z => .ret (a.1 ++ [z], fun i => a.2.1 i + z * (cf a.2.2.1 i - a.2.1 i), quad (a.2.2.1 0) (dK m 0) (dK m 1) z,
        fun p => a.2.2.2 p + (z - (E.eta p).getD 7 0) * dK m (2 + p))) := by
  intro Z L0 N
  have n := h.num; have l := h.lv; have z := g.fit.n; have nt := g.nt; have e' : 8 + 2 + (p.nv - 10) = p.nv := by omega
  dsimp only [kl] at z
  have sh : ∀ a al U, blk f.gg a al U + 2048 = blk f.gg a al (U + 4) := fun a al U => by rw [n.1]; unfold blk; omega
  have := Mk.vx_ls (X := f.X) (Z := Z) (N := N) (dX := fun x => (kl f).x (pubV f (words dK f x))) (e := plM f P)
    (w1 := w1s (f.nU - 1)) (lb := D.gb + f.X + 64) (g := fun x => slotM f P TB (words dK f x)) n.1
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ j a b => wPm_ext sh j a b ⟨h.ok.2.1.ne.1, nt, by omega, by rw [n.1]; exact n.2.2.2.2.2.1, by show _ ≤ f.LN + 10; omega⟩⟩
    (fun x => have k := slotE_exact (words dK f x) h.ok.2.1 ⟨z.1, by show 9 + f.gg ≤ f.LN + 10; omega, z.2.2.2.2⟩ g.up g.run fun q m => ⟨(g.fit.k.2.2.2 q m).1, (g.fit.k.2.2.2 q m).2.1⟩
      ⟨⟨k.1.om, k.1.F, fun _ _ j a b => wKm_ext sh j a b (by show _ ≤ f.LN + 10; omega), k.1.pb⟩, k.2.Tb, k.2.kt⟩)
    (fun r j (a : r.length = 10 + lg f.nu) => w1_ext j (by omega) (by show _ ≤ f.LN + 10; omega)) (fun _ _ => rfl) (L0 := L0) rfl ⟨rfl, by show 7 + (8 + 2 + (p.nv - 10)) = 6 + (f.LN + 10); omega⟩ x E
  rw [Mk.V7_eq] at this; exact this
#print axioms lsM
end ReferenceVerifier
end TowerProofs

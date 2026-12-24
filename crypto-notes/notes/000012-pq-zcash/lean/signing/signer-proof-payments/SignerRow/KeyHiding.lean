import SignerRow.CipherInterface
/-! The key stays hidden from an attacker that reads all chaining values of a (counter, block): masks by k_2, both blocks of a shut column by two free symbols. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding TowerField
attribute [local irreducible] fK fD instFintypeQ
abbrev Ov := Leaf.Dg → Out
def cur : ro.Ω ≃ (K × Out → Ov) := ⟨fun f x v => f (x.1, v, x.2), fun f z => f (z.1, z.2.2) z.2.1, fun _ => rfl, fun _ => rfl⟩
theorem av_ev {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] (v) (H : (I → Out) → (J → Ov) → ℝ) : (av fun g : I ⊕ J → Ov => H (fun i => g (.inl i) v) (g ∘ .inr)) = av fun h => av fun g => H g h := by
  refine (((av_equiv (Equiv.sumArrowEquivProdArrow _ _ _) fun p : (I → Ov) × _ => H (p.1 · v) p.2).trans (av_prod _)).trans (av_comm _)).trans (congrArg av (funext fun h => ?_))
  let e : (I → Ov) × (I → Out) ≃ (I → Ov) × (I → Out) := Involutive.toPerm (fun p => (fun i => update (p.1 i) v (p.2 i), (p.1 · v))) fun p => by simp
  exact ((av_prod fun p => H (e p).2 h).trans (congrArg av (funext fun g => av_const (H (g · v) h)))).symm.trans ((av_equiv e fun p => H p.2 h).trans ((av_prod _).trans (av_const (av (H · h)))))
variable {Key Tk Rq Rl : Type} {IM J : Rq → Type} [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype Rq]
namespace Sgn
variable (S : Sgn Key Rq Rl IM J (Leaf.Dg × Leaf.Dg)) (N : List K) (nu : Rq → Leaf.Dg)
/-- masks: chaining value k_1, block (k_2, nu); N holds the counters of masks and columns, and no other kind -/
structure Ctr : Prop where
  mp : ∀ r s i, S.mp r s i = ((S.mp r default i).1, s.1, s.2, nu r)
  m : ∀ r s i, (S.mp r s i).1 ∈ N
  c : ∀ r c u j, (S.cq r c u j).1 ∈ N
  k : ∀ z : In, z.1 ∈ N → kind z = 2 ∨ kind z = 5
variable (nm : ∀ r, In → IM r ⊕ J r ⊕ J r) (opn : ∀ r, Rl → J r → Prop) (pt : ∀ r, Rl → J r → Out × Out) (f0 : ro.Ω) (κ : Rq → Leaf.Dg)
def nk (r : Rq) (x : K × Out) : IM r ⊕ J r ⊕ J r := nm r (x.1, S.lab r, default, nu r)
def cp (r : Rq) (c : J r → Out × Out) (j : J r ⊕ J r) : K × Out := let z := S.cq r c default j; (z.1, z.2.2)
noncomputable def vc (r : Key × Rq) (g : IM r.2 → Out) (h : J r.2 ⊕ J r.2 → Ov) := S.vw f0 r.1 r.2 g fun j => h (.inr j) (h (.inl j) (S.lab r.2)).1
noncomputable def sc0 (r : Key × Rq) {Θ : Type} (m : Unit → Θ → (Rl × Finset Ent) × (K × Out → Option Ov)) : Sch (K × Out) Ov Unit (Rl × Finset Ent) (IM r.2 ⊕ J r.2 ⊕ J r.2) Leaf.Dg Θ := let q := fun s i => ((S.mp r.2 default i).1, s, nu r.2)
  { nm := S.nk nu nm r.2, P _ s g := Sum.elim (q s) (S.cp r.2 (S.cb r.1 r.2 fun i => g (.inl i) (κ r.2))), a _ s f i := f (i.elim (q s) (S.cp r.2 (S.cb r.1 r.2 fun i => f (q s i) (κ r.2))))
    rel _ g := S.vc f0 r (fun i => g (.inl i) (κ r.2)) (g ∘ .inr), op _ g i := ∃ j, i = .inr j ∧ opn r.2 (S.vc f0 r (fun i => g (.inl i) (κ r.2)) (g ∘ .inr)).1 (j.elim id id), sim := m }
noncomputable def sc (r : Key × Rq) := S.sc0 nu nm opn f0 κ r fun _ (θ : Leaf.Dg × (IM r.2 ⊕ J r.2 ⊕ J r.2 → Ov)) => (S.sc0 nu nm opn f0 κ r fun _ => Empty.elim).out () θ.1 θ.2
noncomputable def tc (r : Rq) (h : J r ⊕ J r → Ov) (l : Rl) (x : K × Out) : Option Ov := (S.nk nu nm r x).elim (fun _ => none) fun j => if S.cp r (pt r l) j = x ∧ opn r l (j.elim id id) then some (h j) else none
/-- a repeated request is answered from M -/
noncomputable def hc (gs : Finset Ent × Finset Ent → List Key) (a b : Key) : GmC Rq Rl (Finset Ent) → (Rq → Option Rl) → Finset Ent → Adv (K × Out) Ov (Key × Rq) (Rl × Finset Ent)
  | .ret x, _, D => .ret (b ∈ gs (x, D))
  | .ask z k, M, D => .ask (z.1, z.2.2) fun y => let e := ro.ans (mixC N f0 (y ·.2.1)) z; hc gs a b (k e) M (insert e D)
  | .peek t w k, M, D => .ask (t, w) fun y => hc gs a b (k fun v => mixC N f0 (y ·.2.1) (t, v, w)) M D
  | .sign r k, M, D => (M r).elim (.prove (a, r) fun v => hc gs a b (k v.1) (update M r v.1) (D ∪ v.2)) fun l => hc gs a b (k l) M D
variable {S N nu nm opn pt f0 κ} {gs : Finset Ent × Finset Ent → List Key} {F : Key → Tk} {l : ℕ}
theorem hc_bd {a b A q n} (h : GmC.Bd A q n) : ∀ m ≥ n, ∀ M D, Bd (hc (Rl := Rl) (Rq := Rq) N f0 gs a b A M D) q m := by
  induction h with
  | ret => exact fun _ _ _ _ => .ret
  | ask _ ih | peek _ ih => exact fun m l _ _ => .ask fun _ => ih _ m l ..
  | @sign r _ _ _ _ ih => rintro (_ | m) l M D; omega; rw [hc]; cases M r; exacts [.prove fun _ => ih _ m (by omega) .., ih _ _ (by omega) ..]
theorem hc_sum {G : ℕ} (g : ∀ y, (gs y).length ≤ G) (a) (A : GmC Rq Rl _) : ∀ M D f, ∑ b, ShapeFamily.VS (S.sc nu nm opn f0 κ) (hc N f0 gs a b A M D) f ≤ G := by
  induction A with
  | ret x => intro R D _; simpa [hc, ShapeFamily.VS] using (card_le_card (t := (gs (x, D)).toFinset) fun _ => by simp).trans ((List.toFinset_card_le _).trans (g _))
  | ask _ _ ih | peek _ _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | sign r _ ih =>
    intro M D f; simp only [hc]; cases M r; swap; exact ih ..
    simp only [Option.elim, ShapeFamily.VS, ← av_sum]; exact (av_le fun θ => ih _ _ _ _).trans (av_const _).le
variable (o : S.OK F nm opn pt (1 / 2 ^ 512) l) (t : S.Ctr N nu)
include o
theorem out_c (r : Key × Rq) (s) (g : IM r.2 ⊕ J r.2 ⊕ J r.2 → Ov) : let v := S.vc f0 r (fun i => g (.inl i) (κ r.2)) (g ∘ .inr); (S.sc nu nm opn f0 κ r).out () s g = (v, S.tc nu nm opn pt r.2 (g ∘ .inr) v.1) := by
  refine Prod.ext rfl (funext fun x => ?_)
  simp only [Sch.out, tb, tc, sc, sc0]
  cases S.nk nu nm r.2 x with
  | inl => simp
  | inr j => by_cases c : opn r.2 (S.vc f0 r (fun i => g (.inl i) (κ r.2)) (g ∘ .inr)).1 (j.elim id id) <;> simp [c]; rw [cp, cp, cq_eq (o.pt _ _ _ _ _ _ c) rfl]; rfl
theorem hc_wi {a a' b} (e : F a = F a') (A : GmC Rq Rl _) : ∀ M D f, ShapeFamily.VS (S.sc nu nm opn f0 κ) (hc N f0 gs a b A M D) f = ShapeFamily.VS (S.sc nu nm opn f0 κ) (hc N f0 gs a' b A M D) f := by
  induction A with
  | ret => exact fun _ _ _ => rfl
  | ask _ _ ih | peek _ _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | sign r k ih =>
    intro M D f; rw [hc, hc]; cases M r; swap; exact ih ..
    have : ∀ a (c : _ → Adv _ _ _ _), ShapeFamily.VS (S.sc nu nm opn f0 κ) (.prove (a, r) c) f = av fun h => av fun g => let v := S.vc f0 (a, r) g h; ShapeFamily.VS (S.sc nu nm opn f0 κ) (c v) (ov f (S.tc nu nm opn pt r h v.1)) := fun a c => by
      rw [← av_ev (κ r)]; refine (av_prod _).trans ((av_const (X := Leaf.Dg) _).symm.trans (congrArg av (funext fun s => congrArg av (funext fun g => ?_)))).symm
      rw [show (S.sc nu nm opn f0 κ (a, r)).sim () (s, g) = _ from out_c o (a, r) s g]
    simp only [Option.elim, this, ih]
    exact congrArg av (funext fun h => o.wi _ _ _ _ _ e fun v => ShapeFamily.VS (S.sc nu nm opn f0 κ) (hc N f0 gs a' b (k v.1) (update M r v.1) (D ∪ v.2)) (ov f (S.tc nu nm opn pt r h v.1)))
include t
theorem sc_ok (r) : (S.sc nu nm opn f0 κ r).OK (1 / 2 ^ 256) := by
  have q1 : (1 : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 256 := by gcongr <;> norm_num
  have q2 : (2 : ℝ) ^ 256 * (1 / 2 ^ 512) = 1 / 2 ^ 256 := by rw [show 512 = 256 + 256 from rfl, pow_add]; generalize 256 = b; field_simp
  have ms : ∀ i (z : K × Out), pr (fun s : Leaf.Dg => ((S.mp r.2 default i).1, s, nu r.2) = z) ≤ 1 / 2 ^ 256 := fun i z => (pr_mono fun s e => e ▸ rfl).trans (one z.2.1 cD.ge)
  refine ⟨fun _ _ _ i => ?_, fun _ s f g => ⟨by rintro rfl (_ | _) <;> rfl, fun h => ?_⟩, fun _ z => ?_, fun () z G g0 => ?_, fun _ G => (av_prod fun θ => G ((S.sc nu nm opn f0 κ r).sim () θ)).symm⟩
  · obtain i | j := i; exact (congrArg _ (t.mp _ (_, _) i).symm).trans (o.km ..).2
    refine .trans (congrArg (nm r.2) ?_) (o.kc _ (fun _ => ((default, nu r.2), default, nu r.2)) (fun _ => (S.lab r.2, default)) j); cases j <;> rfl
  · exact funext fun | .inl i => h (.inl i) | .inr j => (congrArg (fun u => f (S.cp r.2 (S.cb r.1 r.2 u) j)) (funext fun i => congrFun (h (.inl i)) _)).trans (h (.inr j))
  · generalize (S.sc nu nm opn f0 κ r).nm z = i; obtain i | j := i
    · exact (av_comm _).le.trans ((av_le fun _ => (pr_eq _).ge.trans (ms i _)).trans (av_const _).le)
    refine (av_le fun s => (av_ev _ fun g _ => if S.cp r.2 (S.cb r.1 r.2 g) j = z then 1 else 0).le.trans ((av_const _).le.trans ((pr_eq _).ge.trans ((pr_mono fun g => congrArg (·.2)).trans ?_)))).trans (av_const _).le
    cases j; exacts [(o.new ..).1.trans q1, (o.new ..).2.trans_eq q2]
  simp only [out_c o, av_const]
  generalize (S.sc nu nm opn f0 κ r).nm z = i; obtain i | j := i
  · refine (av_comm _).le.trans ((av_le fun g => ?_).trans (av_mul ..).le)
    refine (av_le fun s => ?_).trans ((av_mul ..).le.trans ((mul_le_mul_of_nonneg_left ((pr_eq _).ge.trans (ms i z)) (g0 _)).trans_eq (mul_comm ..)))
    split
    · next x => rw [if_pos (show (_, s, _) = _ from x.1), mul_one]
    · exact mul_nonneg (g0 _) (by split <;> norm_num)
  rw [av_ev _ fun g h => G (S.vc f0 r g h, S.tc nu nm opn pt r.2 h (S.vc f0 r g h).1), ← av_mul]
  refine (av_le fun s => (av_le fun g => ?_).trans ((av_ev (κ r.2) fun g h => if S.cp r.2 (S.cb r.1 r.2 g) j = z ∧ ¬ opn r.2 (S.vc f0 r g h).1 (j.elim id id) then G (S.vc f0 r g h, S.tc nu nm opn pt r.2 h (S.vc f0 r g h).1) else 0).le.trans
    (av_le fun h => av_fib (p := 1 / 2 ^ 256) (G := fun v => G (v, S.tc nu nm opn pt r.2 h v.1)) (fun u => ?_) fun _ => g0 _))).trans (av_const _).le
  · split
    · next x => rw [if_pos ⟨x.1, fun c => x.2 ⟨j, rfl, c⟩⟩]
    · split; exacts [g0 _, le_rfl]
  by_cases c : opn r.2 u.1 (j.elim id id)
  · refine (pr_false ?_).trans_le (mul_nonneg (by positivity) (pr_nonneg _)); exact fun g x => x.2.2 (x.1 ▸ c)
  refine (pr_mono fun g x => And.intro x.1 (congrArg (·.2) x.2.1)).trans ?_
  cases j; exacts [(o.hid _ _ _ _ _ _ _ c).1.trans (mul_le_mul_of_nonneg_right q1 (pr_nonneg _)), q2 ▸ (o.hid _ _ _ _ _ _ _ c).2]
theorem hc_real {a f} (A : GmC Rq Rl _) : let ω := mixC N f0 f; ∀ (C : Rq → Option Leaf.Dg) D, (∀ r, ∀ s ∈ C r, (S.vr ω a r (κ r, s)).2 ⊆ D) →
    pr (fun x => a ∈ gs (S.resC ω (a, fun r => (κ r, ov x C r)) A D)) = ShapeFamily.VR (S.sc nu nm opn f0 κ) (cur f) (hc N f0 gs a a A (fun r => (C r).map fun s => (S.vr ω a r (κ r, s)).1) D) := by
  have m : ∀ f, mix f0 (mixC N f0 f) = mixC N f0 f := fun f => funext fun z => ite_eq_left_iff.2 fun x => (if_neg (mt (t.k z) x)).symm
  intro ω; induction A with
  | ret => intros; simp [resC, hc, ShapeFamily.VR, pr_eq, av_const]
  | ask z _ ih => intro C D c; rw [hc, ShapeFamily.VR, ← m, ← show ro.ans ω z = _ from ans_mix (g := mixC N f0 (cur f (z.1, z.2.2) ·.2.1)) (congrFun (m _) z).symm fun z x => if_neg (mt (t.k z) x)]; exact ih _ C _ fun r s u => (c r s u).trans (subset_insert ..)
  | peek _ _ _ ih => exact ih _
  | sign r k ih =>
    intro C D c; rw [hc]
    cases e : C r with
    | some s => simp only [resC, ov, e, Option.getD_some, union_eq_left.2 (c r s e)]; exact ih _ C D c
    | none =>
      rw [pr_eq, av_upd r, av_comm]
      refine congrArg av (funext fun s => ?_)
      have u : ∀ x, ov (update x r s) C = ov x (update C r s) := fun x => funext fun y => by by_cases v : y = r <;> simp [ov, v, e]
      have v : ∀ x, ov x (update C r s) r = s := fun x => by simp [ov]
      have w : (S.sc nu nm opn f0 κ (a, r)).rel () ((S.sc nu nm opn f0 κ (a, r)).a () s (cur f)) = S.vr ω a r (κ r, s) := by
        have y : ∀ c u j, ω (S.cq r c u j) = f (S.cq r c u j) := fun c u j => if_pos (t.c ..)
        rw [vr, show (fun i => ω (S.mp r (κ r, s) i)) = _ from funext fun i => (if_pos (t.m ..)).trans (congrArg f (t.mp ..)), show S.ca ω r = S.ca f r from funext₂ fun _ j => by simp only [ca, y], vw, ← show _ = ω from m f, (o.pub ..).mix.1, (o.pub ..).mix.2]; rfl
      simp only [u, resC, v, w]
      refine .trans (by convert (pr_eq _).symm) ((ih _ (update C r s) (D ∪ (S.vr ω a r (κ r, s)).2) fun y t w => by by_cases z : y = r; (subst z; simp at w; exact w ▸ subset_union_right); exact (c y t (by simpa [z] using w)).trans subset_union_left).trans ?_)
      congr! with y; by_cases z : y = r <;> simp [z]
theorem hid : S.Hid F N (1 / 2 ^ 256) l := fun gs G A q n f0 g h => by
  rw [pr3 fun a x f => a ∈ gs (S.resC (mixC N f0 f) (a, x) (A (F a)) ∅)]
  refine le_of_eq_of_le (b := av fun κ => av fun a => av fun f => ShapeFamily.VR (S.sc nu nm opn f0 κ) f (hc N f0 gs a a (A (F a)) (fun _ => none) ∅)) (.trans (congrArg av (funext fun a => ?_)) (av_comm _)) ((av_le fun κ => ?_).trans (av_const _).le)
  · rw [av_comm, ← av_equiv cur]; refine congrArg av (funext fun f => ?_)
    rw [← pr_equiv (Equiv.arrowProdEquivProdArrow ..).symm, pr_avg]; exact congrArg av (funext fun κ => hc_real o t _ (fun _ => none) ∅ nofun)
  let W := fun e b => av (ShapeFamily.VS (S.sc nu nm opn f0 κ) (hc N f0 gs (invFun F e) b (A e) (fun _ => none) ∅))
  refine (av_le (g := fun a => _ + W (F a) a) fun a => ?_).trans ((av_add ..).le.trans (add_le_add (av_const _).le (div_le_div_of_nonneg_right ?_ (by positivity))))
  · have := (abs_le.1 (ShapeFamily.zk (sc_ok (f0 := f0) (κ := κ) o t) (fun r => (Fintype.card_sum.trans (congrArg _ Fintype.card_sum)).trans_le (o.len r.2)) (by positivity) (hc_bd (N := N) (f0 := f0) (gs := gs) (a := a) (b := a) (h (F a)) n le_rfl (fun _ => none) ∅))).2
    rw [funext (hc_wi o (invFun_eq ⟨a, rfl⟩).symm _ _ _)] at this; exact sub_le_iff_le_add.1 this
  · have w0 : ∀ e b, 0 ≤ W e b := fun _ _ => av_nn fun _ => (ShapeFamily.VS01 ..).1
    refine (sum_le_sum fun a _ => single_le_sum (f := (W · a)) (fun e _ => w0 e a) (mem_univ (F a))).trans (sum_comm.le.trans ((sum_le_card_nsmul _ _ (G : ℝ) fun e _ => ?_).trans (by simp)))
    simp only [W, av, ← sum_div]; rw [sum_comm]
    exact (av_le fun _ => hc_sum g ..).trans (av_const _).le
end Sgn
open PT SlotPrograms CompiledCircuits.BlakeRowVerifier
attribute [local irreducible] Fr.gp Fr.colH blk Fr.hon Fr.mask Fr.sim cmb play stg pr in
/-- five rows: four free symbols in the first block, two in the second -/
theorem Dev.ok5 {c M} {d : Dev c Key Tk Rq M} (k : d.OK) (w : c.s.w = 5) : d.sgn.OK d.F (fun _ => nm c M) (fun _ => opn) (fun _ => shown) (1 / 2 ^ 512) (M + 1 + 2 * (c.s.t * 2 ^ c.s.d)) := by
  let f1 : Fin 4 → Fin (c.s.w + 1) := Fin.castLE (by omega); let f2 : Fin 2 → Fin (c.s.w + 1) := fun i => ⟨4 + i, by omega⟩
  have s1 : ∀ {a r g j u}, (d.sgn.cb a r g j).1 = u → d.us a r (d.dec g) j ∘ f1 = fun i => eQ.dK (ol u) i.1 := by
    rintro a r g j _ rfl; funext i; exact ((dK_blk _ 0 i (by omega)).trans ((congrArg _ (zero_add _)).trans (colH_at _ (CC c _) _ _ (show i.1 < c.s.w + 2 by omega)))).symm
  have s2 : ∀ {a r g j u}, (d.sgn.cb a r g j).2 = u → d.us a r (d.dec g) j ∘ f2 = fun i => eQ.dK (ol u) i.1 := by
    rintro a r g j _ rfl; funext i; exact ((dK_blk _ 4 i (by omega)).trans (colH_at _ (CC c _) _ _ (show 4 + i.1 < c.s.w + 2 by omega))).symm
  have b1 := some_of f1 (Fin.castLE_injective _); have b2 := fun y => (some_of f2 (fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))) y).trans_eq (show _ = 2 ^ 256 * (1 / 2 ^ 512 : ℝ) by rw [show 512 = 256 + 128 * 2 from rfl, pow_add]; generalize 256 = b; field_simp)
  have u : ∀ a r j (Z : _ → Prop), pr (fun g => Z (d.us a r (d.dec g) j)) = pr Z := fun a r j Z => (k.dec.pr fun ω => Z (d.us a r ω j)).trans ((pr_inst ..).trans (((Fr.col_unif (W := sym (d.y a r)) (ho k.num.1 k.num.2.1 (d.x (d.F a) r)) _).pr Z).trans (pr_inst ..)))
  have o := sgn_ok k
  refine ⟨o.len, o.km, o.kc, o.pub, fun r i u => (pr_mono fun x e => e ▸ rfl).trans (one (u.2.1, u.2.2.1) (by rw [Fintype.card_prod, cD, ← pow_add])),
    fun a r j y => ⟨(pr_mono fun g => s1).trans ((u a r j (· ∘ f1 = _)).trans_le (b1 _)), (pr_mono fun g => s2).trans ((u a r j (· ∘ f2 = _)).trans_le (b2 _))⟩, o.pt, fun f a r h ⟨⟨v, h'⟩, L⟩ j u n => ?_, o.wi⟩
  simp only [vw_eq k, Prod.mk.injEq, and_assoc]; generalize (fun j => (h j).1) = h
  by_cases y : h = h' ∧ {e ∈ ro.log f (d.co (d.x (d.F a) r) h [] default) ∅ | kind e.1 = 3} = L; swap
  · simp [← and_assoc (a := h = h'), eq_false y, pr_false]
  have g := fun Z => (beside k f a r h v j n Z).trans (mul_comm ..); have t := g fun _ => True
  rw [show pr (fun _ : Fin (c.s.w + 1) → Q => True) = 1 by rw [pr_eq]; simp [av_const], one_mul] at t; rw [← t] at g; rw [eq_true y]
  exact ⟨(pr_mono fun g x => And.intro x.1 (s1 x.2.2.2)).trans ((g (· ∘ f1 = _)).trans_le (mul_le_mul_of_nonneg_right (b1 _) (pr_nonneg _))), (pr_mono fun g x => And.intro x.1 (s2 x.2.2.2)).trans ((g (· ∘ f2 = _)).trans_le (mul_le_mul_of_nonneg_right (b2 _) (pr_nonneg _)))⟩
/-- the counters of M masks and of both blocks of C columns -/
def ctrs (M C : ℕ) : List K := (List.range M).map (fun i => (pnt 5 0 i default default).1) ++ ((List.range C).map (fun i => (colP 0 i default default).1) ++ (List.range C).map fun i => (colP 1 i default default).1)
theorem ctrs_len (M C) : (ctrs M C).length = M + 2 * C := by simp [ctrs, two_mul]
theorem ctrs_kind {M C} (z : In) (h : z.1 ∈ ctrs M C) : kind z = 2 ∨ kind z = 5 := by
  simp only [ctrs, List.mem_append, List.mem_map] at h; unfold kind
  obtain ⟨i, -, e⟩ | ⟨i, -, e⟩ | ⟨i, -, e⟩ := h <;> rw [← e]; exacts [.inr (pnt_tag (by omega) ..).2, .inl (colP_is two_pos ..).1, .inl (colP_is one_lt_two ..).1]
attribute [-instance] Sigma.instDecidableEqSigma in
attribute [local irreducible] okD Sgn.Hid fR nM in
/-- HIDING IN THE CIPHER WORLD, one ask under the formats κ (five rows each) -/
theorem hidC {B : Type} [Fintype B] {net chid l M C} {κ : B → CompiledCircuits.BlakeRowVerifier.Par × ℕ} (k : ∀ b, let c := (κ b).1; okD c net chid (κ b).2 = true ∧ priv c ≤ l ∧ c.s.w = 5 ∧ nM c < M ∧ c.s.t * 2 ^ c.s.d ≤ C) :
    (Sgn.sum fun b => (signerB (κ b).1 net chid (κ b).2).sgn).Hid (tkB net chid) (ctrs M C) (1 / 2 ^ 256) l :=
  have ⟨_, _, _, o⟩ := Sgn.sum_ok (F := tkB net chid) (l := l) _ (by positivity) fun b => ⟨_, _, _, (Dev.ok5 (signerB_ok (k b).1) (k b).2.2.1).le (k b).2.1⟩
  Sgn.hid o (nu := (·.2.nu)) ⟨fun _ _ _ => rfl, fun r _ i => List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 (i.2.trans_le (k _).2.2.2.1), rfl⟩),
    fun r _ _ j => List.mem_append_right _ (List.mem_append.2 (by obtain j | j := j <;> [left; right] <;> exact List.mem_map.2 ⟨j, List.mem_range.2 (j.2.trans_le (k _).2.2.2.2), rfl⟩)), ctrs_kind⟩
#print axioms hidC
end TowerProofs.SqueezeOracle

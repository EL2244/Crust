import RowVerifier.SliceRandomFunction
import SignerRow.SchemeFamily
import TowerProofs.UniformCellCoins
/-! On the BLAKE3 slice: masks, first blocks, second blocks. No function of the attacker's output, its calls and the signer's node calls finds the key. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
set_option linter.unusedSectionVars false
namespace TowerProofs.Ideal
variable {Qy Ent α β : Type} (I : Ideal Qy Ent) (ω : I.Ω)
theorem log_bnd (p : OP Qy Ent α) (f : α → OP Qy Ent β) : ∀ D, I.log ω (p.bind f) D = I.log ω (f (p.run (I.ans ω))) (I.log ω p D) := by
  induction p with
  | ret => exact fun _ => rfl
  | ask q k ih => exact fun _ => ih _ _
theorem log_cup (p : OP Qy Ent α) : ∀ D, I.log ω p D = D ∪ I.log ω p ∅ := by
  induction p with
  | ret => simp [log]
  | ask q k ih => intro D; rw [log, log, ih, ih _ (insert _ _)]; simp
end TowerProofs.Ideal
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf
attribute [local irreducible] fK fD
abbrev Ent := In × Cell
@[reducible] noncomputable def ro := SQ.ideal
def kind (z : In) : ℕ := kd z.1.toNat
/-- the attacker: calls and signing requests -/
inductive Gm (Rq Rl α : Type) : Type
  | ret (a : α)
  | ask (z : In) (k : Ent → Gm Rq Rl α)
  | sign (r : Rq) (k : Rl → Gm Rq Rl α)
variable {Key Tk Rq Rl Sd α β ι : Type} {IM J : Rq → Type}
/-- at most q calls and n requests on every branch -/
inductive Gm.Bd : Gm Rq Rl α → ℕ → ℕ → Prop
  | ret {a q n} : Bd (.ret a) q n
  | ask {z k q n} : (∀ e, Bd (k e) q n) → Bd (.ask z k) (q + 1) n
  | sign {r k q n} : (∀ l, Bd (k l) q n) → Bd (.sign r k) q (n + 1)
/-- a program that asks no column (kind 2) and no mask (kind 5) -/
inductive Pub : OP In Ent α → Prop
  | ret {a} : Pub (.ret a)
  | ask {z k} : ¬ (kind z = 2 ∨ kind z = 5) → (∀ e, Pub (k e)) → Pub (.ask z k)
noncomputable def askL (p : ι → In) : List ι → OP In Ent (ι → Out)
  | [] => .ret default
  | i :: l => .ask (p i) fun e => (askL p l).bind fun g => .ret (update g i e.2.1)
/-- block b of column i -/
def colP (b i : ℕ) (v : Leaf.Dg) (w : Out) : In := (.ofNat 64 (tg 2 b (i % 2 ^ 32)), v, w)
theorem colP_is {b} (l : b < 2) (i v w) : kind (colP b i v w) = 2 ∧ Is (colP b i v w) (tg 2 b (i % 2 ^ 32)) := by
  have : (colP b i v w).1.toNat = tg 2 b (i % 2 ^ 32) := by simp only [colP, tg, BitVec.toNat_ofNat]; omega
  have k : kd (tg 2 b (i % 2 ^ 32)) = 2 := by simp only [kd, tg]; omega
  simp only [kind, Is, cl, this, k]; simp
/-- mask points from a fresh secret; the two blocks of column ix j from key and masks, the first under the label; then the public part, on the answers of the second blocks -/
structure Sgn (Key Rq Rl : Type) (IM J : Rq → Type) (Sd : Type) where
  lab : Rq → Leaf.Dg
  ix : ∀ r, J r → ℕ
  mp : ∀ r, Sd → IM r → In
  cb : Key → ∀ r, (IM r → Out) → J r → Out × Out
  pub : Key → ∀ r, (IM r → Out) → (J r → Out) → OP In Ent Rl
theorem run_bnd {A B : Type} (h : A → B) (p : OP A B α) (f : α → OP A B β) : (p.bind f).run h = (f (p.run h)).run h := by induction p <;> simp only [OP.bind, OP.run, *]
theorem askL_ok (ω) (p : ι → In) : ∀ l, (∀ i ∈ l, (askL p l).run (ro.ans ω) i = ω (p i)) ∧ ∀ D e, e ∈ ro.log ω (askL p l) D ↔ e ∈ D ∨ ∃ i ∈ l, e = ro.ans ω (p i)
  | [] => ⟨nofun, fun _ _ => by simp [askL, Ideal.log]⟩
  | i :: l => by
    refine ⟨fun j m => ?_, fun D e => ?_⟩
    · rw [askL, OP.run, run_bnd, OP.run, update_apply]; split
      · subst j; rfl
      · exact (askL_ok ω p l).1 j ((List.mem_cons.1 m).resolve_left ‹_›)
    · rw [askL, Ideal.log, Ideal.log_bnd, Ideal.log, (askL_ok ω p l).2, mem_insert, List.exists_mem_cons_iff, or_comm (b := e ∈ D), or_assoc]
/-- columns and masks from f, the rest from f0 -/
noncomputable def mix (f0 f : ro.Ω) (z : In) : Out := if kind z = 2 ∨ kind z = 5 then f z else f0 z
theorem ans_mix {f0 f g : ro.Ω} {z} (h : f z = mix f0 g z) (k : ∀ x, ¬ (kind x = 2 ∨ kind x = 5) → f x = f0 x) : ro.ans f z = ro.ans (mix f0 g) z := by
  have n : ∀ d, ∀ j < 3, f (SQ.sq z d j) = mix f0 g (SQ.sq z d j) := fun d j l => have : ¬ (kind (SQ.sq z d j) = 2 ∨ kind (SQ.sq z d j) = 5) := by rw [show kind _ = 4 from (SQ.is z d j l).1]; omega
    (k _ this).trans (if_neg this).symm
  exact Prod.ext rfl (show SQ.cell f z = SQ.cell _ z by simp only [Sq.cell, h, n _ 0 (by omega), n _ 1 (by omega), n _ 2 (by omega)])
theorem Pub.mix {f0 f} {p : OP In Ent α} (h : Pub p) : p.run (ro.ans (mix f0 f)) = p.run (ro.ans f0) ∧ ∀ D, ro.log (mix f0 f) p D = ro.log f0 p D := by
  induction h with
  | ret => exact ⟨rfl, fun _ => rfl⟩
  | @ask z k n _ ih =>
    have : ro.ans f0 z = ro.ans (SqueezeOracle.mix f0 f) z := ans_mix (if_neg n).symm fun _ _ => rfl
    exact ⟨by rw [OP.run, OP.run, ← this, (ih _).1], fun _ => by rw [Ideal.log, Ideal.log, ← this, (ih _).2]⟩
theorem Pub.bind {p : OP In Ent α} {f : α → OP In Ent β} (h : Pub p) (k : ∀ a, Pub (f a)) : Pub (p.bind f) := by
  induction h with
  | ret => exact k _
  | ask n _ ih => exact .ask n ih
theorem Pub.log {f} {p : OP In Ent α} (h : Pub p) : ∀ D, ∀ e ∈ ro.log f p D, e ∈ D ∨ kind e.1 ≠ 2 := by
  induction h with
  | ret => exact fun _ _ => .inl
  | ask n _ ih => exact fun D e m => (ih _ _ e m).elim (fun x => (mem_insert.1 x).symm.imp_right fun y : e = _ => y ▸ fun x => n (.inl x)) .inr
theorem av_mix (H : ro.Ω → ℝ) : av H = av fun f0 => av fun f => H (mix f0 f) := by
  let e : ro.Ω × ro.Ω ≃ ro.Ω × ro.Ω := Involutive.toPerm (fun p => (mix p.1 p.2, mix p.2 p.1)) fun p => Prod.ext (funext fun x => by simp only [mix]; split <;> rfl) (funext fun x => by simp only [mix]; split <;> rfl)
  exact (((av_prod fun p : ro.Ω × ro.Ω => H p.1).trans (congrArg av (funext fun z => av_const (H z)))).symm.trans (av_equiv e _).symm).trans (av_prod _)
theorem pr_eq {X : Type} [Fintype X] (p : X → Prop) : pr p = av fun x => if p x then 1 else 0 := by simp [pr, av]
theorem av_fib {X O : Type} [Fintype X] {V : X → O} {E : X → Prop} {_ : DecidablePred E} {p : ℝ} (h : ∀ v, pr (fun x => V x = v ∧ E x) ≤ p * pr (V · = v)) {G : O → ℝ} (g : ∀ v, 0 ≤ G v) : (av fun x => if E x then G (V x) else 0) ≤ p * av fun x => G (V x) := by
  have k : ∀ (E : X → Prop) [DecidablePred E], (av fun x => if E x then G (V x) else 0) = ∑ v ∈ image V univ, pr (fun x => V x = v ∧ E x) * G v := fun E _ => by
    simp only [pr_eq, av, div_mul_eq_mul_div, ← sum_div, sum_mul]; rw [sum_comm]
    exact congrArg (· / _) (sum_congr rfl fun x _ => by by_cases e : E x <;> simp [e])
  have := k fun _ => True
  simp only [if_true, and_true] at this
  rw [k, this, mul_sum]; exact sum_le_sum fun v _ => (mul_le_mul_of_nonneg_right (h v) (g v)).trans_eq (mul_assoc ..)
theorem av_sum2 {IM J : Type} [DecidableEq IM] [DecidableEq J] [Fintype IM] [Fintype J] (H : (IM → Out) → (J → Out) → ℝ) : (av fun g : IM ⊕ J → Out => H (g ∘ .inl) (g ∘ .inr)) = av fun h => av fun g => H g h :=
  ((av_equiv (Equiv.sumArrowEquivProdArrow _ _ _) fun p => H p.1 p.2).trans (av_prod _)).trans (av_comm _)
theorem av_cv {J : Type} [DecidableEq J] [Fintype J] (j : J) (v) {H : (J → Out) → ℝ} (h0 : ∀ u, 0 ≤ H u) (h : ∀ u y, H (update u j y) = H u) : (av fun u => if (u j).1 = v then H u else 0) ≤ 1 / 2 ^ 256 * av H := by
  have := av_upd j fun u : J → Out => if (u j).1 = v then H u else 0
  have e : ∀ u y, @update _ (fun _ => Out) (propDecidable <| · = ·) u j y = update u j y := fun _ _ => by congr!
  rw [← av_mul]; refine le_of_eq_of_le (by convert this) (av_le fun u => ?_)
  simp only [e, update_self, h, ← mul_boole (a := H u)]; rw [av_mul, mul_comm, ← pr_eq]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).2 (by convert den (.refl Out) v; rfl)) (h0 u)
namespace Sgn
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] (S : Sgn Key Rq Rl IM J Sd)
/-- the points of the blocks c, given the answers u -/
def cq (r : Rq) (c : J r → Out × Out) (u : J r ⊕ J r → Out) : J r ⊕ J r → In := Sum.elim (fun j => colP 0 (S.ix r j) (S.lab r) (c j).1) fun j => colP 1 (S.ix r j) (u (.inl j)).1 (c j).2
def ca (f : ro.Ω) (r : Rq) (c : J r → Out × Out) (j : J r ⊕ J r) : Out := f (S.cq r c (fun j => f (S.cq r c default j)) j)
noncomputable def run (a : Key) (r : Rq) (s : Sd) : OP In Ent Rl := (askL (S.mp r s) univ.toList).bind fun g => (askL (fun j => colP 0 (S.ix r j) (S.lab r) (S.cb a r g j).1) univ.toList).bind fun u =>
  (askL (fun j => colP 1 (S.ix r j) (u j).1 (S.cb a r g j).2) univ.toList).bind (S.pub a r g)
/-- THE GAME as one program: attacker and signer, t = the signer's secrets -/
noncomputable def tot (a : Key) : Gm Rq Rl α → List Sd → OP In Ent Unit
  | .ask z k, t => .ask z fun e => tot a (k e) t
  | .sign r k, s :: t => (S.run a r s).bind fun l => tot a (k l) t
  | _, _ => .ret ()
/-- the release and the node calls of a run -/
noncomputable def vw (f : ro.Ω) (a : Key) (r : Rq) (g : IM r → Out) (h : J r → Out) : Rl × Finset Ent := ((S.pub a r g h).run (ro.ans f), {e ∈ ro.log f (S.pub a r g h) ∅ | kind e.1 = 3})
noncomputable def vr (ω : ro.Ω) (a : Key) (r : Rq) (s : Sd) := let g := fun i => ω (S.mp r s i); S.vw ω a r g (S.ca ω r (S.cb a r g) ∘ .inr)
/-- output, requests, and the record: the attacker's calls and the signer's node calls -/
noncomputable def res (ω : ro.Ω) (a : Key) : Gm Rq Rl α → List Sd → List Rq → Finset Ent → Option (α × List Rq × Finset Ent)
  | .ret x, _, R, D => some (x, R, D)
  | .ask z k, t, R, D => res ω a (k (ro.ans ω z)) t R (insert (ro.ans ω z) D)
  | .sign r k, s :: t, R, D => res ω a (k (S.vr ω a r s).1) t (r :: R) (D ∪ (S.vr ω a r s).2)
  | _, _, _, _ => none
variable (F : Key → Tk) (nm : ∀ r, In → IM r ⊕ J r ⊕ J r) (opn : ∀ r, Rl → J r → Prop) (pt : ∀ r, Rl → J r → Out × Out) (p : ℝ) (l : ℕ)
/-- names of the points; masks and shut blocks are hidden (the second block also by its chaining value); keys with one image give one law; l private calls a run -/
structure OK : Prop where
  len : ∀ r, Fintype.card (IM r) + (Fintype.card (J r) + Fintype.card (J r)) ≤ l
  km : ∀ r s i, kind (S.mp r s i) = 5 ∧ nm r (S.mp r s i) = .inl i
  kc : ∀ r c u j, nm r (S.cq r c u j) = .inr j
  pub : ∀ a r g h, Pub (S.pub a r g h)
  ms : ∀ r i z, pr (S.mp r · i = z) ≤ p
  new : ∀ a r j z, pr (fun g => (S.cb a r g j).1 = z) ≤ p ∧ pr (fun g => (S.cb a r g j).2 = z) ≤ 2 ^ 256 * p
  pt : ∀ f a r g h j, opn r (S.vw f a r g h).1 j → S.cb a r g j = pt r (S.vw f a r g h).1 j
  hid : ∀ f a r h v j z, ¬ opn r v.1 j → pr (fun g => S.vw f a r g h = v ∧ (S.cb a r g j).1 = z) ≤ p * pr (S.vw f a r · h = v) ∧ pr (fun g => S.vw f a r g h = v ∧ (S.cb a r g j).2 = z) ≤ 2 ^ 256 * p * pr (S.vw f a r · h = v)
  wi : ∀ f a a' r h, F a = F a' → ∀ G : _ → ℝ, (av fun g => G (S.vw f a r g h)) = av fun g => G (S.vw f a' r g h)
/-- no node and no column, or a block of a column of D whose label has R -/
def Pv (R : Leaf.Dg → Prop) (D : Finset Ent) (e : Ent) : Prop := kind e.1 ≠ 2 ∧ kind e.1 ≠ 3 ∨ ∃ i < 2 ^ 32, ∃ x ∈ D, Is x.1 (tg 2 0 i) ∧ R x.1.2.1 ∧ (e = x ∨ Is e.1 (tg 2 1 i) ∧ e.1.2.1 = x.2.1.1)
theorem Pv.mono {R R' D D' e} (h : Pv R D e) (a : ∀ d, R d → R' d) (b : D ⊆ D') : Pv R' D' e := h.imp_right fun ⟨i, l, x, m, u, v, w⟩ => ⟨i, l, x, b m, u, a _ v, w⟩
variable (f0 : ro.Ω)
noncomputable def sch0 (r : Key × Rq) {Θ : Type} (m : Unit → Θ → (Rl × Finset Ent) × (In → Option Out)) : Sch In Out Unit (Rl × Finset Ent) (IM r.2 ⊕ J r.2 ⊕ J r.2) Sd Θ :=
  { nm := nm r.2, P _ s g := Sum.elim (S.mp r.2 s) (S.cq r.2 (S.cb r.1 r.2 (g ∘ .inl)) (g ∘ .inr)), a _ s f := Sum.elim (fun i => f (S.mp r.2 s i)) (S.ca f r.2 (S.cb r.1 r.2 fun i => f (S.mp r.2 s i)))
    rel _ g := S.vw f0 r.1 r.2 (g ∘ .inl) ((g ∘ .inr) ∘ .inr), op _ g i := ∃ j, i = .inr j ∧ opn r.2 (S.vw f0 r.1 r.2 (g ∘ .inl) ((g ∘ .inr) ∘ .inr)).1 (j.elim id id), sim := m }
/-- the intermediate game: private points are answered from a private table; a release copies the opened columns -/
noncomputable def sch (r : Key × Rq) := S.sch0 nm opn f0 r fun _ (θ : Sd × (IM r.2 ⊕ J r.2 ⊕ J r.2 → Out)) => (S.sch0 nm opn f0 r fun _ => Empty.elim).out () θ.1 θ.2
noncomputable def hy (gs : α × List Rq × Finset Ent → List Key) (a b : Key) : Gm Rq Rl α → List Rq → Finset Ent → Adv In Out (Key × Rq) (Rl × Finset Ent)
  | .ret x, R, D => .ret (b ∈ gs (x, R, D))
  | .ask z k, R, D => .ask z fun y => let e := ro.ans (mix f0 fun _ => y) z; hy gs a b (k e) R (insert e D)
  | .sign r k, R, D => .prove (a, r) fun v => hy gs a b (k v.1) (r :: R) (D ∪ v.2)
noncomputable def tbl (r : Rq) (h : J r ⊕ J r → Out) (l : Rl) (x : In) : Option Out := (nm r x).elim (fun _ => none) fun j => if S.cq r (pt r l) h j = x ∧ opn r l (j.elim id id) then some (h j) else none
variable {S F nm opn pt p l f0} {gs : α × List Rq × Finset Ent → List Key}
theorem hy_bd {a b A q n} (h : Gm.Bd A q n) : ∀ R D, Bd (hy (Rl := Rl) f0 gs a b A R D) q n := by
  induction h with
  | ret => exact fun _ _ => .ret
  | ask _ ih => exact fun _ _ => .ask fun _ => ih _ _ _
  | sign _ ih => exact fun _ _ => .prove fun _ => ih _ _ _
theorem hy_sum {G : ℕ} (g : ∀ y, (gs y).length ≤ G) (a) (A : Gm Rq Rl α) : ∀ R D f, ∑ b, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b A R D) f ≤ G := by
  induction A with
  | ret x => intro R D _; simpa [hy, ShapeFamily.VS] using (card_le_card (t := (gs (x, R, D)).toFinset) fun _ => by simp).trans ((List.toFinset_card_le _).trans (g _))
  | ask _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | sign r _ ih =>
    intro R D f; simp only [hy, ShapeFamily.VS, ← av_sum]
    exact (av_le fun θ => ih _ _ _ _).trans (av_const _).le
theorem cq_eq {r c c' u u'} : ∀ {j}, c (j.elim id id) = c' (j.elim id id) → u (.inl (j.elim id id)) = u' (.inl (j.elim id id)) → S.cq r c u j = S.cq r c' u' j
  | .inl j, a, _ => congrArg (fun x : Out × Out => colP 0 (S.ix r j) (S.lab r) x.1) a
  | .inr j, a, b => congrArg₂ (fun (y : Out) (x : Out × Out) => colP 1 (S.ix r j) y.1 x.2) b a
variable (o : S.OK F nm opn pt p l)
include o
theorem OK.le {l'} (h : l ≤ l') : S.OK F nm opn pt p l' := { o with len := fun r => (o.len r).trans h }
theorem run_ok (ω a r s) : (S.run a r s).run (ro.ans ω) = (S.vr ω a r s).1 ∧ ∀ D, let L := ro.log ω (S.run a r s) D; (S.vr ω a r s).2 ⊆ L ∧ ∀ e ∈ L, e ∈ D ∪ (S.vr ω a r s).2 ∨ Pv (S.lab r = ·) L e := by
  have e : ∀ {ι : Type} [Fintype ι] (p : ι → In), (askL p univ.toList).run (ro.ans ω) = fun i => ω (p i) := fun p => funext fun i => (askL_ok ω p univ.toList).1 i (by simp)
  refine ⟨by rw [run, run_bnd, run_bnd, run_bnd, e, e, e]; rfl, fun D => ?_⟩
  rw [run, Ideal.log_bnd, Ideal.log_bnd, Ideal.log_bnd, e, e, e, Ideal.log_cup _ _ (S.pub ..)]
  refine ⟨(filter_subset ..).trans subset_union_right, fun e m => (mem_union.1 m).elim (fun m => ?_) fun m => ?_⟩
  · have k := fun j => mem_union_left (ro.log ω (S.pub a r (fun i => ω (S.mp r s i)) (S.ca ω r (S.cb a r fun i => ω (S.mp r s i)) ∘ .inr)) ∅) (((askL_ok ω (fun j => colP 1 (S.ix r j) (S.ca ω r (S.cb a r fun i => ω (S.mp r s i)) (.inl j)).1 (S.cb a r (fun i => ω (S.mp r s i)) j).2) univ.toList).2 _ _).2
      (.inl (((askL_ok ω (fun j => colP 0 (S.ix r j) (S.lab r) (S.cb a r (fun i => ω (S.mp r s i)) j).1) univ.toList).2 (ro.log ω (askL (S.mp r s) univ.toList) D) _).2 (.inr ⟨j, by simp, rfl⟩))))
    simp only [(askL_ok ..).2] at m
    obtain ((m | ⟨i, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩ := m
    exacts [.inl (mem_union_left _ m), .inr (.inl (by rw [(o.km ..).1]; omega)), .inr (.inr ⟨_, Nat.mod_lt _ (by norm_num), _, k j, (colP_is two_pos ..).2, rfl, .inl rfl⟩), .inr (.inr ⟨_, Nat.mod_lt _ (by norm_num), _, k j, (colP_is two_pos ..).2, rfl, .inr ⟨(colP_is one_lt_two ..).2, rfl⟩⟩)]
  · exact (Classical.em _).imp (fun x => mem_union_right _ (mem_filter.2 ⟨m, x⟩)) fun x => .inl ⟨((o.pub ..).log _ e m).resolve_left (notMem_empty _), x⟩
theorem out_eq (r : Key × Rq) (s) (g : IM r.2 ⊕ J r.2 ⊕ J r.2 → Out) : let v := S.vw f0 r.1 r.2 (g ∘ .inl) ((g ∘ .inr) ∘ .inr); (S.sch nm opn f0 r).out () s g = (v, S.tbl nm opn pt r.2 (g ∘ .inr) v.1) := by
  refine Prod.ext rfl (funext fun x => ?_)
  simp only [Sch.out, tb, tbl, sch, sch0]
  cases nm r.2 x with
  | inl => simp
  | inr j => by_cases c : opn r.2 (S.vw f0 r.1 r.2 (g ∘ .inl) ((g ∘ .inr) ∘ .inr)).1 (j.elim id id) <;> simp [c]; rw [cq_eq (o.pt _ _ _ _ _ _ c) rfl]
theorem sch_ok (p0 : 0 ≤ p) (r) : (S.sch nm opn f0 r).OK p := by
  have q : ∀ x : ℝ, 1 / 2 ^ 256 * (2 ^ 256 * p * x) = p * x := fun _ => by generalize 256 = b; field_simp
  refine ⟨fun _ _ _ i => by cases i; exacts [(o.km ..).2, o.kc ..], fun _ s f g => ⟨by rintro rfl (_ | _ | _) <;> rfl, fun h => ?_⟩, fun _ z => ?_, fun () z G g0 => ?_, fun _ G => (av_prod fun θ => G ((S.sch nm opn f0 r).sim () θ)).symm⟩
  · have : (fun i => f (S.mp r.2 s i)) = g ∘ .inl := funext fun i => h (.inl i)
    refine funext fun | .inl i => h (.inl i) | .inr j => (congrArg (fun u => S.ca f r.2 (S.cb r.1 r.2 u) j) this).trans (.trans ?_ (h (.inr j)))
    cases j; rfl; exact congrArg (fun u : Out => f (colP 1 _ u.1 _)) (h (.inr (.inl _)))
  · generalize (S.sch nm opn f0 r).nm z = i; obtain i | j := i
    · exact (av_comm _).le.trans ((av_le fun _ => (pr_eq _).ge.trans (o.ms r.2 i _)).trans (av_const p).le)
    refine (av_le fun s => (av_sum2 fun g h => if S.cq r.2 (S.cb r.1 r.2 g) h j = z then 1 else 0).le.trans ?_).trans (av_const p).le
    obtain j | j := j
    · exact (av_le fun _ => (pr_eq _).ge.trans ((pr_mono fun s e => congrArg (·.2.2) e).trans (o.new r.1 r.2 j _).1)).trans (av_const _).le
    refine (av_le fun h => (pr_eq _).ge.trans ?_).trans ((av_cv (.inl j) z.2.1 (H := fun _ => 2 ^ 256 * p * 1) (fun _ => by positivity) fun _ _ => rfl).trans_eq (by rw [av_const, q, mul_one]))
    split; exacts [(pr_mono fun s e => congrArg (·.2.2) e).trans ((o.new r.1 r.2 j _).2.trans_eq (mul_one _).symm), (pr_false fun _ e => ‹¬ _› (congrArg (·.2.1) e)).le]
  simp only [out_eq o, av_const]
  generalize (S.sch nm opn f0 r).nm z = i; obtain i | j := i
  · refine (av_comm _).le.trans ((av_le fun g => ?_).trans (av_mul ..).le)
    refine (av_le fun s => ?_).trans ((av_mul ..).le.trans ((mul_le_mul_of_nonneg_left ((pr_eq _).ge.trans (o.ms r.2 i z)) (g0 _)).trans_eq (mul_comm ..)))
    split
    · next x => rw [if_pos (show S.mp r.2 s i = _ from x.1), mul_one]
    · exact mul_nonneg (g0 _) (by split <;> norm_num)
  let H := fun (b : Out × Out → Out) (h : J r.2 ⊕ J r.2 → Out) => av fun g => let v := S.vw f0 r.1 r.2 g (h ∘ .inr); if b (S.cb r.1 r.2 g (j.elim id id)) = z.2.2 ∧ ¬ opn r.2 v.1 (j.elim id id) then G (v, S.tbl nm opn pt r.2 h v.1) else 0
  have k : ∀ b {p'}, 0 ≤ p' → (∀ h v, ¬ opn r.2 v.1 (j.elim id id) → pr (fun g => S.vw f0 r.1 r.2 g h = v ∧ b (S.cb r.1 r.2 g (j.elim id id)) = z.2.2) ≤ p' * pr (S.vw f0 r.1 r.2 · h = v)) →
      av (H b) ≤ p' * av fun h => av fun g => let v := S.vw f0 r.1 r.2 g (h ∘ .inr); G (v, S.tbl nm opn pt r.2 h v.1) := fun b p' p0 w => (av_le fun h => av_fib (p := p') (G := fun v => G (v, S.tbl nm opn pt r.2 h v.1)) (fun u => by
    by_cases c : opn r.2 u.1 (j.elim id id)
    · refine (pr_false ?_).trans_le (mul_nonneg p0 (pr_nonneg _)); exact fun g x => x.2.2 (x.1 ▸ c)
    · exact (pr_mono fun g x => ⟨x.1, x.2.1⟩).trans (w _ _ c)) fun _ => g0 _).trans (av_mul ..).le
  rw [av_sum2 fun g h => G (S.vw f0 r.1 r.2 g (h ∘ .inr), S.tbl nm opn pt r.2 h (S.vw f0 r.1 r.2 g (h ∘ .inr)).1)]
  refine (av_le fun s => (av_le fun g => ?_).trans ((av_sum2 fun g h => let v := S.vw f0 r.1 r.2 g (h ∘ .inr); if S.cq r.2 (S.cb r.1 r.2 g) h j = z ∧ ¬ opn r.2 v.1 (j.elim id id) then G (v, S.tbl nm opn pt r.2 h v.1) else 0).le.trans ?_)).trans (av_const _).le
  · dsimp only; split
    · next x => rw [if_pos ⟨x.1, fun c => x.2 ⟨j, rfl, c⟩⟩]
    · split; exacts [g0 _, le_rfl]
  have w : ∀ {a b : Prop} {_ : Decidable a} {_ : Decidable b} {v}, (a → b) → (if a then G v else 0) ≤ if b then G v else 0 := fun i => by split; exact (if_pos (i ‹_›)).ge; split; exacts [g0 _, le_rfl]
  obtain j | j := j
  · exact (av_le fun h => av_le fun g => w (.imp_left fun e => congrArg (·.2.2) e)).trans (k (·.1) p0 fun h v c => (o.hid _ _ _ _ _ _ _ c).1)
  refine (av_le fun h => ?_).trans ((av_cv (.inl j) z.2.1 (H := H (·.2)) (fun _ => av_nn fun _ => by dsimp only; split; exacts [g0 _, le_rfl]) fun h y => congrArg av (funext fun g => ?_)).trans
    ((mul_le_mul_of_nonneg_left (k (·.2) (by positivity) fun h v c => (o.hid _ _ _ _ _ _ _ c).2) (by positivity)).trans_eq (q _)))
  · split; exact av_le fun g => w (.imp_left fun e => congrArg (·.2.2) e)
    exact (av_le fun g => (if_neg fun x => ‹¬ _› (congrArg (·.2.1) x.1)).le).trans (av_const _).le
  · rw [show update h (.inl j) y ∘ .inr = h ∘ .inr from funext fun _ => by simp]
    refine if_ctx_congr Iff.rfl (fun c => congrArg (G ⟨_, ·⟩) (funext fun x => ?_)) fun _ => rfl
    rw [tbl, tbl]; obtain _ | i := nm r.2 x; rfl
    by_cases e : i.elim id id = j; · simp only [Sum.elim_inr, e, show ¬ opn _ _ j from c.2, and_false, if_false]
    rw [Sum.elim_inr, Sum.elim_inr, cq_eq rfl (update_of_ne (Sum.inl_injective.ne e) y h), update_of_ne (by rintro rfl; exact e rfl)]
theorem hy_wi {a a' b} (e : F a = F a') (A : Gm Rq Rl α) : ∀ R D f, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b A R D) f = ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a' b A R D) f := by
  induction A with
  | ret => exact fun _ _ _ => rfl
  | ask _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | sign r k ih =>
    intro R D f
    have : ∀ a, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b (.sign r k) R D) f = av fun h => av fun g => let v := S.vw f0 a r g (h ∘ .inr); ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b (k v.1) (r :: R) (D ∪ v.2)) (ov f (S.tbl nm opn pt r h v.1)) := fun a => by
      rw [← av_sum2]; refine (av_prod _).trans ((av_const (X := Sd) _).symm.trans (congrArg av (funext fun s => congrArg av (funext fun g => ?_)))).symm
      rw [show (S.sch nm opn f0 (a, r)).sim () (s, g) = _ from out_eq o (a, r) s g]
    simp only [this, ih]
    exact congrArg av (funext fun h => o.wi _ _ _ _ _ e fun v => ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a' b (k v.1) (r :: R) (D ∪ v.2)) (ov f (S.tbl nm opn pt r h v.1)))
theorem hy_real {a f A q n} (h : Gm.Bd A q n) : ∀ R D, pr (fun t : Fin n → Sd => ∃ y, S.res (mix f0 f) a A (List.ofFn t) R D = some y ∧ a ∈ gs y) = ShapeFamily.VR (S.sch nm opn f0) f (hy f0 gs a a A R D) := by
  induction h with
  | ret => intro R D; simp [res, hy, ShapeFamily.VR, pr_eq, av_const]
  | @ask z _ _ _ _ ih => intro R D; rw [hy, ShapeFamily.VR, ← show ro.ans (mix f0 f) z = _ from ans_mix (g := fun _ => f z) rfl fun _ x => if_neg x]; exact ih _ _ _
  | @sign r k _ n _ ih =>
    intro R D
    rw [← pr_equiv (Fin.consEquiv fun _ => Sd), pr_avg]
    refine congrArg av (funext fun s => ?_)
    have m : ∀ {z}, kind z = 2 ∨ kind z = 5 → mix f0 f z = f z := fun x => if_pos x
    have c : ∀ c, S.ca (mix f0 f) r c = S.ca f r c := fun c => have : ∀ u j, mix f0 f (S.cq r c u j) = f (S.cq r c u j) := fun u j => m (.inl (by cases j; exacts [(colP_is two_pos ..).1, (colP_is one_lt_two ..).1])); funext fun j => by simp only [ca, this]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, res, vr, c, m (.inr (o.km ..).1), vw, (o.pub ..).mix.1, (o.pub ..).mix.2]
    exact ih _ _ _
/-- THE KEY STAYS HIDDEN, for ANY function f0 off columns and masks: A sees F a, makes q calls and n requests; gs = any G guesses made from its output, the requests and the record -/
theorem same (p0 : 0 ≤ p) {G : ℕ} (g : ∀ y, (gs y).length ≤ G) {A : Tk → Gm Rq Rl α} {q n} (h : ∀ e, (A e).Bd q n) (f0) :
    pr (fun x : (Key × (Fin n → Sd)) × ro.Ω => ∃ y, S.res (mix f0 x.2) x.1.1 (A (F x.1.1)) (List.ofFn x.1.2) [] ∅ = some y ∧ x.1.1 ∈ gs y) ≤
    n * (2 * q + n * l) * p + Fintype.card Tk * G / Fintype.card Key := by
  let W := fun e b => av (ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs (Function.invFun F e) b (A e) [] ∅))
  rw [← pr_equiv (Equiv.prodAssoc ..).symm, pr_avg]
  refine (av_le (g := fun a => _ + W (F a) a) fun a => ?_).trans ((av_add ..).le.trans (add_le_add (av_const _).le (div_le_div_of_nonneg_right ?_ (by positivity))))
  · rw [pr_swap, pr_avg]
    have := (abs_le.1 (ShapeFamily.zk (sch_ok (f0 := f0) o p0) (fun r => (Fintype.card_sum.trans (congrArg _ Fintype.card_sum)).trans_le (o.len r.2)) p0 (hy_bd (f0 := f0) (gs := gs) (a := a) (b := a) (h (F a)) [] ∅))).2
    rw [funext (hy_wi o (Function.invFun_eq ⟨a, rfl⟩).symm _ _ _)] at this
    simp only [Equiv.prodAssoc_symm_apply, hy_real o (h _)]; exact sub_le_iff_le_add.1 this
  · have w0 : ∀ e b, 0 ≤ W e b := fun _ _ => av_nn fun _ => (ShapeFamily.VS01 ..).1
    refine (sum_le_sum fun a _ => single_le_sum (f := (W · a)) (fun e _ => w0 e a) (mem_univ (F a))).trans (sum_comm.le.trans ((sum_le_card_nsmul _ _ (G : ℝ) fun e _ => ?_).trans (by simp)))
    simp only [W, av, ← sum_div]; rw [sum_comm]
    exact (av_le fun _ => hy_sum g ..).trans (av_const _).le
#print axioms same
end Sgn
end TowerProofs.SqueezeOracle

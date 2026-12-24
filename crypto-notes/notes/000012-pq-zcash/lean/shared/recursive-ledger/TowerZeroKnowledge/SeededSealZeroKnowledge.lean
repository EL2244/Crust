import TowerZeroKnowledge.MaskedSealZk
import TowerProofs.LiftProgramChange
import TowerZeroKnowledge.LeafPrivateCalls
import TowerZeroKnowledge.TreeSaltLevels
/-! Classical zero knowledge of the SEEDED seal: a uniform function on its private tags (seed, masks, columns of level 0), no salts; the simulator plants the opened columns. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs.CosetLeafHiding
variable {D R J IM Dat M W Ω Θ Rq St : Type} {c b : ℕ} [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype J] [Fintype IM] [Fintype Dat] [Fintype Ω] [Nonempty Ω] [Fintype Θ] [Nonempty Θ]
theorem pr_ind (p : Ω → Prop) : pr p = av fun x => ind (p x) 1 := pr_av p
/-- a chain whose calls read the whole answer before them -/
def hd2 (s : M) (y : Fin (c + 1) → M) : Fin (c + 1) → M := Fin.cases s fun j => y j.castSucc
def ch2 (s : M) (F : Fin (c + 1) → M → M) : Fin (c + 1) → M := Fin.induction (F 0 s) fun j y => F j.succ y
theorem ch2_iff {s : M} {F} {y : Fin (c + 1) → M} : ch2 s F = y ↔ ∀ j, F j (hd2 s y j) = y j :=
  ⟨by rintro rfl; exact Fin.cases rfl fun j => rfl, fun h => funext (Fin.induction (h 0) fun j e => by rw [← h, hd2, Fin.cases_succ, ← e]; rfl)⟩
/-- a point is (tag, chain value, data); sp, mp = the data of the seed and mask calls -/
structure Sl (D R J IM Dat M W Ω Θ Rq St : Type) (c b : ℕ) where
  sp : Rq → Fin (c + 1) → D × R → Dat
  mp : Rq → D × R → Dat
  h0 : St → J → D
  dat : Fin (b + 1) → M → Dat
  dec : (IM → D × R) → Ω
  stm : Rq → St
  leaf : Rq → Ω → J → M
  vw : Rq → (J → D) → Ω → W
  sv : St → (J → D) → Θ → W
  op : St → W → J → Prop
  an : St → W → J → M
namespace Sl
open Lf (dg)
variable (L : Sl D R J IM Dat M W Ω Θ Rq St c b)
def cp (t : St) (m : J → M) (gc : J × Fin (b + 1) → D × R) (x : J × Fin (b + 1)) : D × Dat := (hd (L.h0 t x.1) (fun j => gc (x.1, j)) x.2, L.dat x.2 (m x.1))
def pts (r : Rq) (sd : D × R) (g6 : Fin (c + 1) → D × R) (u : Ω) (gc : J × Fin (b + 1) → D × R) : Nm c IM J b → D × Dat
  | .inl j => ((hd2 sd g6 j).1, L.sp r j (hd2 sd g6 j))
  | .inr (.inl _) => ((g6 (.last c)).1, L.mp r (g6 (.last c)))
  | .inr (.inr x) => L.cp (L.stm r) (L.leaf r u) gc x
/-- the prover: a chain from the hidden word, mask calls on its last answer, column chains from a public head -/
def ans (r : Rq) (sd : D × R) (f : Nm c IM J b × D × Dat → D × R) : Nm c IM J b → D × R :=
  let g6 := ch2 sd fun j y => f (.inl j, y.1, L.sp r j y); let gm := fun i => f (.inr (.inl i), (g6 (.last c)).1, L.mp r (g6 (.last c)))
  Sum.elim g6 (Sum.elim gm fun x => chn (L.h0 (L.stm r) x.1) (fun j y => f (.inr (.inr (x.1, j)), y, L.dat j (L.leaf r (L.dec gm) x.1))) x.2)
/-- release (all digests, the view) and planted entries -/
noncomputable def fin (t : St) (v : W) (gc : J × Fin (b + 1) → D × R) : ((J → D) × W) × (Nm c IM J b × D × Dat → Option (D × R)) :=
  ((dg gc, v), fun z => match z.1 with | .inr (.inr x) => if L.cp t (L.an t v) gc x = z.2 ∧ L.op t v x.1 then some (gc x) else none | _ => none)
noncomputable def sch : Sch (Nm c IM J b × D × Dat) (D × R) Rq ((J → D) × W) (Nm c IM J b) (D × R) ((J × Fin (b + 1) → D × R) × Θ) where
  nm := Prod.fst
  P r sd g i := (i, L.pts r sd (fun j => g (.inl j)) (L.dec fun i => g (.inr (.inl i))) (fun x => g (.inr (.inr x))) i)
  a := L.ans
  rel r g := let d := dg fun x => g (.inr (.inr x)); (d, L.vw r d (L.dec fun i => g (.inr (.inl i))))
  op r g i := ∃ x, i = .inr (.inr x) ∧ L.op (L.stm r) (L.vw r (dg fun x => g (.inr (.inr x))) (L.dec fun i => g (.inr (.inl i)))) x.1
  sim r θ := L.fin (L.stm r) (L.sv (L.stm r) (dg θ.1) θ.2) θ.1
noncomputable def adv (A : Adv (Nm c IM J b × D × Dat) (D × R) Rq ((J → D) × W)) : ℝ := |(av fun f => L.sch.VR f A) - av (L.sch.VS A)|
variable {L} {p : ℝ} (hs : ∀ r y, (∀ j, (pr fun a : D × R => (a.1, L.sp r j a) = y) ≤ p) ∧ (pr fun a : D × R => (a.1, L.mp r a) = y) ≤ p)
include hs
theorem key (r) (z : Nm c IM J b × D × Dat) (G : Ω → (J × Fin (b + 1) → D × R) → ℝ) (G0 : ∀ u gc, 0 ≤ G u gc) (e : ∀ x, z.1 = .inr (.inr x) → ∀ gc, (av fun u => ind (L.dat x.2 (L.leaf r u x.1) = z.2.2) (G u gc)) ≤ p * av (G · gc)) :
    (av fun sd => av fun g6 => av fun u => av fun gc => ind (L.pts r sd g6 u gc z.1 = z.2) (G u gc)) ≤ p * av fun u => av (G u) := by
  have it : ∀ q : Prop, (av fun u => av fun gc => ind q (G u gc)) = (av fun u => av (G u)) * ind q 1 := fun q => by unfold ind; split_ifs <;> simp [av_const]
  have c6 : ∀ i (φ : _ → Prop), (av fun g6 : Fin (c + 1) → D × R => ind (φ (g6 i)) 1) = pr φ := fun i φ => by
    have := av_upd i fun g6 : Fin (c + 1) → D × R => ind (φ (g6 i)) 1
    simp only [Function.update_self, av_const] at this; rw [pr_ind, ← this]; congr!
  have n := av_nn fun u => av_nn (G0 u)
  obtain ⟨j | i | x, y⟩ := z <;> simp only [pts, it, av_mul, av_const]
  · rw [mul_comm]; refine mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ ((hs r y).1 j)) n
    refine Fin.cases ?_ (fun j => ?_) j <;> simp only [hd2, Fin.cases_zero, Fin.cases_succ, av_const]; exacts [(pr_ind _).symm, c6 _ fun a => (a.1, L.sp r j.succ a) = y]
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((c6 _ fun a => (a.1, L.mp r a) = y).trans_le (hs r y).2) n
  rw [av_comm, av_comm G, ← av_mul]
  exact av_le fun gc => le_trans (av_le fun u => by unfold ind; split_ifs with a d; exacts [le_rfl, (d (congrArg Prod.snd a)).elim, G0 _ _, le_rfl]) (e x rfl gc)
/-- hs: seed and mask calls show hidden bits of the answer before; sh: a block of a column is hard to guess, before the proof (F = 1) and, if the column is not opened, given the view -/
theorem ok (ud : Unif L.dec) (o : W) (law : ∀ r d, ∀ v ≠ o, pr (L.vw r d · = v) = pr (L.sv (L.stm r) d · = v)) (ha : ∀ r d ω x, L.op (L.stm r) (L.vw r d ω) x → L.an (L.stm r) (L.vw r d ω) x = L.leaf r ω x)
    (sh : ∀ r d x j y (F : W → ℝ), (∀ v, 0 ≤ F v) → (F = 1 ∨ ∀ v, L.op (L.stm r) v x → F v = 0) → (av fun u => ind (L.dat j (L.leaf r u x) = y) (F (L.vw r d u))) ≤ p * av fun u => F (L.vw r d u)) (p0 : 0 ≤ p) :
    L.sch.OK p := by
  have split : ∀ H : _ → _ → _ → ℝ, (@av _ (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _) fun g : Nm c IM J b → D × R => H (fun j => g (.inl j)) (L.dec fun i => g (.inr (.inl i))) fun x => g (.inr (.inr x))) =
      av fun g6 => av fun u => av fun gc => H g6 u gc := fun H => by
    rw [← @av_equiv _ _ _ (_) ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _))).symm, av_prod]
    exact congrArg av (funext fun g6 => (av_prod _).trans (av_unif ud fun u => av (H g6 u)))
  let fn := fun r u gc => L.fin (L.stm r) (L.vw r (dg gc) u) gc
  have eo : ∀ r s g, L.sch.out r s g = fn r (L.dec fun i => g (.inr (.inl i))) fun x => g (.inr (.inr x)) := fun r s g => Prod.ext rfl (funext fun ⟨i, y⟩ => by
    obtain j | i | x := i <;> simp only [Sch.out, sch, tb, fn, fin, pts, cp, reduceCtorEq, Sum.inr.injEq, false_and, exists_false, and_false, if_false, exists_eq_left', Prod.mk.injEq, true_and]
    refine if_congr (and_congr_left fun a => by rw [ha _ _ _ _ a]) rfl rfl)
  have pe : ∀ (z : Nm c IM J b × D × Dat) y, (z.1, y) = z ↔ y = z.2 := fun z y => by simp [Prod.ext_iff]
  have cc : ∀ (f : Nm c IM J b × D × Dat → D × R) x s0 (m : M) y, (chn s0 fun j y => f (.inr (.inr (x, j)), y, L.dat j m)) = y ↔ ∀ j, f (.inr (.inr (x, j)), hd s0 y j, L.dat j m) = y j := fun _ _ _ _ _ => chn_iff
  refine ⟨fun _ _ _ _ => rfl, fun r s f g => ⟨?_, fun h => ?_⟩, fun r z => ?_, fun r z F F0 => ?_, fun r F => ?_⟩
  · rintro rfl (j | i | x)
    exacts [ch2_iff (F := fun j y => f (.inl j, y.1, L.sp r j y)).mp rfl j, rfl, by
      simp only [sch, ans, pts, cp, Sum.elim_inl, Sum.elim_inr]; exact (cc f x.1 _ _ _).mp rfl x.2]
  · have a : (ch2 s fun j y => f (.inl j, y.1, L.sp r j y)) = fun j => g (.inl j) := ch2_iff.mpr fun j => h (.inl j)
    have m : (fun i => f (.inr (.inl i), (g (.inl (.last c))).1, L.mp r (g (.inl (.last c))))) = fun i => g (.inr (.inl i)) := funext fun i => h (.inr (.inl i))
    simp only [sch, ans, a, m]
    funext i; obtain j | i | x := i; exacts [rfl, rfl, by
      refine congrFun ((cc f x.1 _ _ fun j => g (.inr (.inr (x.1, j)))).mpr fun j => ?_) x.2; exact h (.inr (.inr (x.1, j)))]
  · have := key hs r z (fun _ _ => 1) (fun _ _ => zero_le_one) fun x _ gc => sh r (dg gc) _ _ _ 1 (fun _ => zero_le_one) (.inl rfl)
    simp only [av_const, mul_one, ← split, ind] at this
    simp only [sch, pe]; convert this
  · let G := fun v gc => if ∃ x, z.1 = .inr (.inr x) ∧ L.op (L.stm r) v x.1 then 0 else F (L.fin (L.stm r) v gc)
    have G0 : ∀ v gc, 0 ≤ G v gc := fun _ _ => by simp only [G]; split_ifs; exacts [le_rfl, F0 _]
    have := key hs r z (fun u gc => G (L.vw r (dg gc) u) gc) (fun _ _ => G0 ..) fun x e gc => sh r _ _ _ _ (G · gc) (G0 · _) (.inr fun v m => if_pos ⟨_, e, m⟩)
    simp only [eo, split fun _ u gc => F (fn r u gc), av_const]
    refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul_of_nonneg_left (av_le fun _ => av_le fun _ => by simp only [G]; split_ifs; exacts [F0 _, le_rfl]) p0))
    simp only [← split, sch, pe, G, ite_and, ite_not, fn, ind]
  · simp only [eo, split fun _ u gc => F (fn r u gc), av_const, av_prod]
    exact (av_comm _).trans (congrArg av (funext fun gc => av_law o (law r _) fun v => F (L.fin (L.stm r) v gc)))
omit hs in
theorem zk (h : L.sch.OK p) (p0 : 0 ≤ p) {A q n} (bd : Bd A q n) : L.adv A ≤ n * (2 * q + n * (c + 1 + (Fintype.card IM + Fintype.card J * (b + 1)))) * p := by
  have := Sch.zk h p0 bd
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
  push_cast at this
  unfold adv; convert this using 1; congr!
end Sl
theorem unif_w {A : Type} [Fintype A] [Nonempty A] (col : Ω → A) (G : Ω → ℝ) (h : ∀ a a', (av fun u => ind (col u = a) (G u)) = av fun u => ind (col u = a') (G u)) (φ : A → Prop) : (av fun u => ind (φ (col u)) (G u)) = pr φ * av G := by
  have k : ∀ φ : A → Prop, (av fun u => ind (φ (col u)) (G u)) = #{a | φ a} * av fun u => ind (col u = Classical.arbitrary A) (G u) := fun φ => by
    rw [show (fun u => ind (φ (col u)) (G u)) = fun u => ∑ a, (if φ a then 1 else 0) * ind (col u = a) (G u) from funext fun u => by simp [ind], av_sum]
    simp only [av_mul, h _ (Classical.arbitrary A), ← sum_mul, sum_boole]
  have := k fun _ => True; have c := cardV_pos (V := A)
  rw [k, show av G = _ from Eq.trans (by simp [ind]) this, pr, filter_true, card_univ]; field_simp
end TowerProofs.CosetLeafHiding
namespace TowerProofs.ReferenceVerifier
open VP VO AP SignatureCalls CosetLeafHiding
attribute [local irreducible] instFintypeQ
theorem AP.Cmp.triv {α} (p : AP α) : Cmp (fun _ => True) p := by induction p <;> simp only [Cmp, implies_true, *]
theorem AP.none_bind {α β S} {f g : α → AP β} (e : ∀ a h, play S (f a) h = none ↔ play S (g a) h = none) (p : AP α) : ∀ h, play S (p.bind f) h = none ↔ play S (p.bind g) h = none := by
  induction p <;> simp only [AP.bind, play, Option.bind_eq_none_iff, ite_eq_right_iff, implies_true, *]
namespace Vs
variable (s : Vs) (la : ℕ) (L : Lu) (E X : Type)
/-- TsZero with each point y ≤ L.N added to Y -/
def TsPoints (η : ℕ → List Q) (Y : List ℕ) : Prop := ∀ y ≤ L.N, TsZero L η (y :: Y)
/-- a request: the statement with public data, a table with true rows, all else that the caller picks -/
abbrev Req := {r : ((ℕ → Q) × E) × T2 Q × X // s.Tb L r.2.1 ∧ (s.sx la r.1.1).Hon (fun i => r.2.1 (s.ix i)) r.1.1}
variable {E X} {D R IM Dat : Type} {c b : ℕ} (sp : s.Req la L E X → Fin (c + 1) → D × R → Dat) (mp : s.Req la L E X → D × R → Dat) (h0 : (ℕ → Q) × E → Fin (L.N + 1) → D) (dat : Fin (b + 1) → (Fin 128 → Q) × Q → Dat)
  (dec : (IM → D × R) → s.Om L) (S : (ℕ → Q) × E → (Fin (L.N + 1) → D) → List Q → Option (ℕ → Q))
/-- the simulator runs on the table 0 -/
noncomputable def sl : Sl D R (Fin (L.N + 1)) IM Dat ((Fin 128 → Q) × Q) (Option (List Q)) (s.Om L) (s.Om L) (s.Req la L E X) ((ℕ → Q) × E) c b :=
  let V := fun x t W d (ω : s.Om L) => play (S x d) ((s.sx la x.1).prv L x.1 t L.t (TsPoints L) (s.tO L W ω) (AP.ex0 ω.2)) []; let o := fun (x : _ × E) (v : Option (List Q)) => v.bind fun v => VP.out (v.getD · 0) ((s.sx la x.1).V0 L x.1 L.t) 0
  ⟨sp, mp, h0, dat, dec, (·.1.1), fun r ω y => (fun ρ => enc L y fun c => sy (s.tO L r.1.2.1 ω) (ρ + 128 * c), enc L y (AP.ex0 ω.2)), fun r => V r.1.1 0 r.1.2.1, (V · 1 0),
    fun x v y => ∃ a ∈ o x v, y.1 ∈ a.1.2.1, fun x v y => (o x v).elim 0 fun a => let i := 129 * a.1.2.1.idxOf y.1; (fun ρ => a.1.2.2 (i + ρ), a.1.2.2 (i + 128))⟩
variable {s la L sp mp dat dec}
theorem prv_cmp {x n g C p} : Cmp (fun o => o.2.1.length = L.t ∧ ∀ i < 129 * n, o.2.2 i = colm L (sy C) p o.2.1 i) (s.prv L x 0 n g C p) := fun _ _ _ _ => (Cmp.triv _).bind fun _ _ => (Cmp.triv _).bind fun _ _ => (Cmp.triv _).bind fun _ _ _ _ _ _ _ e =>
  ⟨by simp [xs], by rwa [show mv _ _ _ p 0 _ _ _ _ = p from funext fun _ => by simp [mv]] at e⟩
theorem col_any (G : s.Geo L) {W a y} (b : s.Tb L W) (u : ∀ ρ y, Fq (a ρ y)) (l : y < 2 ^ 32) : ∃ ω, Col L [y] (s.tO L W ω) a := by
  have g5 : s.N1 ≤ s.N0 := Nat.mul_le_mul_left _ (Nat.sub_le ..); have := G.1; have := G.2.1
  generalize hf : (fun i => a i y - enc L y fun c => sy (s.tO L W 0) (i + 128 * c)) = f
  have fq : ∀ i, Fq (f i) := fun i => by simp only [← hf, Fq, AP.enc, Code.enc, sub_pow_char_pow, fr_sum, mul_pow, rs_fix cantorQ, show ∀ i, _ = sy _ i from sy_fq fun i c => (tO_ok G b 0 i c).1, show _ = a i y from u ..]
  refine ⟨(fun i c => if i.1 < 128 then ⟨_, Coin.cdQ_ok.1 (f i) c⟩ else 0, 0), fun ρ m => List.forall_mem_singleton.2 ?_⟩
  rw [← sub_add_cancel (a ρ y) (enc L y fun c => sy (s.tO L W 0) (ρ + 128 * c)), show _ - _ = f ρ from congrFun hf ρ, ← sub_eq_iff_eq_add, AP.enc, AP.enc, Code.enc, Code.enc, ← sum_sub_distrib, sum_eq_single_of_mem 0 (mem_range.2 (by show 0 < L.k; omega)) fun i _ n => ?_]
  · rw [Coin.cdQ_ok.2 _ (fq ρ)]; simp only [rs, if_pos l, Nat.zero_testBit, Bool.false_eq_true, if_false, prod_const_one, mul_one, sy, ← sum_sub_distrib]
    exact sum_congr rfl fun c k => by simp [tO, tab, AP.ex0, show ρ < s.N0 by omega, mem_range.1 k, m]
  refine sub_eq_zero.2 (congrArg (· * _) (sum_congr rfl fun c _ => ?_))
  simp only [tO, tab, AP.ex0]; split; swap; rfl
  simp [*, show ¬ ρ + 128 * i < 128 by omega]
variable [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype IM] [Fintype Dat]
variable (G : s.Geo L) (h : ∀ x, (s.sx la x).CoreJ) (N : L.N < 2 ^ 32) (ud : Unif dec) {p : ℝ} (p0 : 0 ≤ p)
  (hs : ∀ r y, (∀ j, (pr fun a : D × R => (a.1, sp r j a) = y) ≤ p) ∧ (pr fun a : D × R => (a.1, mp r a) = y) ≤ p) (d0 : ∀ j y, (pr fun a : Fin 128 → fix Q 32 => ∃ z, dat j ((a ·), z) = y) ≤ p)
include G h N ud p0 hs d0
attribute [local irreducible] prv V0 play pr av KeccakPrograms.Prog.withT sy AP.enc B2 in
theorem okK : (s.sl la L sp mp h0 dat dec S).sch.OK p := by
  have t0 : s.Tb L 0 := fun _ _ => ⟨.inl rfl, fun _ => rfl⟩
  have := Sl.ok (L := s.sl la L sp mp h0 dat dec S) hs ud none (fun r d v n => ?_) (fun r d ω y ⟨a, m, k⟩ => ?_) (fun r d y j z F F0 e => ?_) p0
  · convert this
  · obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 n
    exact zk0 (s := s.sx la r.1.1.1) G (h _) r.2.1 r.2.2 t0 (fun η Y u a b f => (u 0 (Nat.zero_le _) a b f).imp fun _ => .imp_right (.imp_left fun z x m => z x (.tail _ m))) ..
  · obtain ⟨v, p, e⟩ := Option.bind_eq_some_iff.1 m
    obtain ⟨l, w⟩ := prv_cmp.out ((play_iff _ _).1 p).2.1 (by rw [prv_er]; exact e)
    have i := List.idxOf_lt_length_of_mem k
    have : ∀ ρ < 129, a.1.2.2 (129 * a.1.2.1.idxOf y.1 + ρ) = _ := fun ρ u => (w _ (by omega)).trans (by rw [colm, Nat.mul_add_mod, Nat.mod_eq_of_lt u, show (_ + ρ) / 129 = a.1.2.1.idxOf y.1 by omega, List.getD_eq_getElem _ _ i, List.getElem_idxOf])
    exact (congrArg (Option.elim · _ _) m).trans (Prod.ext (funext fun ρ => (this ρ (by omega)).trans (if_pos ρ.2)) ((this 128 (by omega)).trans (if_neg (lt_irrefl _))))
  let col := fun ω (ρ : Fin 128) => (⟨enc L y fun c => sy (s.tO L r.1.2.1 ω) (ρ + 128 * c), by
    simp only [mem_fix, AP.enc, Code.enc, fr_sum, mul_pow, rs_fix cantorQ, show ∀ i, _ = sy _ i from sy_fq fun i c => (tO_ok G r.2.1 ω i c).1]⟩ : fix Q 32)
  have fq : ∀ (a : Fin 128 → fix Q 32) ρ (_ : ℕ), Fq (AP.ex0 a ρ : fix Q 32) := fun a ρ _ => (AP.ex0 a ρ).2
  have ce : ∀ ω a, col ω = a ↔ Col L [y.1] (s.tO L r.1.2.1 ω) fun ρ _ => (AP.ex0 a ρ : fix Q 32) := fun ω a => by
    simp only [Col, List.forall_mem_singleton, funext_iff, Subtype.ext_iff, col, Fin.forall_iff]; exact forall₂_congr fun ρ l => by rw [AP.ex0, dif_pos l]
  have u0 : ∀ a a', pr (col · = a) = pr (col · = a') := pr_shift (fun _ a _ _ => (col_any G r.2.1 (fq a) (by omega)).imp fun _ => (ce ..).2) fun _ _ _ _ _ u v w => by
    rw [ce] at *; rw [(tO_add (W := r.1.2.1)).1]; exact u.add v w
  let V := fun n (ω : s.Om L) => play (S r.1.1 d) ((s.sx la r.1.1.1).prv L r.1.1.1 0 n (TsPoints L) (s.tO L r.1.2.1 ω) (AP.ex0 ω.2)) []
  have u1 : ∀ n ≤ L.t, ∀ v : List Q, (s.sx la r.1.1.1).Sh L r.1.1.1 n (TsPoints L) [y.1] (v.getD · 0) → ∀ a a', (pr fun ω => V n ω = some v ∧ col ω = a) = pr fun ω => V n ω = some v ∧ col ω = a' := fun n l v t a a' => by
    simp only [ce]; exact (zk (s := s.sx la r.1.1.1) G (h _) r.2.1 r.2.2 t0 (fq a) (fq a) l _ t).trans (zk (s := s.sx la r.1.1.1) G (h _) r.2.1 r.2.2 t0 (fq a') (fq a) l _ t).symm
  have u2 : ∀ a a', (pr fun ω => V L.t ω = none ∧ col ω = a) = pr fun ω => V L.t ω = none ∧ col ω = a' := fun a a' => by
    have := av_law (f := fun ω => if col ω = a then some (V 0 ω) else none) (g := fun ω => if col ω = a' then some (V 0 ω) else none) (some none) (fun v n => ?_) fun v => ind (v = some none) 1
    · have e : ∀ ω, V L.t ω = none ↔ V 0 ω = none := fun ω => by
        unfold V prv; simp only [play, Option.bind_eq_none_iff]
        exact forall₄_congr fun _ _ _ _ => none_bind (fun _ => none_bind (fun _ => none_bind (fun _ _ => by simp [play]) _) _) _ _
      simpa only [pr_ind, e, Option.ite_none_right_eq_some, Option.some.injEq, and_comm] using this
    rcases v with _ | _ | v; swap; exact (n rfl).elim
    · have := av_law (f := (col · = a)) (g := (col · = a')) False (fun v n => by rw [eq_true (not_not.1 (mt eq_false n))]; simpa only [eq_iff_iff, iff_true] using u0 a a') fun v => ind (¬ v) 1
      simpa only [pr_ind, ite_eq_right_iff, reduceCtorEq, imp_false] using this
    simpa only [Option.ite_none_right_eq_some, Option.some.injEq, and_comm] using u1 0 (Nat.zero_le _) v (fun _ _ u => ⟨by simp, u y (by omega)⟩) a a'
  refine (av_le (g := fun ω => ind (∃ w, dat j ((col ω ·), w) = z) (F (V L.t ω))) fun ω => ?_).trans ((unif_w col _ (fun a a' => ?_) _).trans_le (mul_le_mul_of_nonneg_right (d0 j z) (av_nn fun _ => F0 _)))
  · unfold ind; split_ifs with i j; exacts [le_rfl, (j ⟨_, i⟩).elim, F0 _, le_rfl]
  obtain rfl | e := e; simpa only [pr_ind, Pi.one_apply] using u0 a a'
  have := av_law (f := fun ω => if col ω = a ∧ F (V L.t ω) ≠ 0 then some (V L.t ω) else none) (g := fun ω => if col ω = a' ∧ F (V L.t ω) ≠ 0 then some (V L.t ω) else none) none (fun v n => ?_) (·.elim 0 F)
  · have k : ∀ (p : Prop) [Decidable p] v, (if p ∧ F v ≠ 0 then some v else none).elim 0 F = ind p (F v) := fun p _ v => by unfold ind; by_cases p <;> by_cases F v = 0 <;> simp [*]
    simpa only [k] using this
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 n
  have k : ∀ (p : Prop) [Decidable p] w, (if p ∧ F w ≠ 0 then some w else none) = some v ↔ (w = v ∧ p) ∧ F v ≠ 0 := fun p _ w => by rw [Option.ite_none_right_eq_some, Option.some.injEq]; exact ⟨fun u => ⟨⟨u.2, u.1.1⟩, u.2 ▸ u.1.2⟩, fun u => ⟨⟨u.1.2, u.1.1 ▸ u.2⟩, u.1.1⟩⟩
  simp only [k]; by_cases f : F v = 0 <;> simp only [f, ne_eq, not_true, and_true, and_false, not_false_eq_true]
  cases v; exact u2 a a'
  exact u1 _ le_rfl _ (fun o i u => ⟨List.forall_mem_singleton.2 fun m => f (e _ ⟨o, i, List.mem_of_mem_take m⟩), u y (by omega)⟩) a a'
/-- Zero knowledge, classical, one format. q calls on the private tags, n adaptive attempts, each with new hidden OS bytes; c + 1 = 2 calls to the seed, b + 1 = 6 a column. p bounds the chance to guess a private point from a uniform answer (hs) or a uniform column (d0) -/
theorem zkK {A q n} (bd : CosetLeafHiding.Bd A q n) : (s.sl la L sp mp h0 dat dec S).adv A ≤ n * (2 * q + n * (c + 1 + (Fintype.card IM + (L.N + 1) * (b + 1)))) * p := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using Sl.zk (by convert okK h0 S G h N ud p0 hs d0) p0 bd
#print axioms zkK
end Vs
end TowerProofs.ReferenceVerifier

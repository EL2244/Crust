import TowerProofs.MaskPaddedLayers
/-! The mask: the padded lane (one client) and the mask theorem for plain layers. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2]
namespace Slot
variable (dK : Msg → ℕ → K) (P : Slot K) (s : Src K Cell) (x : T3 K) (nJ : ℕ) (W : T2 K) (A : Clms K)
noncomputable def kpre (c0 : Cell → Option ((Fin A.kv → K) × (Fin P.ln → K))) (c1 : Cell → Option ((Fin P.n → K) × K)) : IP Msg Cell (List K × List K × (ℕ → K) × K) :=
  chal c0 fun c => send 16 fun V => (qrounds dK (s.ch 1) (A.off 8) (dK V 0)).bind fun a => chal c1 fun k =>
  (rounds (s.ch 3) 128 (fun rs v m x => v + (List.ofFn c.2).getD rs.length 0 * ∑ j ∈ range 8, dK m j + ∑ j ∈ range 8, dK m j * x ^ (j + 1)) P.ln []
    (a.2 + k.2 * dK V 0)).bind fun r => send (16 * (A.nf + 2)) fun f => check (r.2 = A.Q (List.ofFn c.1) a.1 k.2 (dK f)) <| chal (s.ch A.gbe) fun be =>
  .ret (List.ofFn k.1, r.1, (fun p => ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * A.kt (List.ofFn c.1) a.1 m p),
    ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * dK f m + dK f (A.nf + 1))
variable [Fintype Cell] {ε : ℝ} {s}
theorem kpre_safe (hs : s.OK ε) (hA : A.OK) {c0 c1} (h0 : Draw ε ((A.kv + P.ln) / Fintype.card K) c0) (h1 : Draw ε ((P.n + 2) / Fintype.card K) c1)
    (h : ¬ (P.Rows x nJ W ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env x nJ W j) 3))) : Safe ε (fun o => o.2.1.length = P.ln ∧ o.2.2.2 ≠ P.R o.1 (P.val (P.fenv x nJ W o.2.1)) + ip P.n o.2.2.1 (P.val (P.fenv x nJ W o.2.1) 3)) (P.kpre dK s A c0 c1) := by
  set g := fun j => P.val (P.env x nJ W j)
  let Er := fun (r : List K) q => ∑ j ∈ range (2 ^ P.ln), eqT r j * P.err (g j) q
  let U := fun (r : List K) c y => ∑ j ∈ range (2 ^ P.ln), eqT r j * A.tens (A.vec P.n (g j 3) c) 8 y
  let V := fun (η r : List K) => ∑ j ∈ range (2 ^ P.ln), eqT r j * ∑ c ∈ range (2 ^ A.kv), eqT η c * rd1 P.n (g j 3) (A.vs c)
  have q0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine safe_chal h0 (fun c => ¬ ((∃ q < 2 ^ P.n, Er (List.ofFn c.2) q ≠ 0) ∨ V (List.ofFn c.1) (List.ofFn c.2) ≠
    ∑ k ∈ range (2 ^ A.kv), eqT (List.ofFn c.1) k * ip (A.off 8) (A.Tb k) (U (List.ofFn c.2) k))) ?_ fun c z V0 => ?_
  · rw [add_div]
    rcases not_and_or.mp h with h | h
    · simp only [Rows, not_forall] at h
      obtain ⟨j, hj, q, hq, h⟩ := h
      refine (pr_prod (by positivity) fun η => (pr_mono fun r e => ?_).trans (eq_nz (f := fun j => P.err (g j) q) ⟨j, hj, h⟩)).trans (le_add_of_nonneg_left (by positivity))
      by_contra n; exact e (.inl ⟨q, hq, n⟩)
    · simp only [Clms.Holds, not_forall] at h
      obtain ⟨j, hj, k, hk, h⟩ := h
      refine (pr_prod2 (by positivity) fun η n => ?_).trans (add_le_add (eq_nz (f := fun k => rd1 P.n (g j 3) (A.vs k) -
        ip (A.off 8) (A.Tb k) (A.tens (A.vec P.n (g j 3) k) 8)) ⟨k, hk, sub_ne_zero.mpr h⟩) le_rfl)
      refine (pr_mono fun r e => ?_).trans (eq_nz (f := fun j => ∑ k ∈ range (2 ^ A.kv), eqT (List.ofFn η) k * (rd1 P.n (g j 3) (A.vs k) -
        ip (A.off 8) (A.Tb k) (A.tens (A.vec P.n (g j 3) k) 8))) ⟨j, hj, n⟩)
      simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
      refine (not_not.mp (not_or.mp e).2).trans ?_
      simp only [U, ip, mul_sum]; symm
      rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  set η := List.ofFn c.1
  set r0 := List.ofFn c.2
  refine Safe.bind (φ := fun a => a.1.length = A.off 8 ∧ ((∃ q < 2 ^ P.n, Er r0 q ≠ 0) ∨ a.2 ≠ ∑ k ∈ range (2 ^ A.kv), eqT η k * (mle a.1 (A.Tb k) * mle a.1 (U r0 k)) ∨
    dK V0 0 ≠ V η r0)) ?_ fun a y => ?_
  · by_cases e : (∃ q < 2 ^ P.n, Er r0 q ≠ 0) ∨ dK V0 0 ≠ V η r0
    · exact (safe_rounds0 hs.1 _ _ _).mono fun a y => ⟨by simpa using y, e.imp_right .inr⟩
    · rw [not_or, not_not] at e
      refine (qrounds_safe dK (hs.d 1) (fun n rs => ∑ k ∈ range (2 ^ A.kv), eqT η k * ip n (folds rs (A.Tb k)) (folds rs (U r0 k)))
        (fun n rs => Deg.sum _ fun k _ => Deg.cmul _ (by simpa using ip_deg _ _ _)) (fun n rs => by simp only [folds_snoc, ip_succ n, mul_add, sum_add_distrib])
        (e.2 ▸ (not_not.mp z).resolve_left e.1)).mono fun a y => ⟨y.2, .inr (.inl (by simpa only [ip, mle, pow_zero, sum_range_one] using y.1))⟩
  refine safe_chal h1 (fun k => ∑ i ∈ range 3, k.2 ^ i * [a.2, dK V0 0, 0].getD i 0 = ∑ i ∈ range 3, k.2 ^ i * [∑ k ∈ range (2 ^ A.kv), eqT η k *
    (mle a.1 (A.Tb k) * mle a.1 (U r0 k)), V η r0, ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn k.1) q * Er r0 q].getD i 0) ?_ fun k z => ?_
  · rw [add_div]
    rcases y.2 with y | y
    · refine (pr_prod2 (by positivity) fun ν n => ?_).trans (add_le_add (eq_nz y) le_rfl)
      dsimp only; exact pow_ne ⟨2, by norm_num, Ne.symm n⟩ (by norm_num)
    · refine (pr_prod (by positivity) fun ν => ?_).trans (le_add_of_nonneg_left (by positivity))
      dsimp only; exact pow_ne (y.elim (fun y => ⟨0, by norm_num, y⟩) fun y => ⟨1, by norm_num, y⟩) (by norm_num)
  set ν := List.ofFn k.1
  let tf := fun (G : ℕ → ℕ → K) m => if m < A.nf + 1 then ip P.n (A.kt η a.1 m) (G 3) else P.R ν G
  refine (safe_rounds (hs.d 3 (a := (8 : ℕ))) (fun n rs v => n + rs.length = P.ln ∧ v ≠ eqv r0 (fun G : ℕ × ℕ → K => A.Q η a.1 k.2 (tf fun k p => G (k, p)))
    (fun m j => g j m.1 m.2) n rs) (fun n rs v m i => ?_) P.ln [] _ ⟨rfl, fun e => z ?_⟩).bind fun r w f => safe_check fun c2 => ?_
  · refine le_trans (pr_mono fun x e => ?_) (eq_step (d := 8) (h := fun x => v + r0.getD rs.length 0 * ∑ j ∈ range 8, dK m j +
      ∑ j ∈ range 8, dK m j * x ^ (j + 1)) (fun f hf => ?_) (by simp [r0]; omega) ?_ ?_ i.2)
    · by_contra n; exact e ⟨by simp; omega, n⟩
    · have d1 : ∀ m < A.nf + 1, Deg 1 fun x => tf (fun k p => f (k, p) x) m := fun m hm => by
        simp only [tf, if_pos hm]; exact Deg.sum _ fun p _ => Deg.cmul _ (hf _)
      have d2 : Deg 8 fun x => tf (fun k p => f (k, p) x) (A.nf + 1) := by simp only [tf, lt_irrefl, if_false]; exact (P.R_deg ν f hf).le (by norm_num)
      unfold Clms.Q
      refine ((Deg.sum _ fun c _ => Deg.cmul _ (Deg.cmul _ ((Deg.prod (range 8) fun i _ => ?_).le (by simp)))).add
        (Deg.cmul _ ((d1 A.nf (by omega)).le (by norm_num)))).add (Deg.cmul _ d2)
      cases e : A.fa c i with
      | none => exact Deg.const _
      | some m => exact d1 m (by have := (hA.2.2 _ _ _ e).1; omega)
    · exact (Deg.const _).add (Deg.sum _ fun j hj => Deg.cmul _ ((Deg.pow _).le (by have := mem_range.mp hj; omega)))
    · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, one_pow, mul_one]
      linear_combination (r0.getD rs.length 0 * ∑ j ∈ range 8, dK m j) * two0 (K := K)
  · simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one, one_mul, mul_zero, add_zero]
    rw [e]
    simp only [eqv, List.length_nil, List.drop_zero, folds_nil, Clms.Q, U, V, Er, mle, folds_sum, mul_sum (range (2 ^ P.ln))]
    rw [sum_comm (s := range (2 ^ A.kv)), sum_comm (s := range (2 ^ P.n)), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [tf, lt_irrefl, Nat.lt_succ_self, if_true, if_false, R_eq, Clms.kt, ip_push', mul_add, mul_sum]
    congr 1; congr 1
    · refine sum_congr rfl fun c _ => ?_
      have := A.mle_tens a.1 (A.vec P.n (g j 3) c) 8 y.1.ge
      rw [← y.1, List.take_length, mle] at this
      rw [this, prod_congr rfl (g := fun i => mle (A.chunk a.1 i) (A.vec P.n (g j 3) c i)) fun i _ => ?_]; · ring
      rw [Clms.vec]
      cases e : A.fa c i with
      | none => rfl
      | some m =>
        obtain ⟨l, rfl⟩ := hA.2.2 _ _ _ e
        simp only [Option.elim, if_pos l, if_pos (Nat.lt_succ_of_lt l), ip_push', mle_eq]; rfl
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  have w1 := w.1.2
  rw [eqv_end _ _ (by simpa [r0] using w.2), c2] at w1
  simp only [g, val_mle] at w1
  generalize hρ : P.val (P.fenv x nJ W r.1) = G at w1
  have : ∃ m < A.nf + 2, (if m = 0 then dK f (A.nf + 1) else dK f (m - 1)) ≠ if m = 0 then tf G (A.nf + 1) else tf G (m - 1) := by
    by_contra n; push Not at n
    have n1 : ∀ m < A.nf + 1, dK f m = tf G m := fun m hm => by simpa using n (m + 1) (by omega)
    refine w1 ?_
    rw [Clms.Q, Clms.Q, n1 _ (by omega), show dK f (A.nf + 1) = tf G (A.nf + 1) by simpa using n 0 (by omega)]; congr 2
    refine sum_congr rfl fun c _ => congrArg _ (congrArg _ (prod_congr rfl fun i _ => ?_))
    cases e : A.fa c i with
    | none => rfl
    | some m => exact n1 m (by have := (hA.2.2 _ _ _ e).1; omega)
  refine safe_chal (hs.d A.gbe hA.1 le_rfl) _ (pow_ne this (by exact_mod_cast Nat.succ_le_succ hA.2.1)) fun be n =>
    ⟨by simpa using w.2, fun e => n ?_⟩
  dsimp only at e
  rw [sum_range_succ', sum_range_succ' _ (A.nf + 1)]
  simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, pow_zero, one_mul]
  rw [e, hρ, add_comm]; congr 1
  · simp only [ip, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun m hm => by simp only [tf, if_pos (mem_range.mp hm), ip, mul_sum, mul_assoc]
  · simp [tf]
end Slot
section
variable {n : ℕ} (sw : ℕ → ℕ) (sp : ℕ → ℕ → ℕ) (k : ℕ) (m : ℕ → K)
/-- a product of words by leaves; (f, u) = next factor, word that re-pads the partial product -/
def pv : ℕ → List (ℕ × ℕ) → AV K n × List (AV K n)
  | i, [] => (M sw k m i, [])
  | i, [f] => (mul sw sp k m i f.1, [])
  | i, f :: l => ((pv f.2 l).1, (M sw k m f.2 + mul sw sp k m i f.1) :: (pv f.2 l).2)
def tvl (e : ℕ → ℕ → K) (t : ℕ → K) : K → ℕ → List (ℕ × ℕ) → K
  | x, _, [] => x
  | x, i, f :: l => tvl e t (x * t f.1 + e i f.1) f.2 l
theorem pv_eq (d) {t : ℕ → K} : ∀ l i, (∀ f ∈ l, pm n sw k m d f.1 = t f.1) → (∀ r ∈ (pv (n := n) sw sp k m i l).2, r.1 d = 0) →
    (pv (n := n) sw sp k m i l).1.1 d = tvl (fun i j => err n sw sp d (k + i) (k + j)) t (pm n sw k m d i) i l
  | [], _, _, _ => rfl
  | [f], _, h, _ => by rw [pv, mul_v, h f (by simp)]; rfl
  | f :: g :: l, i, h, z => by
    simp only [pv, List.forall_mem_cons, add_v, mul_v, M_v, CharTwo.add_eq_zero] at z
    rw [tvl, ← h f (by simp), ← z.1]; exact pv_eq d (g :: l) f.2 (fun a b => h a (by simp [b])) z.2
def Cov (rl : List (ℕ × ℕ × ℕ)) : ℕ → List (ℕ × ℕ) → Prop
  | i, f :: g :: l => (f.2, i, f.1) ∈ rl ∧ Cov rl f.2 (g :: l)
  | _, _ => True
theorem pv_mem {rl} : ∀ l i, Cov rl i l → ∀ r ∈ (pv (n := n) sw sp k m i l).2, r ∈ rl.map fun t => M sw k m t.1 + mul sw sp k m t.2.1 t.2.2
  | [], _, _ => by simp [pv]
  | [_], _, _ => by simp [pv]
  | f :: g :: l, _, h => List.forall_mem_cons.mpr ⟨List.mem_map_of_mem h.1, pv_mem (g :: l) f.2 h.2⟩
def ch0 (e : ℕ → ℕ → K) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | i, f :: l => e i f.1 = 0 ∧ ch0 e f.2 l
theorem tvl_prod {e t} : ∀ l (x : K) i, ch0 e i l → tvl e t x i l = x * (l.map fun f => t f.1).prod
  | [], _, _, _ => by simp [tvl]
  | f :: l, x, i, h => by rw [tvl, tvl_prod l _ _ h.2, h.1]; simp [mul_assoc]
end
/-- sw, sp = slots of pads and product leaves; sq = places of the pads in the mask row; kl, k1.. = pad numbers; fl c = factors of claim c, zc = its public factor; w1 = weight of the mask block -/
structure Mk (K Cell : Type) [Field K] (P : Slot K) (A : Clms K) where
  (ni k1 k2 k3 k4 nr : ℕ)
  fi : ℕ → ℕ × ℕ × ℕ
  (sw sq kl : ℕ → ℕ)
  sp : ℕ → ℕ → ℕ
  fl : ℕ → ℕ × List (ℕ × ℕ)
  zc : ℕ → List K → K
  w1 : List K → ℕ → K
  top : Cell → Option (Fin (ni + 13) → K)
  c0 : Cell → Option ((Fin A.kv → K) × (Fin P.ln → K))
  c1 : Cell → Option ((Fin P.n → K) × K)
  (cb cb2 : Cell → Option K)
  /-- re-pads (word, left factor, right factor) in the order of the residuals -/
  rl : List (ℕ × ℕ × ℕ)
namespace Mk
variable {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S) (dX : S → T3 K)
noncomputable def pre : IP Msg Cell ((List K × (ℕ → K) × AV K P.n) × List (AV K P.n)) :=
  chal Z.c0 fun c => send 2 fun V => (mq N.dK N.s Z.sw (Z.k1 + 1) (A.off 8) (M Z.sw Z.k1 (N.dK V) 0)).bind fun a => chal Z.c1 fun k => send 0 fun f =>
  let M' := M Z.sw Z.k2 (N.dK f); let p := fun c => pv Z.sw Z.sp Z.k2 (N.dK f) (Z.fl c).1 (Z.fl c).2
  chal (N.s.ch A.gbe) fun be => .ret ((List.ofFn k.1, fun p => ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * A.kt (List.ofFn c.1) a.1 m p, (AV.sum (A.nf + 1) fun m => be ^ (m + 1) • M' m) + M' (A.nf + 1)),
    (Z.rl.map fun t => M' t.1 + mul Z.sw Z.sp Z.k2 (N.dK f) t.2.1 t.2.2) ++ [a.2 + k.2 • M Z.sw Z.k1 (N.dK V) 0 + ((AV.sum (2 ^ A.kv) fun i => eqT (List.ofFn c.1) i • Z.zc i a.1 • (p i).1) + k.2 • M' A.nf + k.2 ^ 2 • M' (A.nf + 1))])
noncomputable def mid (x : S) : IP Msg Cell (((ℕ → K) × K) × List (AV K N.L0.nv)) :=
  chal Z.top fun t => (N.Y.mlayers N.dK N.s Z.sw Z.sp Z.ni Z.fi Z.kl 3 (List.ofFn t) (c 0)).bind fun l => (Z.pre N).bind fun a => send 8 fun u => check ((l.2 ++ a.2).length + 4 ≤ Z.nr) <| chal Z.cb fun b =>
  let r := (l.2 ++ a.2).length; let F := (AV.sum (r + 4) fun i => b ^ (i + 1) • if i < r then (l.2 ++ a.2).getD i (c 0) else (l.1 (i - r)).2) + a.1.2.2
  bindR (P.mtail N.dK N.s Z.sq (dX x) 4 a.1.1 (fun p => a.1.2.1 p + cf F.1 p) (c (F.1 0) + AV.sum (r + 4) fun i => b ^ (i + 1) • if i < r then c 0 else M Z.sq 0 (N.dK u) (i - r))) fun g =>
  mbatch N.dK N.s Z.sq N.sp N.TF Z.k3 6 (fun i => if i = 0 then g.2 else if i = 1 then c 0 else M Z.sq 0 (N.dK u) (i - 2))
    fun i => if i = 0 then ⟨i, g.1.1.U, g.1.1.w, g.1.1.pb⟩ else if i = 1 then ⟨i, 0, Z.w1 g.1.2, 0⟩ else ⟨i, (l.1 (i - 2)).1.U, (l.1 (i - 2)).1.w, 0⟩
noncomputable def V (L1 : Lv K Cell S) (Lr : List (Lv K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun D => .commit 1 <| .read 1 0 fun x => ((Z.mid N dX x).bind fun b => check (b.2.length ≤ 3) (.ret b)).andThen fun b =>
    (mopn N.dK (N.s.ch 1) Z.cb2 Z.sq Z.k4 N.L0 L1 Lr D b.1.1 b.1.2 3 fun i => (b.2.getD i (c 0)).1).bind fun o => .ret (x, o)
variable [Fintype Cell] {ε : ℝ}
structure OK (ε : ℝ) : Prop where
  ln : P.ln = 0
  cov : ∀ c, Cov Z.rl (Z.fl c).1 (Z.fl c).2
  hA : A.OK
  d : Draw ε ((A.kv + P.ln) / Fintype.card K) Z.c0 ∧ Draw ε ((P.n + 2) / Fintype.card K) Z.c1 ∧ Draw ε (Z.nr / Fintype.card K) Z.cb ∧ Draw ε ((3 : ℕ) / Fintype.card K) Z.cb2
  fl : ∀ c, ((Z.fl c).1 < A.nf ∧ ∀ f ∈ (Z.fl c).2, f.1 < A.nf) ∧ ∀ pt (f : ℕ → K), mle pt (A.Tb c) * ∏ i ∈ range 8, (A.fa c i).elim (mle (A.chunk pt i) (eqT [])) f = Z.zc c pt * (f (Z.fl c).1 * ((Z.fl c).2.map fun y => f y.1).prod)
  /-- the program has the rows of the product leaves -/
  lf : ∀ ρ, (∀ q < 2 ^ P.n, P.err (P.val ρ) q = 0) → (∀ l, err P.n Z.sw Z.sp (P.val ρ 3) (Z.kl l + 2 * (Z.ni + 13) + 0) (Z.kl l + 2 * (Z.ni + 13) + 1) = 0) ∧
    ∀ c, ch0 (fun i j => err P.n Z.sw Z.sp (P.val ρ 3) (Z.k2 + i) (Z.k2 + j)) (Z.fl c).1 (Z.fl c).2
  /-- the plain-layer bound for the clear layers -/
  lay : ∀ W, ¬ N.Y.Rows N.nJ W 3 → Safe ε (fun c => ∃ j ≤ 3, (c j).False N.nJ W) (chal Z.top fun t => N.Y.players (Msg := ℕ → K) id N.s Z.ni Z.fi 3 (List.ofFn t) 0)
variable {Z N} (h : Z.OK N ε) (hs : N.s.OK ε)
include h hs
theorem pre_safe {x W} (n : ¬ (P.Rows x N.nJ W ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env x N.nJ W j) 3))) : let G := P.val (P.env x N.nJ W 0)
    Safe ε (fun a => (∀ r ∈ a.2, r.1 (G 3) = 0) → a.1.2.2.1 (G 3) ≠ P.R a.1.1 G + ip P.n a.1.2.1 (G 3)) (Z.pre N) := by
  intro G
  have mem : ∀ {m} {r0 : AV K P.n} {d}, (∀ r ∈ (Z.rl.map fun t => M Z.sw Z.k2 m t.1 + mul Z.sw Z.sp Z.k2 m t.2.1 t.2.2) ++ [r0], r.1 d = 0) → ∀ i ∈ range (2 ^ A.kv),
      ∀ r ∈ (pv (n := P.n) Z.sw Z.sp Z.k2 m (Z.fl i).1 (Z.fl i).2).2, r.1 d = 0 := fun z i _ r y => z r (List.mem_append_left _ (pv_mem _ _ _ _ _ _ (h.cov i) r y))
  by_cases rw : ∀ q < 2 ^ P.n, P.err G q = 0
  · have k := P.kpre_safe (Msg := ℕ → K) id x N.nJ W A hs h.hA h.d.1 h.d.2.1 n
    have l := h.ln; have lf := (h.lf _ rw).2
    refine (show SimR (G 3) (fun a b => b = (a.1, [], a.2.1, a.2.2.1 (G 3))) (Z.pre N) _ from ?_) _ _ hs.1 k |>.mono fun a y z => by obtain ⟨_, rfl, y⟩ := y z; exact y.2
    unfold pre Slot.kpre
    refine r_chal fun c => r_send (fun m => pm P.n Z.sw Z.k1 (N.dK m) (G 3)) fun V => r_mq (v := M Z.sw Z.k1 (N.dK V) 0) fun a => r_chal fun k => ?_
    generalize List.ofFn c.2 = c2, List.ofFn c.1 = c1; rw [l]
    refine r_send (fun m => pm P.n Z.sw Z.k2 (N.dK m) (G 3)) fun f ε φ e y => ?_
    unfold check at y; split_ifs at y with q
    · refine le_trans (Nat.cast_le.mpr (card_le_card fun t ht => ?_)) (y 0) |> fun z _ => z
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      cases o : N.s.ch A.gbe t <;> simp only [o] at ht ⊢
      exacts [ht, fun z => ht fun _ => ⟨_, rfl, z⟩]
    · refine safe_chal0 e fun be z => absurd ((CharTwo.add_eq_zero.mp (z _ (List.mem_append_right _ List.mem_cons_self))).trans ?_) q
      simp only [add_v, sum_v, smul_v, M_v, Clms.Q, id]
      refine congrArg (· + _ + _) (sum_congr rfl fun i m => ?_)
      rw [(h.fl i).2, pv_eq _ _ _ _ _ _ _ (fun _ _ => rfl) (mem z i m), tvl_prod _ _ _ (lf i)]
  push Not at rw
  refine safe_chal0 hs.1 fun c V => (safe_true hs.1 _ fun _ => trivial).bind fun a _ => ?_
  let t := fun m => ip P.n (A.kt (List.ofFn c.1) a.1 m) (G 3)
  refine safe_chal h.d.2.1 (fun k => ∑ i ∈ range 3, k.2 ^ i * [a.2.1 (G 3), pm P.n Z.sw Z.k1 (N.dK V) (G 3) 0, 0].getD i 0 = ∑ i ∈ range 3, k.2 ^ i * [∑ i ∈ range (2 ^ A.kv), eqT (List.ofFn c.1) i *
    (Z.zc i a.1 * tvl (fun i j => err P.n Z.sw Z.sp (G 3) (Z.k2 + i) (Z.k2 + j)) t (t (Z.fl i).1) (Z.fl i).1 (Z.fl i).2), t A.nf, ∑ q ∈ range (2 ^ P.n), eqT (List.ofFn k.1) q * P.err G q].getD i 0) ?_ fun k z f => ?_
  · rw [add_div]
    refine (pr_prod2 (by positivity) fun ν n => ?_).trans (add_le_add (eq_nz rw) le_rfl)
    dsimp only; exact pow_ne ⟨2, by norm_num, Ne.symm n⟩ (by norm_num)
  by_cases e : pm P.n Z.sw Z.k2 (N.dK f) (G 3) (A.nf + 1) ≠ P.R (List.ofFn k.1) G ∨ ∃ m < A.nf + 1, pm P.n Z.sw Z.k2 (N.dK f) (G 3) m - t m ≠ 0
  · refine safe_chal (hs.d A.gbe h.hA.1 le_rfl) _ ((comb_pr e).trans (by gcongr; exact_mod_cast h.hA.2.1)) fun be n _ y => n ?_
    simp only [add_v, sum_v, smul_v, M_v, ip, sum_mul] at y
    rw [sum_comm] at y; simp only [mul_sub, sum_sub_distrib, t, ip, mul_sum, ← mul_assoc]; linear_combination y
  · push Not at e; simp only [sub_eq_zero] at e
    refine safe_chal0 hs.1 fun be y => absurd ?_ z
    have := CharTwo.add_eq_zero.mp (y _ (List.mem_append_right _ List.mem_cons_self))
    simp only [add_v, sum_v, smul_v, M_v, e.1, e.2 _ (Nat.lt_succ_self _), Slot.R_eq] at this
    rw [sum_congr rfl fun i m => by rw [pv_eq _ _ _ _ _ _ _ (fun y b => e.2 _ (by have := (h.fl i).1.2 y b; omega)) (mem y i m), e.2 _ (by have := (h.fl i).1.1; omega)]] at this
    simpa only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one, one_mul, mul_zero, add_zero] using this
theorem mid_safe (o : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, N.TF c * N.cd a c) {f p : ℕ → K} (hf : ∀ i, f i ^ 2 ^ 32 = f i) {x}
    (n : ¬ (N.Y.Rows N.nJ (N.bits f) 3 ∧ P.Rows (dX x) N.nJ (N.bits f) ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX x) N.nJ (N.bits f) j) 3))) :
    Safe ε (fun b => (∀ r ∈ b.2, r.1 p = 0) → b.1.2 ≠ ip (6 + N.nJ) b.1.1 f) (Z.mid N dX x) := by
  let G := P.val (P.env (dX x) N.nJ (N.bits f) 0)
  let K1 := P.Rows (dX x) N.nJ (N.bits f) ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX x) N.nJ (N.bits f) j) 3)
  have cb : ∀ {C A B : Type} (π : Cell → Option C) (k : C → IP Msg Cell A) (f : A → IP Msg Cell B), (chal π fun c => (k c).bind f) = (chal π k).bind f := fun π k f => by
    simp only [chal, IP.bind]; congr; funext _; congr; funext y; cases π y <;> rfl
  rw [mid, cb]
  refine Safe.bind (φ := fun l => K1 → (∀ r ∈ l.2, r.1 (G 3) = 0) → ∃ j ≤ 3, Claim.False N.nJ (N.bits f) ⟨(l.1 j).2.1 (G 3), (l.1 j).1.U, (l.1 j).1.w⟩) ?_ fun l y =>
    Safe.bind (φ := fun a => ¬ K1 → (∀ r ∈ a.2, r.1 (G 3) = 0) → a.1.2.2.1 (G 3) ≠ P.R a.1.1 G + ip P.n a.1.2.1 (G 3)) ?_ fun a z u => safe_check fun nr => ?_
  · by_cases k : K1
    · exact (r_chal (fun t => mlayers_sim (h.lf _ (k.1 0 (by positivity))).1 3 _ (c 0)) _ _ hs.1 (h.lay _ fun a => n ⟨a, k⟩)).mono fun a y _ z => by
        obtain ⟨b, e, j, l, y⟩ := y z; exact ⟨j, l, e j ▸ y⟩
    · exact safe_true hs.1 _ fun _ a => absurd a k
  · by_cases k : K1
    · exact safe_true hs.1 _ fun _ a => absurd k a
    · exact (pre_safe h hs k).mono fun _ a _ => a
  generalize hr : l.2 ++ a.2 = rs at nr ⊢
  have bt := fun CL (Q : ℕ → Pair K) q => batch_safe (Msg := ℕ → K) id N.sp _ hs o.1 (nc := 6) (np := 6) (nJ := N.nJ) (CL := CL) (P := Q) (by norm_num) (by norm_num) q
    (B := fun J g c => N.cd (f (g + 64 * J)) c) (fun _ _ _ => o.2.1 _ _) (f := f) (fun i => by rw [Nat.mod_add_div]; exact o.2.2 _ (hf i))
  by_cases e : a.1.2.2.1 (G 3) ≠ P.R a.1.1 G + ip P.n a.1.2.1 (G 3) ∨ ∃ i < rs.length + 4, (if i < rs.length then rs.getD i (c 0) else (l.1 (i - rs.length)).2).1 (G 3) +
      (if i < rs.length then c 0 else M Z.sq 0 (N.dK u) (i - rs.length) : AV K N.L0.nv).1 p ≠ 0
  · refine safe_chal h.d.2.2.1 _ ((comb_pr e).trans (by gcongr)) fun b n => (mtail_sim (d := p) P _ _ _ _ _ _ _ hs.1 (P.tail_safe id _ N.nJ (N.bits f) hs h.ln.symm fun q => n ?_)).bind fun g w => ?_
    · generalize hF : (AV.sum (rs.length + 4) fun i => b ^ (i + 1) • if i < rs.length then rs.getD i (c 0) else (l.1 (i - rs.length)).2) + a.1.2.2 = F at q
      have f1 := F.2 (G 3); have f2 := congrArg (·.1 (G 3)) hF
      replace q : _ = P.R a.1.1 G + ip P.n (fun p => a.1.2.1 p + cf F.1 p) (G 3) := q
      simp only [add_v, sum_v, smul_v, c_v, ip, add_mul, mul_add, sum_add_distrib] at q f1 f2 ⊢
      linear_combination q + f1 + f2 + (∑ i ∈ range (2 ^ P.n), cf F.1 i * G 3 i) * two0 (K := K)
    · by_cases t : ∀ r ∈ g.2, r.1 p = 0
      · obtain ⟨_, rfl, w⟩ := w t
        exact (mbatch_sim (d := p) _ _ _ _ _ _ _ _ hs.1 (bt _ _ (fun k l => by split_ifs <;> exact l) ⟨0, by norm_num, by simp only [apply_ite Pair.c, ite_self, filter_eq']; simp; exact w⟩)).bind
          fun _ y z => by obtain ⟨_, rfl, y⟩ := y fun r m => z r (List.mem_append_right _ m); exact y
      · exact (safe_true hs.1 _ fun _ => trivial).bind fun _ _ z => absurd (fun r m => z r (List.mem_append_left _ m)) t
  push Not at e
  have zr : ∀ r ∈ rs, r.1 (G 3) = 0 := fun r m => by
    obtain ⟨i, k, rfl⟩ := List.getElem_of_mem m; simpa [k] using e.2 i (by omega)
  obtain ⟨j, hj, w⟩ := y (by_contra fun k => z k (fun r m => zr r (hr ▸ List.mem_append_right _ m)) e.1) fun r m => zr r (hr ▸ List.mem_append_left _ m)
  have := e.2 (rs.length + j) (by omega)
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left, CharTwo.add_eq_zero] at this
  exact safe_chal0 hs.1 fun b => (safe_true hs.1 _ fun _ => trivial).bind fun g _ => (mbatch_sim (d := p) _ _ _ _ _ _ _ _ hs.1 (bt _ _ (fun k l => by split_ifs <;> exact l) ⟨j + 2, by omega, by
    simp only [apply_ite Pair.c, ite_self, filter_eq']; rw [this] at w; simp [show j + 2 < 6 by omega]; exact w⟩)).bind fun _ y z => by obtain ⟨_, rfl, y⟩ := y fun r m => z r (List.mem_append_right _ m); exact y
/-- Plain layers, one client: the lower rows of the extracted array satisfy the node's relation -/
theorem sound (o : Indep N.TF ∧ (∀ a c, Bit (N.cd a c)) ∧ ∀ a, a ^ 2 ^ 32 = a → a = ∑ c ∈ range 32, N.TF c * N.cd a c) {θ} (l : N.L0.OK ε θ) (R8 : N.L0.R = 8 ∧ 7 + N.L0.nv = 6 + N.nJ)
    (hf : Draw ε ((N.L0.c.n / (N.L0.d + 1) + N.L0.D + 2) / Fintype.card K + ∑ h ∈ range N.L0.R, θ h + 2 / Fintype.card K) N.L0.fch) (gen : ∀ x I, N.L0.c.gen x I ^ 2 ^ 32 = N.L0.c.gen x I)
    (dec : ∀ t, ∀ ρ < 128, N.L0.dec t (ρ + 128) = N.L0.dec t 128 ∧ N.L0.dec t ρ ^ 2 ^ 32 = N.L0.dec t ρ) {L1 Lr} (ch : Chain ε N.L0 (L1 :: Lr)) :
    IOP.Safe ε (fun T o => let W := N.bits (lo (ext T o.2.2 (L1 :: Lr) N.L0 0 2 o.2.1)); (T[1]?.bind fun t => t 0) = some o.1 ∧
      N.Y.Rows N.nJ W 3 ∧ P.Rows (dX o.1) N.nJ W ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX o.1) N.nJ W j) 3)) (Z.V N dX L1 Lr) [] := by
  refine Lv.com_safe _ l fun u D f hp t x e => ?_
  let Rel := N.Y.Rows N.nJ (N.bits (lo f)) 3 ∧ P.Rows (dX x) N.nJ (N.bits (lo f)) ∧ ∀ j < 2 ^ P.ln, A.Holds P.n (P.val (P.env (dX x) N.nJ (N.bits (lo f)) j) 3)
  refine Safe.andThen (φ := fun b => b.2.length ≤ 3 ∧ ((∀ i, lo f i ^ 2 ^ 32 = lo f i) → ¬ Rel → (∀ r ∈ b.2, r.1 (up f) = 0) → b.1.2 ≠ ip (6 + N.nJ) b.1.1 (lo f)))
    (Safe.bind ?_ fun _ y => safe_check fun z => ⟨z, y⟩) fun b z => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a p y => ?_)
      (mopn_safe N.dK l hs.1 R8.1 hf (hs.d 1) h.d.2.2.2 (fun t ρ k => (dec t ρ k).1) ch (T := [] ++ [u] ++ [t]) rfl hp fun i => (b.2.getD i (c 0)).2))
  · by_cases c : (∀ i, lo f i ^ 2 ^ 32 = lo f i) ∧ ¬ Rel
    · exact (mid_safe dX h hs o c.1 c.2).mono fun _ a _ _ => a
    · exact safe_true hs.1 _ fun _ a b => absurd ⟨a, b⟩ c
  obtain ⟨_, rfl⟩ := p
  refine ⟨e, ?_⟩
  rw [show ext _ a.2 (L1 :: Lr) N.L0 0 2 a.1 = f from y.2.1]
  refine by_contra fun n => z.2 (fun i => by_contra fun w => ?_) n (fun r m => ?_) (R8.2 ▸ y.1.1)
  · have s := hp.sup l; have k := y.2.2; rw [R8.1] at s k
    have ik : i / 128 < N.L0.c.k := by_contra fun q => w (by rw [lo, s _ (by omega)]; exact zero_pow (by positivity))
    refine absurd (l.dist (fun j => f (i % 128 + 256 * j) ^ 2 ^ 32 - f (i % 128 + 256 * j)) ⟨_, ik, sub_ne_zero.mpr w⟩) (not_lt.mpr (k.trans (card_le_card fun y m => mem_filter.mpr ⟨mem_univ _, ?_⟩)))
    obtain ⟨_, e, q⟩ := N.L0.c.mem_ag.mp m
    obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp e
    have := (dec t (i % 128) (by omega)).2
    rw [← q _ (by omega)] at this
    simpa only [Code.col, Code.enc, sub_mul, sum_sub_distrib, sub_eq_zero, fr_sum, mul_pow, gen, show 2 ^ 8 = 256 by norm_num] using this
  · obtain ⟨i, k, rfl⟩ := List.getElem_of_mem m; simpa [k] using y.1.2 i (by have := z.1; omega)
end Mk
#print axioms Mk.sound
end TowerProofs

import TowerProofs.NlLeafFront
import TowerProofs.SuccinctForms
/-! NL: ring switch, masks, and soundness at IOP level. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {F K Sd Q Msg Cell S : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [CharP K 2] [Fintype Sd] [Fintype Q]
theorem dot_push {ι : Type} (I : Finset ι) (co : ι → K) (pl n) (d : ℕ → K) : dot n (push I co pl) d = ∑ x ∈ I, co x * (pl x).elim 0 (trunc n d) := by
  simp only [dot, push, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  cases pl x <;> simp [trunc]
theorem moore16 {b : ℕ → K} (h : Function.Injective fun T : Finset (Fin 16) => ∑ i ∈ T, b i) {e : ℕ → K} (n : ∃ c < 16, e c ≠ 0) : ∃ j < 16, ∑ c ∈ range 16, b c * e c ^ 2 ^ j ≠ 0 := by
  by_contra x; push Not at x
  obtain ⟨c, hc, n⟩ := n
  choose γ hγ using fun (j i : Fin 16) => (Finite.surjective_of_injective (LeafProofGame.frob_inj (F := K) j)) (b i)
  refine n (congrFun (LeafProofGame.moore_inj 15 (fun i => b i) h γ hγ (fun i => e i) fun j => ?_) ⟨c, hc⟩)
  apply LeafProofGame.frob_inj (j : ℕ)
  have := x j j.2
  rw [← Fin.sum_univ_eq_sum_range (fun c => b c * e c ^ 2 ^ (j : ℕ))] at this
  simp only at hγ
  simp only [fr_sum, mul_pow, hγ, this]; exact (zero_pow (by positivity)).symm
namespace NL
local notation "ι" => algebraMap F K
variable (N : NL F K Cell) (dK : Msg → ℕ → K) (px : ℕ → K) (w : ℕ)
noncomputable def co (a b : List (ℕ × K)) (x : K) (i : ℕ) : K := push (range (2 ^ N.cb) ×ˢ range N.RD.prod) (fun y => wt N.R.L b y.1 * wt N.R.L a y.2) (fun y => N.ro y.1 y.2) i +
  x * push (range 8) N.xj (fun j => some (N.rp j)) i + x ^ 2 * push (range 8) N.xj (fun j => some (N.rm j)) i
noncomputable def back (r : List K) (U : T2 K) (v : K) (l : List K) : IP Msg Cell ((ℕ → K) × (ℕ → K) × K) :=
  (rr dK N.ch N.R 2 N.RD v l).bind fun a => send 32 fun s => chal N.cs fun z => let sg := fun j => z.1 (.ofNat 4 j) * z.2 (.ofNat 4 (j / 4))
  (rr dK N.ch N.R 2 N.RD (a.2.1 + ∑ c ∈ range 16, dot N.RD.prod (wt N.R.P a.1) (U · c) * dK s c + ∑ j ∈ range 16, sg j * ∑ c ∈ range 16, N.bs c * dK s c ^ 2 ^ j) a.2.2).bind fun b =>
  (rr dK N.ch N.R 2 N.MU b.2.1 b.2.2).bind fun c => send 6 fun e => chal (N.ch 3) fun x =>
  .ret (N.co b.1 c.1 x, fun k => push (range c.2.2.length) (c.2.2.getD · 0) (fun i => some (N.pc i)) k + x * push (range (2 ^ (N.NI - N.cb)))
    (fun k => ∑ j ∈ range 16, dot N.MU.prod (wt N.R.P c.1) (fun u => dot N.RD.prod (wt N.R.P b.1) (fun y => sg j * wt N.R.L a.1 y ^ 2 ^ j) * eqT (r.take N.cb) u ^ 2 ^ j) *
      eqT (r.drop N.cb) k ^ 2 ^ j) (fun k => some (N.off + k)) k, dK e 0 + x * c.2.1 + x ^ 2 * dK e 1 + x ^ 3 * dK e 2)
noncomputable def front : IP Msg Cell ((ℕ → K) × (ℕ → K) × K) := (N.layers dK px).bind fun o => N.back dK o.1 o.2.1 o.2.2.1 o.2.2.2
def sy (e : ℕ → F) (u y : ℕ) : F := (N.ro u y).elim 0 (trunc w e)
def cell (r : ℕ → ℕ) (e : ℕ → F) : K := ∑ j ∈ range 8, N.xj j * ι (trunc w e (r j))
/-- symbol row y of instance I, and its bits, in the rows f -/
def sym (f : ℕ → ℕ → F) (I y : ℕ) : F := trunc N.kd (fun c => N.sy w (f · c) (I % 2 ^ N.cb) y) (N.off + I / 2 ^ N.cb)
def bits (f : ℕ → ℕ → F) : T3 K := fun I y c => N.cd (N.sym w f I y) c
theorem co_sum (a b x) (e : ℕ → F) : ∑ i : Fin w, N.co a b x i * ι (e i) =
    dot (2 ^ N.cb) (wt N.R.L b) (fun u => dot N.RD.prod (wt N.R.L a) fun y => ι (N.sy w e u y)) + x * N.cell w N.rp e + x ^ 2 * N.cell w N.rm e := by
  have t : ∀ i, trunc w (fun i => ι (e i)) i = ι (trunc w e i) := fun i => by unfold trunc; split_ifs <;> simp
  have := fun {κ : Type} (I : Finset κ) c p => dot_push I c p w fun i => ι (e i)
  rw [Fin.sum_univ_eq_sum_range fun i => N.co a b x i * ι (e i)]
  simp only [dot] at this
  simp only [co, add_mul, sum_add_distrib, mul_assoc x, mul_assoc (x ^ 2), ← mul_sum, this, cell, Option.elim_some, t, sum_product, dot, mul_assoc, sy]
  congr 2
  exact sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun y _ => by cases N.ro u y <;> simp [t])
variable [Fintype Cell] {ε : ℝ} {N} (h : N.OK ε)
include h
theorem rad {l} (s : l = N.RD ∨ l = N.MU) : ∀ m ∈ l, N.R.OK m ∧ Draw ε (((1 + 1) * (m - 1) : ℕ) / Fintype.card K) (N.ch ((1 + 1) * (m - 1))) := fun m i =>
  have := h.R m (by rcases s with rfl | rfl <;> simp [i]); ⟨this.1, h.ch _ (by omega)⟩
theorem back_nz {r U v l} (cov : ∀ i < w, (∃ u < 2 ^ N.cb, ∃ y < N.RD.prod, N.ro u y = some i) ∨ ∃ j < 8, N.rp j = i ∨ N.rm j = i) (e : ℕ → F) (n : ∃ i < w, e i ≠ 0) :
    Safe ε (fun a => ∑ i : Fin w, a.1 i * ι (e i) ≠ 0) (N.back dK r U v l) := by
  obtain ⟨i, hi, n⟩ := n
  let B := N.cell w N.rp e ≠ 0 ∨ N.cell w N.rm e ≠ 0
  refine (safe_true h.e0 _ fun _ => trivial).bind fun a _ s => safe_chal0 h.e0 fun z => Safe.bind
    (φ := fun b => (∃ u < N.MU.prod, (dot N.RD.prod (wt N.R.L b.1) fun y => ι (N.sy w e u y)) ≠ 0) ∨ B) ?_ fun b x => Safe.bind
    (φ := fun c => dot N.MU.prod (wt N.R.L c.1) (fun u => dot N.RD.prod (wt N.R.L b.1) fun y => ι (N.sy w e u y)) ≠ 0 ∨ B)
    (x.elim (fun x => (rr_nz dK _ (rad h (.inr rfl)) _ _ _ x).mono fun _ => .inl) fun x => safe_true h.e0 _ fun _ => .inr x) fun c y m =>
    safe_chal (h.ch 3 (by norm_num)) _ (le_trans (pr_mono fun x e => ?_) (pow_pr 3 ([dot N.MU.prod (wt N.R.L c.1) fun u => dot N.RD.prod (wt N.R.L b.1) fun y => ι (N.sy w e u y), N.cell w N.rp e, N.cell w N.rm e].getD · 0)
      (y.elim (fun y => ⟨0, by norm_num, y⟩) fun y => y.elim (fun y => ⟨1, by norm_num, y⟩) fun y => ⟨2, by norm_num, y⟩))) fun x n => n
  · rcases cov i hi with ⟨u, a, y, b, c⟩ | ⟨j, a, c⟩
    · exact (rr_nz dK _ (rad h (.inl rfl)) (fun y => ι (N.sy w e u y)) _ _ ⟨y, b, by simpa [sy, c, trunc, hi] using n⟩).mono fun _ z => .inl ⟨u, h.ni.2.2 ▸ a, z⟩
    · exact safe_true h.e0 _ fun _ => .inr (c.imp (fun c z => n (by simpa [c, trunc, hi] using h.xj (fun j => trunc w e (N.rp j)) z j a))
        fun c z => n (by simpa [c, trunc, hi] using h.xj (fun j => trunc w e (N.rm j)) z j a))
  · rw [co_sum, ← h.ni.2.2] at e; simpa [sum_range_succ] using e
theorem back_safe (f : ℕ → ℕ → F) {r U v l} (hr : r.length = N.NI)
    (n : v ≠ pdot l (fun i => trunc N.kd (fun c => N.cell w N.rp (f · c)) (N.pc i)) + N.ws U fun y c => mle r (N.bits w f · y c)) :
    Safe ε (fun a => a.2.2 ≠ dot N.kd a.2.1 fun c => ∑ i : Fin w, a.1 i * ι (f i c)) (N.back dK r U v l) := by
  generalize hp : (fun i => trunc N.kd (fun c => N.cell w N.rp (f · c)) (N.pc i)) = pd at n
  have rs := fun ms o u t v l => rr_safe dK (ε := ε) (ch := N.ch) (R := N.R) (range 16) (d := 1) (fun k f => f k) (fun n k f a => by simpa using a k) pd 0 ms o u t v l
  simp only [add_zero] at rs
  refine (rs _ (rad h (.inl rfl)) (fun c y => U y c) (fun c y => mle r (N.bits w f · y c)) v l (by simpa only [ws, sum_product] using n)).bind fun a x s => ?_
  generalize ht : (fun c => dot N.RD.prod (wt N.R.L a.1) fun y => mle r (N.bits w f · y c)) = t
  simp only [fun c => congrFun ht c] at x
  refine safe_chal h.cs _ (sig_pr (d := a.2.1 + ∑ c ∈ range 16, dot N.RD.prod (wt N.R.P a.1) (U · c) * dK s c - pdot a.2.2 pd) (D := fun j => ∑ c ∈ range 16, N.bs c * (dK s c - t c) ^ 2 ^ j) ?_)
    fun z n => (rs _ (rad h (.inl rfl)) (fun j y => z.1 (.ofNat 4 j) * z.2 (.ofNat 4 (j / 4)) * wt N.R.L a.1 y ^ 2 ^ j)
      (fun j y => ∑ I ∈ range (2 ^ N.NI), eqT r I ^ 2 ^ j * ι (N.sym w f I y)) _ _ fun e => n ?_).bind fun b x => ?_
  · by_cases e : ∃ c < 16, dK s c - t c ≠ 0
    · exact .inr (moore16 h.bs e)
    · push Not at e
      refine .inl fun z => x ?_
      rw [sum_congr rfl fun c m => by rw [sub_eq_zero.mp (e c (mem_range.mp m))]] at z
      linear_combination z - (∑ c ∈ range 16, dot N.RD.prod (wt N.R.P a.1) (U · c) * t c) * two0 (K := K)
  · have : ∀ j, ∑ c ∈ range 16, N.bs c * t c ^ 2 ^ j = ∑ y ∈ range N.RD.prod, wt N.R.L a.1 y ^ 2 ^ j * ∑ I ∈ range (2 ^ N.NI), eqT r I ^ 2 ^ j * ι (N.sym w f I y) := fun j => by
      simp only [← ht, dot, mle_eq, ip, hr, fr_sum, mul_pow, bits, (h.cd.1 _ _).pow, h.cd.2, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [sum_comm (s := range N.RD.prod)] at e
    simp only [sub_pow_char_pow, mul_sub, sum_sub_distrib, this, mul_sum (range N.RD.prod), ← mul_assoc]
    linear_combination e
  generalize hg : (fun j => dot N.RD.prod (wt N.R.P b.1) fun y => z.1 (.ofNat 4 j) * z.2 (.ofNat 4 (j / 4)) * wt N.R.L a.1 y ^ 2 ^ j) = g
  simp only [fun j => congrFun hg j] at x ⊢
  refine (rs _ (rad h (.inr rfl)) (fun j u => g j * eqT (r.take N.cb) u ^ 2 ^ j) (fun j u => ∑ k ∈ range (2 ^ (N.NI - N.cb)), eqT (r.drop N.cb) k ^ 2 ^ j *
    dot N.RD.prod (wt N.R.L b.1) fun y => ι (N.sym w f (u + 2 ^ N.cb * k) y)) _ _ fun e => x (e.trans (congrArg _ ?_))).bind fun c y m => ?_
  · rw [sum_comm, h.ni.2.2]; refine sum_congr rfl fun j _ => ?_
    simp only [mul_assoc, ← mul_sum]; congr 1
    simp only [dot, mul_sum]
    rw [sum_comm (s := range N.RD.prod), show 2 ^ N.NI = 2 ^ N.cb * 2 ^ (N.NI - N.cb) by rw [← pow_add, Nat.add_sub_cancel' h.ni.1], sum_split, sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun u m => sum_congr rfl fun y _ => ?_
    have := eqT_add (r.take N.cb) (r.drop N.cb) (by have := h.ni.1; simp; omega) (mem_range.mp m) k
    rw [List.take_append_drop] at this; rw [this]; ring
  generalize hL : push (range c.2.2.length) (c.2.2.getD · 0) (fun i => some (N.pc i)) = L, hA : push (K := K) (range (2 ^ (N.NI - N.cb))) _ (fun k => some (N.off + k)) = A
  let G := fun k => dot (2 ^ N.cb) (wt N.R.L c.1) fun u => dot N.RD.prod (wt N.R.L b.1) fun y => ι (N.sy w (f · k) u y)
  let P := fun k => N.cell w N.rp (f · k)
  let M := fun k => N.cell w N.rm (f · k)
  refine safe_chal (h.ch 3 (by norm_num)) _ (pow_ne (n := 4) (a := ([dK m 0, c.2.1, dK m 1, dK m 2].getD · 0))
    (b := ([dot N.kd L G, dot N.kd L P + dot N.kd A G, dot N.kd L M + dot N.kd A P, dot N.kd A M].getD · 0)) ⟨1, by norm_num, fun e => y (Eq.trans e ?_)⟩ (by norm_num)) fun x n e => n ?_
  · simp only [List.getD_cons_succ, List.getD_cons_zero, ← hL, ← hA, dot_push, Option.elim_some, sum_mul]
    refine congrArg₂ _ (hp ▸ rfl) (sum_comm.trans (sum_congr rfl fun j _ => ?_))
    simp only [mul_assoc, ← mul_sum]; congr 1
    rw [dot, h.ni.2.2]; simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun u m => by
      have m := mem_range.mp m
      simp only [sym, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt m, zero_add, mul_left_comm (wt _ _ _)]; rfl]
    unfold trunc; split_ifs <;> simp [G, dot, mul_sum]
  · simp only [fun k => co_sum N w b.1 c.1 x (f · k)] at e
    simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one, one_mul, zero_add]
    refine e.trans ?_
    rw [dot, dot, dot, dot, dot, dot, dot]
    simp only [mul_sum (range N.kd), ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [G, P, M]; ring
/-- soundness of the NL leaf at IOP level -/
theorem sound {P : SP F K Sd Q Msg Cell S} (hP : P.OK ε) (kd : N.kd = 16 * P.H)
    (cov : ∀ i < P.w, (∃ u < 2 ^ N.cb, ∃ y < N.RD.prod, N.ro u y = some i) ∨ ∃ j < 8, N.rp j = i ∨ N.rm j = i) :
    IOP.Safe ε (fun T o => N.Rel (N.bits P.w (P.ex T o)) px) (P.V (N.front dK px)) [] :=
  SP.sound hP (Rel := fun f => N.Rel (N.bits P.w f) px) (fun f n => (layers_safe dK _ px h n).bind fun _ x => kd ▸ back_safe dK P.w h f x.1 x.2)
    fun e n => (safe_true h.e0 _ fun _ => trivial).bind fun _ _ => back_nz dK P.w h cov e n
end NL
#print axioms NL.sound
end TowerProofs

import WordProgramProof.RoundSoundness
import WordProgramProof.Commitment
import WordProgramProof.LinearRows
/-! The word-program proof without tie, join or shared appendix, as a front of the commitment. Bits of a symbol are defined as traces. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open IP
variable {K Msg Cell : Type} [Field K]
/-- x^(2^-k) -/
def fi (k : ℕ) (x : K) : K := x ^ 2 ^ (128 - k)
def ten : List K → ℕ → K
  | [], _ => 1
  | t :: l, b => (if b % 2 = 0 then t + 1 else 1) * ten l (b / 2)
/-- bit I of the symbol x -/
def bitT (τ : List K) (x : K) (I : ℕ) : K := ∑ k ∈ range 128, fi k (ten τ I * x)
def ck (τ r : List K) (k : ℕ) : K := (List.zipWith (fun r t => 1 + fi k t * (1 + r)) r τ).prod
/-- program, public words; w data rows of m symbols from coefficient H on; xp l = X^l; ch g = a coin for 2^g roots -/
structure Fr (K Msg Cell : Type) where
  P : Prog
  u : ℕ → W
  (w m H LR : ℕ)
  xp : ℕ → K
  tau6 : K
  τ : List K
  dK : Msg → ℕ → K
  ch : ℕ → Cell → Option K
  cta : Cell → Option (Fin 8 → K)
structure Co (K : Type) where
  (ta rho s r sg u : List K)
  (ab bb th be : K)
namespace Fr
variable (F : Fr K Msg Cell) (c : Co K)
def ta (t : Fin 8 → K) : List K := (List.ofFn t).take 6 ++ F.tau6 :: (List.ofFn t).drop 6
def gW (s : List K) (th : K) (a l : ℕ) : K := if a = 0 then th * eqT s l * F.xp l else if a = 1 then th ^ 2 * eqT s l else s.prod * F.xp l
def mu (j : ℕ) : K := mle c.r (F.P.lamK (eqT c.rho) (F.gW c.s c.th) j)
/-- weights of the pads -/
def y : List K := List.replicate (1 + 2 * F.LR) 0 ++ (((ew c.ta c.rho).map (c.s.prod * ·) ++ pw c.s).map (c.r.prod * ·) ++ (pw c.r ++
  ([c.bb + c.th, c.ab + c.th ^ 2, 1].map (c.r.prod * ·) ++ (List.replicate 7 1 ++ c.sg))))
def NS : ℕ := (F.w + 1) * F.m
def A (j : ℕ) : K := (if j < F.P.NW / 2 then ∑ k ∈ range 128, cs c.sg k (ck F.τ c.r k) * F.mu c j ^ 2 ^ k else 0) + (F.y c).getD (F.NS - 1 - j) 0
def a (x : ℕ) : K := ∑ i ∈ range F.w, eqT c.u i * F.A c (i * F.m + x)
def e (x : ℕ) : K := c.u.prod * (F.y c).getD (F.m - 1 - x) 0 + (0 :: pw c.u).getD (F.m - 1 - x) 0
def co (i : ℕ) : K := if i < F.w then c.be * eqT c.u i else if i = F.w then c.be ^ 2 else 1
def out (S : K) (n : ℕ → K) : Cl K := (F.co c, fun x => if F.H ≤ x then c.be * F.a c (x - F.H) + F.e c (x - F.H) else 0, n 0 + c.be * n 1 + c.be ^ 2 * S + c.be ^ 3 * n 2)
def front : IP Msg Cell (Cl K) := chal F.cta fun t => (rounds (F.ch 1) 2 (stE F.dK (F.ta t)) 9 [] 0).bind fun a => (rounds (F.ch 1) 2 (stP F.dK) 6 [] a.2).bind fun b =>
  send 2 fun m => chal (F.ch 1) fun th => (rounds (F.ch 1) 2 (stP F.dK) 7 [] (b.2 + F.dK m 0 * (F.dK m 1 + th) + th ^ 2 * F.dK m 1 + F.P.pubK (eqT a.1) (F.gW b.1 th) F.u)).bind fun r =>
  (rounds (F.ch 0) 1 (stS F.dK) 7 [] r.2).bind fun d => (rounds (F.ch 1) 2 (stP F.dK) F.LR [] d.2).bind fun e =>
  send 3 fun n => chal (F.ch 2) fun be => ret (F.out ⟨F.ta t, a.1, b.1, r.1, d.1, e.1, F.dK m 0, F.dK m 1, th, be⟩ e.2 (F.dK n))
/-- symbol j of the rows f -/
def sy (f : ℕ → ℕ → K) (j : ℕ) : K := f (j / F.m) (F.H + j % F.m)
/-- the witness words -/
noncomputable def wit (f : ℕ → ℕ → K) : ℕ → W := wds fun j => bitT F.τ (F.sy f j)
variable [Fintype K] [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  e0 : 0 ≤ ε
  ch : ∀ g ≤ 2, Draw ε ((2 ^ g : ℕ) / Fintype.card K) (F.ch g)
  cta : Draw ε ((8 : ℕ) / Fintype.card K) F.cta
  fr : ∀ x : K, x ^ 2 ^ 128 = x
  ind : ∀ d e : ℕ → K, (∀ l, (d l = 0 ∨ d l = 1) ∧ (e l = 0 ∨ e l = 1)) → (1 - F.tau6) * ∑ l ∈ range 64, F.xp l * d l + F.tau6 * ∑ l ∈ range 64, F.xp l * e l = 0 → ∀ l < 64, d l = 0 ∧ e l = 0
  P : F.P.ok = true
  num : F.τ.length = 7 ∧ F.w ≤ 2 ^ F.LR ∧ 1 + 2 * F.LR ≤ F.m ∧ F.P.NW / 2 ≤ F.w * F.m ∧ 62 + 2 * F.LR ≤ F.NS
end Fr
theorem mle_mid (a b : List K) (x : K) (f : ℕ → K) : mle (a ++ x :: b) f = mle (a ++ b) fun i => let j := i % 2 ^ a.length + 2 ^ a.length * (2 * (i / 2 ^ a.length)); (1 - x) * f j + x * f (j + 2 ^ a.length) := by
  simp only [mle, folds_append, folds_cons]; congr 1; funext j
  simp only [fold, folds_eq, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i m => ?_
  have m := mem_range.mp m
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt m, zero_add, mul_add (2 ^ _), mul_one, ← add_assoc]; ring
theorem sum_tr {w n} (h : w ≤ n) (f g : ℕ → K) : ∑ i ∈ range n, f i * (if i < w then g i else 0) = ∑ i ∈ range w, f i * g i := by
  rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico _ _) fun i m => by rw [if_neg (mem_Ico.mp m).1.not_gt, mul_zero], add_zero]
  exact sum_congr rfl fun i m => by rw [if_pos (mem_range.mp m)]
theorem pdot_rev {l : List K} {n} (h : l.length ≤ n) (p : ℕ → K) : pdot l (fun i => p (n - 1 - i)) = ∑ j ∈ range n, l.getD (n - 1 - j) 0 * p j := by
  rw [← sum_range_reflect, pdot, dot, ← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico _ _) fun i m => by
    have := mem_Ico.mp m; rw [List.getD_eq_default _ _ (by omega), zero_mul], add_zero]
  exact sum_congr rfl fun i m => by have := mem_range.mp m; rw [show n - 1 - (n - 1 - i) = i by omega]
theorem sum_grid (w m : ℕ) (f : ℕ → K) : ∑ j ∈ range (w * m), f j = ∑ i ∈ range w, ∑ x ∈ range m, f (i * m + x) := by
  induction w <;> simp [Nat.succ_mul, sum_range_add, sum_range_succ, *]
variable [CharP K 2]
theorem fi_mul (k) (x y : K) : fi k (x * y) = fi k x * fi k y := mul_pow ..
theorem mle_ten (k) : ∀ (r τ : List K), r.length = τ.length → mle r (fun I => fi k (ten τ I)) = ck τ r k
  | [], [], _ => by simp [mle, ten, ck, fi]
  | r :: rs, t :: l, h => by
    have := mle_lin rs (fun I => fi k (ten l I)) 0 (1 + fi k t * (1 + r)) 0
    rw [mle_ten k rs l (by simpa using h), zero_mul, add_zero] at this
    rw [ck, List.zipWith_cons_cons, List.prod_cons, ← ck, ← this, mle, folds_cons, mle]; congr 1; funext i
    simp only [fold, ten, Nat.mul_mod_right, Nat.mul_add_mod, if_true, Nat.mul_div_cancel_left _ two_pos, show (2 * i + 1) / 2 = i by omega, Nat.one_mod, one_ne_zero, if_false, fi, mul_pow, add_pow_char_pow, one_pow]
    linear_combination (-r * t ^ 2 ^ (128 - k) * ten l i ^ 2 ^ (128 - k)) * CharTwo.two_eq_zero (R := K)
theorem mle_bit {r τ : List K} (h : r.length = τ.length) (x) : mle r (bitT τ x) = ∑ k ∈ range 128, ck τ r k * fi k x := by
  simp only [← mle_ten _ r τ h, mle_eq, ip, bitT, mul_sum, sum_mul, fi_mul, mul_assoc]; exact sum_comm
theorem bit_bit (fr : ∀ x : K, x ^ 2 ^ 128 = x) (τ : List K) (x I) : bitT τ x I = 0 ∨ bitT τ x I = 1 := by
  unfold bitT; generalize ten τ I * x = y
  have : (∑ k ∈ range 128, fi k y) ^ 2 = ∑ k ∈ range 128, fi k y := by
    rw [sum_pow_char, sum_range_succ', sum_range_succ (n := 127)]
    congr 1
    · exact sum_congr rfl fun k m => by have := mem_range.mp m; rw [fi, fi, ← pow_mul, ← pow_succ, show 128 - (k + 1) + 1 = 128 - k by omega]
    · rw [fi, fi, Nat.sub_zero, fr]; rfl
  rw [sq] at this; exact (IsIdempotentElem.iff_eq_zero_or_one).1 this
namespace Fr
variable [Fintype K] [Fintype Cell] {F : Fr K Msg Cell} {ε : ℝ} (h : F.OK ε)
omit [CharP K 2] [Fintype K] [Fintype Cell] in
theorem co_sum (c : Co K) (e : ℕ → K) : ∑ i : Fin (F.w + 2), F.co c i * e i = e (F.w + 1) + c.be * ∑ i ∈ range F.w, eqT c.u i * e i + c.be ^ 2 * e F.w := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F.co c i * e i), sum_range_succ, sum_range_succ, mul_sum, sum_congr rfl fun i m => show F.co c i * e i = c.be * (eqT c.u i * e i) by rw [co, if_pos (mem_range.mp m), mul_assoc]]
  simp [co]; ring
include h
theorem hN (e : ℕ → K) (n : ∃ i < F.w + 2, e i ≠ 0) : Safe ε (fun a => ∑ i : Fin (F.w + 2), a.1 i * e i ≠ 0) F.front := by
  have t := fun {α} (p : IP Msg Cell α) => safe_true h.e0 p fun _ => trivial
  refine safe_chal0 h.e0 fun _ => (t _).bind fun _ _ => (t _).bind fun _ _ _ => safe_chal0 h.e0 fun _ => (t _).bind fun _ _ => (t _).bind fun d _ =>
    (safe_rounds ((h.ch 1 one_le_two).le (show 1 / _ ≤ _ by gcongr; norm_num)) (fun n rs _ => (∃ i < F.w, e i ≠ 0) → ∃ i < 2 ^ n, folds rs (fun i => if i < F.w then e i else 0) i ≠ 0) (fun n rs _ _ i => ?_) _ _ _
      fun ⟨i, l, x⟩ => ⟨i, l.trans_le h.num.2.1, by simpa [l] using x⟩).bind fun o z m => ?_
  · by_cases x : ∃ i < F.w, e i ≠ 0
    · simpa only [x, true_implies, folds_snoc] using fold_nz (pow_succ' 2 n ▸ i x)
    · simp only [x, false_implies, not_true]; rw [pr_false fun _ => id]; positivity
  refine safe_chal ((h.ch 2 le_rfl).le (show ((2 : ℕ) : ℝ) / _ ≤ _ by gcongr; norm_num)) _ (pow_pr 2 ([e (F.w + 1), ∑ i ∈ range F.w, eqT o.1 i * e i, e F.w].getD · 0) ?_) fun be x y => x ?_
  · obtain ⟨i, l, x⟩ := n
    by_cases a : i < F.w
    · obtain ⟨j, b, y⟩ := z.1 ⟨i, a, x⟩
      obtain rfl : j = 0 := by omega
      exact ⟨1, one_le_two, by rwa [← mle, mle_eq, ip, z.2, List.length_nil, zero_add, sum_tr h.num.2.1] at y⟩
    · obtain rfl | rfl : i = F.w ∨ i = F.w + 1 := by omega
      exacts [⟨2, le_rfl, x⟩, ⟨0, by omega, x⟩]
  · simpa [out, co_sum, sum_range_succ] using y
theorem hW (f : ℕ → ℕ → K) (n : ¬ F.P.Holds (F.wit f) F.u) : Safe ε (fun a => a.2.2 ≠ dot (F.H + F.m) a.2.1 fun c => ∑ i : Fin (F.w + 2), a.1 i * f i c) F.front := by
  obtain ⟨n0, n1, n2, n3, n4⟩ := h.num
  have two := CharTwo.two_eq_zero (R := K)
  obtain ⟨O, n, ob, lin⟩ : ∃ O : ℕ → ℕ → ℕ → K, (¬ ∀ c < 512, ∀ l < 64, O 0 c l * O 1 c l = O 2 c l) ∧ (∀ a c l, O a c l = 0 ∨ O a c l = 1) ∧ ∀ e g, ∑ c ∈ range 512, e c * ∑ a ∈ range 3, ∑ l ∈ range 64, g a l * O a c l =
      F.P.pubK e g F.u + ∑ j ∈ range (F.P.NW / 2), ip 7 (F.P.lamK e g j) (bitT F.τ (F.sy f j)) :=
    ⟨_, mt (Prog.holds_of h.P) n, fun a => F.P.opK_bit a _ _, fun e g => Prog.lin h.P e g (fun j => bit_bit h.fr F.τ (F.sy f j)) F.u⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → K, ∀ i, p i = F.sy f (F.NS - 1 - (1 + 2 * F.LR + i)) := ⟨_, fun _ => rfl⟩
  have c1 : Draw ε ((2 : ℕ) / Fintype.card K) (F.ch 1) := h.ch 1 one_le_two
  refine safe_chal h.cta _ (folds_nz 8 1 (f := fun i => let j := i % 2 ^ 6 + 2 ^ 6 * (2 * (i / 2 ^ 6)); (1 - F.tau6) * ∑ l ∈ range 64, F.xp l * (O 0 j l * O 1 j l + O 2 j l) +
    F.tau6 * ∑ l ∈ range 64, F.xp l * (O 0 (j + 2 ^ 6) l * O 1 (j + 2 ^ 6) l + O 2 (j + 2 ^ 6) l)) ?_) fun t x => ?_
  · by_contra z; push Not at z
    have b : ∀ c l, O 0 c l * O 1 c l + O 2 c l = 0 ∨ O 0 c l * O 1 c l + O 2 c l = 1 := fun c l => by
      rcases ob 0 c l with a | a <;> rcases ob 1 c l with b | b <;> rcases ob 2 c l with d | d <;> simp [a, b, d, CharTwo.add_self_eq_zero]
    refine n fun c u l v => CharTwo.add_eq_zero.1 ?_
    have := h.ind _ _ (fun l => ⟨b _ l, b _ l⟩) (z (c % 64 + 64 * (c / 128)) (by omega)) l v
    by_cases k : c % 128 < 64
    · convert this.1 <;> omega
    · convert this.2 <;> omega
  have l6 : ((List.ofFn t).take 6).length = 6 := by simp
  have l9 : (F.ta t).length = 9 := by simp [ta]
  refine (l9 ▸ eqr c1 F.xp (fun l c => O 0 c l) (fun l c => O 1 c l) (fun l c => O 2 c l) p (ta := F.ta t) (N := 64) fun z => x fun ⟨i, u, v⟩ => v ?_).bind fun a x => ?_
  · rw [ta, mle_mid, List.take_append_drop, l6] at z; exact (show 0 = i by omega) ▸ z.symm
  obtain ⟨x, la⟩ := x
  refine (plain c1 (univ : Finset Unit) (fun _ l => F.xp l * mle a.1 (O 0 · l)) (fun _ l => mle a.1 (O 1 · l)) (fun i => p (18 + i)) (∑ l ∈ range 64, F.xp l * mle a.1 (O 2 · l) + pdot (ew (F.ta t) a.1) p) (p 44 * p 45 + p 46)
    (by simpa [ip, mul_add, sum_add_distrib, mul_assoc, add_assoc] using x)).bind fun b x m => ?_
  obtain ⟨x, lb⟩ := x
  rw [Fintype.sum_unique] at x
  have L : ∀ th, ∑ c ∈ range 512, eqT a.1 c * ∑ i ∈ range 3, ∑ l ∈ range 64, F.gW b.1 th i l * O i c l =
      th * mle b.1 (fun l => F.xp l * mle a.1 (O 0 · l)) + th ^ 2 * mle b.1 (fun l => mle a.1 (O 1 · l)) + b.1.prod * ∑ l ∈ range 64, F.xp l * mle a.1 (O 2 · l) := fun th => by
    simp only [mle_eq, ip, la, lb, sum_range_succ (n := 2), sum_range_succ (n := 1), sum_range_one, mul_sum, ← sum_add_distrib, gW, Nat.reducePow]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp; ring
  generalize mle b.1 (fun l => F.xp l * mle a.1 (O 0 · l)) = α, mle b.1 (fun l => mle a.1 (O 1 · l)) = β, ∑ l ∈ range 64, F.xp l * mle a.1 (O 2 · l) = γ at x L
  refine safe_chal c1 _ (pow_pr 2 ([b.2 + F.dK m 0 * F.dK m 1 + (b.1.prod * (γ + pdot (ew (F.ta t) a.1) p) + pdot (pw b.1) fun i => p (18 + i)) + p 44 * F.dK m 1 + p 45 * F.dK m 0 + p 46,
    F.dK m 0 + α + p 44, F.dK m 1 + β + p 45].getD · 0) ?_) fun th y => ?_
  · by_contra z; push Not at z
    have z0 := z 0 (by omega); have z1 := z 1 (by omega); have z2 := z 2 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at z0 z1 z2
    generalize b.1.prod * _ + pdot _ _ = R at x z0
    exact x (by linear_combination z0 - (F.dK m 1 + p 45) * z1 + α * z2 - (R + p 46 + α * β) * two)
  clear x
  refine (plain c1 (range (F.P.NW / 2)) (F.P.lamK (eqT a.1) (F.gW b.1 th)) (fun j => bitT F.τ (F.sy f j)) (fun i => p (30 + i))
    (b.1.prod * pdot (ew (F.ta t) a.1) p + pdot (pw b.1) (fun i => p (18 + i)) + ((F.dK m 1 + th) * p 44 + (F.dK m 0 + th ^ 2) * p 45 + p 46)) (∑ i ∈ range 7, fi (2 ^ i) (p (54 + i) + p (47 + i) ^ 2 ^ 2 ^ i)) fun z => y ?_).bind fun r x => ?_
  · have := (L th).symm.trans (lin _ _)
    simp only [sum_range_succ, range_zero, sum_empty, List.getD_cons_zero, List.getD_cons_succ, OfNat.ofNat_ne_zero, if_false] at z ⊢
    generalize (∑ j ∈ range (F.P.NW / 2), ip 7 _ _ : K) = U at z this
    linear_combination z + this + (U + b.1.prod * pdot (ew (F.ta t) a.1) p + pdot (pw b.1) (fun i => p (18 + i)) + ((F.dK m 1 + th) * p 44 + (F.dK m 0 + th ^ 2) * p 45 + p 46)) * two
  obtain ⟨x, lr⟩ := x
  clear y L lin
  refine (swr (h.ch 0 (by omega)) (fun k => ck F.τ r.1 k * ∑ j ∈ range (F.P.NW / 2), mle r.1 (F.P.lamK (eqT a.1) (F.gW b.1 th) j) * fi k (F.sy f j)) (fun i => p (47 + i)) (fun i => p (54 + i)) _ _ (N := 128)
    (fun i l => ?_) (fun z => x (z.trans (congrArg (· + _ + _) ?_)))).bind fun d x => ?_
  · rw [fi, ← pow_mul, ← pow_add, Nat.sub_add_cancel (show 2 ^ i ≤ 128 from Nat.pow_le_pow_right two_pos l.le), h.fr]
  · simp only [mle_bit (lr.trans n0.symm), mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  obtain ⟨x, ld⟩ := x
  generalize hc : (⟨F.ta t, a.1, b.1, r.1, d.1, [], F.dK m 0, F.dK m 1, th, 0⟩ : Co K) = c
  have m0 : 0 < F.m := by omega
  have sy : ∀ i, ∀ x < F.m, F.sy f (i * F.m + x) = f i (F.H + x) := fun i x l => by rw [sy, mul_comm, Nat.mul_add_div m0, Nat.mul_add_mod, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l, add_zero]
  have ns : F.NS = F.w * F.m + F.m := Nat.succ_mul ..
  refine (plain c1 (range F.m) (fun x i => if i < F.w then F.A c (i * F.m + x) else 0) (fun x i => if i < F.w then f i (F.H + x) else 0) (fun i => f F.w (F.H + (F.m - 1 - (1 + i))))
    (∑ x ∈ range F.m, (F.y c).getD (F.m - 1 - x) 0 * f F.w (F.H + x)) 0 fun z => x (z.trans ?_)).bind fun o x n => ?_
  · have ly : (F.y c).length ≤ F.NS := by subst hc; simp [y, ew_len, pw_len, la, lb, lr, ld]; omega
    have k := pdot_rev ly (F.sy f)
    rw [ns, sum_range_add] at k
    have k1 : ∑ x ∈ range F.m, (ip F.LR (fun i => if i < F.w then F.A c (i * F.m + x) else 0) fun i => if i < F.w then f i (F.H + x) else 0) = ∑ j ∈ range (F.w * F.m), F.A c j * F.sy f j := by
      rw [sum_grid, sum_comm]; exact sum_congr rfl fun x l => (sum_tr n1 _ _).trans (sum_congr rfl fun i u => by rw [if_pos (mem_range.mp u), sy _ _ (mem_range.mp l)])
    have k2 : ∑ x ∈ range F.m, (F.y c).getD (F.m - 1 - x) 0 * f F.w (F.H + x) = ∑ x ∈ range F.m, (F.y c).getD (F.w * F.m + F.m - 1 - (F.w * F.m + x)) 0 * F.sy f (F.w * F.m + x) :=
      sum_congr rfl fun x l => by rw [sy _ _ (mem_range.mp l)]; congr 2; omega
    rw [k1, k2, ite_self, add_zero]; simp only [A, add_mul, sum_add_distrib, ns]
    rw [add_assoc, ← k, add_assoc, ← ns]; subst hc; congr 1
    · simp only [mul_comm _ (F.sy f _), sum_tr n3, cs_mul, ld]; simp only [mul_sum (range 128)]; rw [sum_comm]
      refine sum_congr rfl fun k l => ?_
      have l := mem_range.mp l
      rw [Nat.mod_eq_of_lt (show k < 2 ^ 7 from l), sum_pow_char_pow, mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_pow, fi, ← pow_mul, ← pow_add, Nat.sub_add_cancel l.le, h.fr, mu]; ring
    · simp only [y, pdot_add, pdot_map, List.length_append, List.length_map, List.length_replicate, ew_len, pw_len, la, lb, lr, ← hp, List.length_cons, List.length_nil, ← add_assoc, Nat.reduceAdd, Nat.reduceMul]
      simp [pdot, dot, sum_range_succ]; ring
  obtain ⟨x, lo⟩ := x
  have k : pdot (pw o.1) (fun i => f F.w (F.H + (F.m - 1 - (1 + i)))) = ∑ x ∈ range F.m, (0 :: pw o.1).getD (F.m - 1 - x) 0 * f F.w (F.H + x) := by
    rw [← pdot_rev (by rw [List.length_cons, pw_len]; omega) fun x => f F.w (F.H + x), ← List.singleton_append, pdot_add]; simp [pdot, dot]
  simp only [k, mle_eq, ip, lo, sum_tr n1, add_zero] at x
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib] at x
  obtain ⟨a', e', W', hx⟩ : ∃ a' e' W' : ℕ → K, (∀ x, a' x = ∑ i ∈ range F.w, eqT o.1 i * F.A c (i * F.m + x)) ∧ (∀ x, e' x = o.1.prod * (F.y c).getD (F.m - 1 - x) 0 + (0 :: pw o.1).getD (F.m - 1 - x) 0) ∧
    ∀ x, W' x = ∑ i ∈ range F.w, eqT o.1 i * f i (F.H + x) := ⟨_, _, _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine safe_chal ((h.ch 2 le_rfl).le (show ((3 : ℕ) : ℝ) / _ ≤ _ by gcongr; norm_num)) _ (pow_pr 3 ([F.dK n 0 - ∑ x ∈ range F.m, e' x * f (F.w + 1) (F.H + x), F.dK n 1 - ∑ x ∈ range F.m, (a' x * f (F.w + 1) (F.H + x) + e' x * W' x),
    o.2 - ∑ x ∈ range F.m, (a' x * W' x + e' x * f F.w (F.H + x)), F.dK n 2 - ∑ x ∈ range F.m, a' x * f F.w (F.H + x)].getD · 0) ⟨2, by omega, sub_ne_zero.2 (by simpa only [hx, add_mul, mul_assoc] using x)⟩) fun be y z => y ?_
  subst hc
  simp only [out, dot, sum_range_add, Nat.le_add_right, if_true, Nat.add_sub_cancel_left] at z
  rw [sum_eq_zero fun i l => by rw [if_neg (mem_range.mp l).not_ge, zero_mul], zero_add, sum_congr rfl fun x _ => show _ = e' x * f (F.w + 1) (F.H + x) + be * (a' x * f (F.w + 1) (F.H + x) + e' x * W' x) +
    be ^ 2 * (a' x * W' x + e' x * f F.w (F.H + x)) + be ^ 3 * (a' x * f F.w (F.H + x)) from (show _ = (be * a' x + e' x) * (f (F.w + 1) (F.H + x) + be * W' x + be ^ 2 * f F.w (F.H + x)) by rw [hx.1, hx.2.1, hx.2.2, co_sum _ (f · (F.H + x))]; rfl).trans (by ring)] at z
  simp only [sum_add_distrib, ← mul_sum, sum_range_succ, range_zero, sum_empty, List.getD_cons_zero, List.getD_cons_succ] at z ⊢
  linear_combination z
/-- The theorem: round-by-round knowledge of words that meet the rows -/
theorem sound {Qq S} [Fintype Qq] {C : PC K Qq Msg Cell S} (o : C.OK ε) (e : C.w = F.w + 2 ∧ C.k = F.H + F.m) (u) :
    IOP.Safe ε (fun T z => F.P.Holds (F.wit (C.ex T z)) F.u) (.coin 0 fun c => C.V F.front (C.seed c)) [u] :=
  PC.sound o (Rel := fun f => F.P.Holds (F.wit f) F.u) (by rw [e.1, e.2]; exact hW h) (by rw [e.1]; exact hN h) u
#print axioms sound
end Fr
end TowerProofs.SlotPrograms

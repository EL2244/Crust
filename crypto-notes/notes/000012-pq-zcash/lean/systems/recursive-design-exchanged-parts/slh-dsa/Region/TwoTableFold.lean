import Region.FoldTableDefs
/-! The fold over two tables, and what the weight of the region's claim means. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2]
theorem mle_mul2 (t : List K) {n} (h : n ≤ t.length) (A E : ℕ → K) : mle t (fun i => A (i % 2 ^ n) * E (i / 2 ^ n)) = mle (t.take n) A * mle (t.drop n) E := by
  rw [mle2 t h fun x y => A x * E y, ← mle_m]; congr 1; funext y; rw [mul_comm, ← mle_m]; simp only [mul_comm]
theorem mle_cut (t : List K) {n} (h : n ≤ t.length) (A : ℕ → K) : mle t (trunc (2 ^ n) A) = mle (t.take n) A * eqT (t.drop n) 0 := by
  rw [← one_mul (eqT _ 0), ← Fr.mle_pt _ (Nat.two_pow_pos _), ← mle_mul2 t h]; congr 1; funext i; unfold trunc; split
  exacts [by rw [Nat.mod_eq_of_lt ‹_›, if_pos (Nat.div_eq_of_lt ‹_›), mul_one], by rw [if_neg (by rw [Nat.div_eq_zero_iff]; have := Nat.two_pow_pos n; omega), mul_zero]]
section
variable (dE : Msg → ℕ → K) {ch : Cell → Option K} [Fintype Cell] {ε : ℝ}
theorem srp_safe2 (d : Draw ε (2 / Fintype.card K) ch) (pd) : ∀ n j (A f B g : ℕ → K) c, c ≠ ip n A f + ip n B g → Safe ε (fun o => o.1.length = n ∧ o.2 ≠ mle o.1 A * mle o.1 f + mle o.1 B * mle o.1 g) (srp dE ch pd n j c)
  | 0, _, _, _, _, _, _, i => ⟨rfl, by simpa [ip, mle] using i⟩
  | n + 1, j, A, f, B, g, c, i => fun e => safe_chal d _ ((pr_equiv (Equiv.addRight (pd j)) _).le.trans (nx_pr (l := []) (p := 0) ((ip_deg n A f).add (ip_deg n B g)) (by rwa [pdot_nil, zero_add, add_add_add_comm, ← ip_succ, ← ip_succ]) (dE e 0) (dE e 1))) fun y z =>
      (srp_safe2 d pd n _ _ _ _ _ _ (by simpa only [pdot_zero, zero_add, Equiv.coe_addRight] using z)).bind fun _ x => ⟨congrArg (· + 1) x.1, x.2⟩
/-- n claims on M, then m claims on Z, with j, k <= pt variables: if both folded values are true, all claims were -/
theorem fld_safe2 (e0 : 0 ≤ ε) {n m a : ℕ} (d : Draw ε (a / Fintype.card K) ch) (na : n + m ≤ a + 1 ∧ 2 ≤ a) (pd) {pt j k} (l0 : j ≤ pt) (l : k ≤ pt) (v M Z : ℕ → K) (w z : ℕ → ℕ → K) :
    Safe ε (fun o => o.2.2 = (∑ i ∈ range n, o.1 ^ i * mle (o.2.1.take j) (w i)) * eqT (o.2.1.drop j) 0 * mle (o.2.1.take j) M + (∑ i ∈ range m, o.1 ^ (n + i) * mle (o.2.1.take k) (z i)) * eqT (o.2.1.drop k) 0 * mle (o.2.1.take k) Z →
      (∀ i < n, v i = ip j (w i) M) ∧ ∀ i < m, v (n + i) = ip k (z i) Z) (fld dE ch pd (n + m) pt v) := by
  by_cases h : ∀ i < n + m, v i = if i < n then ip j (w i) M else ip k (z (i - n)) Z
  · exact safe_true e0 _ fun _ _ => ⟨fun i u => (h i (by omega)).trans (if_pos u), fun i u => (h _ (by omega)).trans (by rw [if_neg (by omega), Nat.add_sub_cancel_left])⟩
  push Not at h
  refine safe_chal d _ (pow_ne h (by exact_mod_cast na.1)) fun μ y => (srp_safe2 dE (d.le (by gcongr; exact_mod_cast na.2)) pd pt 0 (trunc (2 ^ j) fun y => ∑ i ∈ range n, μ ^ i * w i y) (fun y => M (y % 2 ^ j))
    (trunc (2 ^ k) fun y => ∑ i ∈ range m, μ ^ (n + i) * z i y) (fun y => Z (y % 2 ^ k)) _ fun e => y ?_).bind fun o x e => (x.2 (by rwa [mle_cut _ (x.1 ▸ l0), mle_s, mle_lo _ (x.1 ▸ l0), mle_cut _ (x.1 ▸ l), mle_s, mle_lo _ (x.1 ▸ l)])).elim
  rw [e, sum_range_add, ip, ip, Fr.stc (Nat.pow_le_pow_right two_pos l0), Fr.stc (Nat.pow_le_pow_right two_pos l)]; simp only [sum_mul]
  refine congrArg₂ _ (sum_comm.trans (sum_congr rfl fun i u => ?_)) (sum_comm.trans (sum_congr rfl fun i u => ?_))
  · rw [if_pos (mem_range.1 u), ip, mul_sum]; exact sum_congr rfl fun y p => by rw [Nat.mod_eq_of_lt (mem_range.1 p), mul_assoc]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left, ip, mul_sum]; exact sum_congr rfl fun y p => by rw [Nat.mod_eq_of_lt (mem_range.1 p), mul_assoc]
end
variable {g b : ℕ} {A B : ℕ → K} {x y z k : List K}
/-- a weight at a point -/
theorem wz_mle {r : List K} (l : 12 + (g + b + 8) ≤ r.length) : mle r (wz g b A B x y z k) = mle (r.take 6) A * mle ((r.drop 6).take 6) B *
    (mle ((r.drop 12).take g) (eqT x) * mle ((r.drop (12 + g)).take b) (eqT y) * mle ((r.drop (12 + (g + b))).take 8) (eqT z) * mle (r.drop (12 + (g + b + 8))) (k.getD · 0)) := by
  have := t4_mle (g := g) (b := b) (r := (r.drop 6).drop 6) (by simp; omega) (eqT x) (eqT y) (eqT z) (k.getD · 0); simp only [List.drop_drop, Nat.reduceAdd] at this
  rw [← this, mul_assoc, ← show _ = r.drop 12 from List.drop_drop (i := 6) (j := 6), ← mle_mul2 _ (by simp; omega), ← mle_mul2 _ (by omega)]; congr 1; funext i; exact mul_assoc ..
/-- a weight against the table -/
theorem wz_ip (l : x.length ≤ g ∧ y.length ≤ b ∧ z.length = 8) (M : ℕ → ℕ → ℕ → ℕ → ℕ → K) : ip (12 + (g + b + 8 + 2)) (wz g b A B x y z k) (Mz g b M) =
    ∑ c ∈ range 64, mle (z ++ y) (fun Y => ∑ i ∈ range 64, A i * ∑ q ∈ range 4, k.getD q 0 * mle x (M q i · c Y)) * B c := by
  rw [ip, show 12 + (g + b + 8 + 2) = 6 + (6 + (g + b + 8 + 2)) by omega, pow_add, pow_add 2 6, sum_split, sum_split, sum_comm]
  refine sum_congr rfl fun c u => ?_
  rw [sum_comm, mle_s, sum_mul]; refine sum_congr rfl fun i v => ?_
  simp only [wz, Mz, t6, dm (show c < 2 ^ 6 from mem_range.1 u), dm (show i < 2 ^ 6 from mem_range.1 v)]
  refine (t4_sum g b 2 fun X Y Z q => A i * B c * (eqT x X * eqT y Y * eqT z Z * k.getD q 0) * M q i X c (Z + 256 * Y)).trans ?_
  rw [mle_s, mul_right_comm, mul_sum]; refine sum_congr rfl fun q _ => ?_
  rw [OracleLayers.mle_app, l.2.2, sum_comm]; simp only [← sum_eqT l.1, ← sum_eqT l.2.1, ← sum_eqT l.2.2.le, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring_nf
/-- a child's second accumulator -/
theorem w0z_ip (a : List K) (Z : ℕ → K) : ip a.length (eqT a) Z = mle a Z := (mle_eq ..).symm
namespace Fx
variable {P : Fx K Cell} {u a : K} {t w r : List K} (s : ℕ → K) (lw : w.length = 8)
include lw
theorem w3_ip (l : 8 + P.s ≤ g) : ip (12 + (g + P.s + 8 + 2)) (P.w3 g u a t w r s) (Mz g P.s P.M2) = P.V3 u a t w r s :=
  (wz_ip ⟨(List.length_take_le ..).trans l, List.length_take_le .., lw⟩ _).trans (by simp only [V3, sum_range_succ _ 3]; congr; funext c; congr; funext y; simp [M3])
/-- THE MATRIX TERM from the two claims -/
theorem Mh_end (l : t.length = 8 + r.length ∧ P.s ≤ r.length ∧ P.b0 ≤ P.b1 ∧ P.b1 ≤ 2 ^ P.s) : let x := (t.drop 8).take P.s; let y := r.take P.s
    ∑ b ∈ range 64, mle (w ++ r) (P.Mh u a t b) * s b = ((∑ c ∈ range 64, mle w (fun j => P.N.M u a t (j + 256 * c)) * s c) * (ltS x y (2 ^ P.s) + ltS x y P.b0 + ltS x y P.b1) + P.V3 u a t w r s) * mle (r.drop P.s) (eqT (t.drop (8 + P.s))) := by
  intro x y; have ly : y.length = P.s := by simp [y, l.2.1]
  have e : mle y (fun B => if P.b0 ≤ B ∧ B < P.b1 then 0 else eqT x B) = ltS x y (2 ^ P.s) + ltS x y P.b0 + ltS x y P.b1 := by
    have f : ∀ m ≤ 2 ^ P.s, ltS x y m = mle y (trunc m (eqT x)) := fun m v => by rw [mle_eq, ip, ltS, ly, ← Fr.stc v]; simp only [mul_comm]
    rw [f _ le_rfl, f _ (by omega), f _ (by omega), ← mle_a, ← mle_a]; refine mle_cg fun B v => ?_; unfold trunc; rw [ly] at v
    split_ifs <;> first | omega | simp [CharTwo.add_self_eq_zero]
  rw [← e, V3, sum_mul, ← sum_add_distrib, sum_mul]; refine sum_congr rfl fun c _ => ?_
  have k0 := mle_mul2 r l.2.1 (fun B => if P.b0 ≤ B ∧ B < P.b1 then 0 else eqT x B) (eqT (t.drop (8 + P.s)))
  have k1 := mle_mul2 (w ++ r) (n := 8) (by simp [lw]) (fun j => P.N.M u a t (j + 256 * c)) fun B => (if P.b0 ≤ B % 2 ^ P.s ∧ B % 2 ^ P.s < P.b1 then 0 else eqT x (B % 2 ^ P.s)) * eqT (t.drop (8 + P.s)) (B / 2 ^ P.s)
  have k2 := mle_mul2 (w ++ r) (n := 8 + P.s) (by simp [lw, l.2.1]) (P.M3 u a t c) (eqT (t.drop (8 + P.s)))
  rw [List.take_left' lw, List.drop_left' lw, k0] at k1
  rw [List.take_append, List.drop_append, List.take_of_length_le (l := w) (by omega), List.drop_of_length_le (l := w) (by omega), lw, Nat.add_sub_cancel_left, List.nil_append] at k2
  refine (congrArg (· * s c) (Eq.trans (congrArg _ (funext fun y => congrArg₂ (· + ·) ?_ (mul_comm ..))) ((mle_a ..).trans (congrArg₂ _ k1 k2)))).trans (by ring)
  show ite _ _ _ = _ * (ite (P.b0 ≤ y / 256 % 2 ^ P.s ∧ y / 256 % 2 ^ P.s < P.b1) _ _ * _); split; · rw [zero_mul, mul_zero]
  rw [mul_comm, ← List.drop_drop, ← eqT_add _ _ (show x.length = P.s by simp [x]; omega) (Nat.mod_lt _ (Nat.two_pow_pos _)), List.take_append_drop, Nat.mod_add_div]; rfl
end Fx
#print axioms fld_safe2
#print axioms Fx.w3_ip
#print axioms Fx.Mh_end
end RecursiveVerifier

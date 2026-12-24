import TowerProofs.ClosedStatement
/-! The ties of the child: Kronecker point, shifted and summed rows, rounds E_2, the pair (a, b). A list of candidates costs a factor. -/
open Finset Classical
namespace TowerProofs.OracleLayers
open IP
variable {K Msg Cell α : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
theorem safe_and {δ ε : ℝ} {φ ψ : α → Prop} {p : IP Msg Cell α} (a : Safe δ φ p) (b : Safe ε ψ p) : Safe (δ + ε) (fun x => φ x ∧ ψ x) p := by
  induction p with
  | ret => exact ⟨a, b⟩
  | rej => trivial
  | send n k ih => exact fun m => ih m (a m) (b m)
  | coin n k ih => exact le_trans (by exact_mod_cast (card_le_card fun c x => by simp only [mem_union, mem_filter, mem_univ, true_and] at x ⊢; exact not_and_or.1 fun y => x (ih c y.1 y.2)).trans (card_union_le _ _)) ((add_le_add a b).trans (add_mul _ _ _).ge)
theorem safe_all {ι} {δ : ℝ} {φ : ι → α → Prop} {p : IP Msg Cell α} (P : Finset ι) (h : ∀ i ∈ P, Safe δ (φ i) p) : Safe (#P * δ) (fun x => ∀ i ∈ P, φ i x) p := by
  induction P using Finset.induction_on with
  | empty => exact safe_true (by simp) _ (by simp)
  | insert i P n ih => rw [card_insert_of_notMem n, Nat.cast_succ, add_mul, one_mul]; exact (safe_and (ih fun j m => h j (mem_insert_of_mem m)) (h i (mem_insert_self _ _))).mono fun x y => forall_mem_insert _ _ _ |>.2 y.symm
def kr (p : K) : ℕ → List K
  | 0 => [] | n + 1 => p :: kr (p ^ 2) n
theorem kr_len : ∀ n (p : K), (kr p n).length = n | 0, _ => rfl | n + 1, _ => congrArg (· + 1) (kr_len n _)
theorem kr_add : ∀ a b (p : K), kr p (a + b) = kr p a ++ kr (p ^ 2 ^ a) b
  | 0, b, p => by simp [kr]
  | a + 1, b, p => by rw [add_right_comm, kr, kr_add a, ← pow_mul, ← pow_succ']; rfl
theorem kr_poly : ∀ n (f : ℕ → K), ∃ g : ℕ → K, (∀ p, mle (kr p n) f = ∑ i ∈ range (2 ^ n), p ^ i * g i) ∧ ((∀ i < 2 ^ n, g i = 0) → ∀ i < 2 ^ n, f i = 0)
  | 0, f => ⟨f, by simp [kr, mle], id⟩
  | n + 1, f => by
    obtain ⟨a, a1, a2⟩ := kr_poly n fun i => f (2 * i); obtain ⟨b, b1, b2⟩ := kr_poly n fun i => f (2 * i + 1) - f (2 * i)
    refine ⟨fun i => if i % 2 = 0 then a (i / 2) else b (i / 2), fun p => ?_, fun h i l => ?_⟩
    · rw [sum_pow, show mle (kr p (n + 1)) f = mle (kr (p ^ 2) n) fun i => 1 * f (2 * i) + p * (f (2 * i + 1) - f (2 * i)) by simp only [one_mul]; rfl, mle_lin, a1, b1, one_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp [Nat.add_mod, show (2 * i + 1) / 2 = i by omega]; ring
    · have x := a2 (fun j m => by simpa using h (2 * j) (by omega)) (i / 2) (by omega)
      have y := b2 (fun j m => by simpa [Nat.add_mod, show (2 * j + 1) / 2 = j by omega] using h (2 * j + 1) (by omega)) (i / 2) (by omega)
      rw [x, sub_zero] at y; rcases Nat.mod_two_eq_zero_or_one i with e | e; exacts [by rwa [show 2 * (i / 2) = i by omega] at x, by rwa [show 2 * (i / 2) + 1 = i by omega] at y]
theorem kron {n} {e : ℕ → ℕ → K} (h : ∃ j < 3, ∃ i < 2 ^ n, e j i ≠ 0) : (pr fun p : K => ∑ j ∈ range 3, (p ^ 2 ^ n) ^ j * mle (kr p n) (e j) = 0) ≤ (2 ^ n * 3 : ℕ) / Fintype.card K := by
  choose g g1 g2 using fun j => kr_poly n (e j)
  refine (pr_mono fun p x => ?_).trans (pow_ne (n := 2 ^ n * 3) (a := fun i => g (i / 2 ^ n) (i % 2 ^ n)) (b := 0) ?_ (by simp))
  · simp only [sum_split, Pi.zero_apply, mul_zero, sum_const_zero, g1, mul_sum] at x ⊢
    exact Eq.trans (sum_congr rfl fun j _ => sum_congr rfl fun i m => by rw [(dm (mem_range.1 m) j).1, (dm (mem_range.1 m) j).2]; ring) x
  · by_contra y; push Not at y; obtain ⟨j, l, i, u, z⟩ := h
    exact z (g2 j (fun i m => by simpa [dm m] using y (i + 2 ^ n * j) (by nlinarith)) i u)
theorem eq_one_or_neg_of_sq {p : K} (e : p ^ 2 = 1) : p = 1 ∨ p = -1 := mul_self_eq_one_iff.1 (sq p ▸ e)
theorem eq_ne : ∀ n (p : K), p ≠ 0 → p ≠ 1 → ∀ i < 2 ^ n, eqT (kr p n) i ≠ 0
  | 0, _, _, _, i, l => by simp [kr, eqT]; omega
  | n + 1, p, a, b, i, l => mul_ne_zero (by split; exacts [sub_ne_zero.2 b.symm, a]) (eq_ne n _ (pow_ne_zero _ a) (fun e => b (by simpa [CharTwo.neg_eq] using eq_one_or_neg_of_sq e)) _ (by omega))
theorem mle_app (a b : List K) (F) : mle (a ++ b) F = mle b fun y => mle a fun x => F (x + 2 ^ a.length * y) := by rw [mle, folds_append]; congr; funext y; rw [folds_eq, mle_eq]; rfl
variable (dE : Msg → ℕ → K) (ch : Cell → Option K)
def er : List K → List K → K → IP Msg Cell (List K × K)
  | [], x, v => .ret (x, v)
  | r :: l, x, v => send 6 fun m => chal ch fun y => er l (x ++ [y]) (v + (y + r) * dE m 0 + (y * y + r) * dE m 1)
/-- coins p, x, c and the value; o row bits, rz the fixed point on the bit, 8 bits of place; be sits at place 47 -/
noncomputable def ties (o : ℕ) (rz : List K) (be : K) : IP Msg Cell (K × List K × K × K) := chal ch fun p => check (p ≠ 0 ∧ p ≠ 1) <|
  (er dE ch (kr p o ++ rz ++ kr (p ^ 2 ^ o) 8) [] (be * eqT (kr (p ^ 2 ^ o) 8) 47)).bind fun a => send 6 fun m => chal ch fun c => .ret (p, a.1, c, a.2 + dE m 0 * (dE m 1 + c) + c * c * dE m 1)
/-- tables on (row, bit, place); j = power of th; C 0 this row, C 1 read from the row before, C 2 summed over the rows -/
structure Tb (K : Type) where
  A : ℕ → ℕ → ℕ → K
  B : ℕ → ℕ → ℕ → ℕ → K
  C : ℕ → ℕ → ℕ → ℕ → ℕ → K
variable (o : ℕ) (T : Tb K)
def Tb.err (rz : List K) (be : K) (j n q : ℕ) : K := mle rz (fun z => T.A n z q * T.B j n z q + T.C 0 j n z q + (if n + 1 < 2 ^ o then T.C 1 j (n + 1) z q else 0) + ∑ m ∈ range (2 ^ o), T.C 2 j m z q) + if j = 0 ∧ q = 47 then be else 0
def fl (F : ℕ → ℕ → ℕ → K) (i : ℕ) : K := F (i % 2 ^ o) (i / 2 ^ o % 2 ^ 6) (i / 2 ^ o / 2 ^ 6)
def th (p : K) (F : ℕ → ℕ → ℕ → ℕ → K) (n z q : ℕ) : K := ∑ j ∈ range 3, (p ^ 2 ^ (o + 8)) ^ j * F j n z q
def rf (p : K) (k n : ℕ) : K := (if k = 2 then 1 else if n = 0 then 0 else eqT (kr p o) (n - 1)) / eqT (kr p o) n
def Tb.t (p : K) (k : Fin 7) : ℕ → K := fl o (![T.A, th o p T.B, th o p (T.C 0), fun n _ _ => rf o p 1 n, th o p (T.C 1), fun n _ _ => rf o p 2 n, th o p (T.C 2)] k)
variable {ch o T} {δ : ℝ}
theorem er_safe (d : Draw δ (2 / Fintype.card K) ch) {ι} {c : List K} {F : (ι → K) → K} {t} (hF : ∀ f : ι → K → K, (∀ m, Deg 1 (f m)) → Deg 2 fun x => F fun m => f m x) : ∀ l x v, c.drop x.length = l → x.length ≤ c.length → v ≠ eqv c F t l.length x →
    Safe δ (fun a => a.1.length = c.length ∧ a.2 ≠ F fun m => mle a.1 (t m)) (er dE ch l x v)
  | [], x, v, e, u, n => have l := u.antisymm (List.drop_eq_nil_iff.mp e); ⟨l, eqv_end F t l ▸ n⟩
  | a :: l, x, v, e, _, n => fun m => by
    have u : x.length < c.length := by by_contra y; rw [List.drop_eq_nil_of_le (not_lt.mp y)] at e; cases e
    rw [Lv.drop_cons u] at e; cases e
    exact safe_chal d _ (eq_step hF u (((Deg.const _).add (((Deg.id.add (Deg.const _)).mul (Deg.const (d := 1) _)))).add (((Deg.id.mul Deg.id).add (Deg.const _)).mul (Deg.const (d := 0) _)))
      (by linear_combination (c.getD x.length 0 * (dE m 0 + dE m 1)) * two0 (K := K)) n) fun y z => er_safe d hF _ _ _ (by simp) (by simpa) z
/-- a false row leaves a false linear claim -/
theorem ties_safe (d : Draw δ ((2 ^ (o + 8) * 3 : ℕ) / Fintype.card K) ch) {rz : List K} (lz : rz.length = 6) {be} (h : ∃ j < 3, ∃ n < 2 ^ o, ∃ q < 2 ^ 8, T.err o rz be j n q ≠ 0) :
    Safe δ (fun a => let f := fun k => mle a.2.1 (T.t o a.1 k); a.2.1.length = o + 6 + 8 ∧ a.2.2.2 ≠ f 2 + f 3 * f 4 + f 5 * f 6 + a.2.2.1 * f 0 + a.2.2.1 ^ 2 * f 1) (ties dE ch o rz be) := by
  have d2 : Draw δ (2 / Fintype.card K) ch := d.le (by gcongr; exact_mod_cast (by have := Nat.two_pow_pos (o + 8); omega))
  obtain ⟨j, l, n, u, q, w, h⟩ := h
  refine safe_chal d _ (kron (e := fun j i => T.err o rz be j (i % 2 ^ o) (i / 2 ^ o)) ⟨j, l, n + 2 ^ o * q, by rw [pow_add]; nlinarith, by simpa only [dm u] using h⟩) fun p x => safe_check fun y =>
    (er_safe dE d2 (F := fun f : Fin 7 → K => f 0 * f 1 + f 2 + f 3 * f 4 + f 5 * f 6) (t := T.t o p) (fun f a => ((((a 0).mul (a 1)).add ((a 2).le one_le_two)).add ((a 3).mul (a 4))).add ((a 5).mul (a 6))) _ [] _ rfl (Nat.zero_le _) fun e => x ?_).bind fun a z m =>
    safe_chal d2 _ (pow_ne (n := 3) (a := ([a.2 + dE m 0 * dE m 1, dE m 0, dE m 1].getD · 0)) (b := ([mle a.1 (T.t o p 2) + mle a.1 (T.t o p 3) * mle a.1 (T.t o p 4) + mle a.1 (T.t o p 5) * mle a.1 (T.t o p 6), mle a.1 (T.t o p 0), mle a.1 (T.t o p 1)].getD · 0)) (m := 2) ?_ (by norm_num))
      fun c s => ⟨by simpa [kr_len, lz, add_assoc] using z.1, fun e => s ?_⟩
  · have ne := eq_ne o p y.1 y.2
    rw [show eqv _ _ _ _ [] = mle _ _ from (mle_eq _ _).symm, List.length_nil, List.drop_zero, mle_app, List.length_append, kr_len, lz] at e
    have a : ∀ F : ℕ → K, (mle (kr p o) fun n => rf o p 1 n * F n) = mle (kr p o) (fun n => if n + 1 < 2 ^ o then F (n + 1) else 0) ∧ (mle (kr p o) fun n => rf o p 2 n * F n) = mle (kr p o) fun _ => ∑ m ∈ range (2 ^ o), F m := fun F => by
      have := mle_cmul (kr p o) (∑ m ∈ range (2 ^ o), F m) fun _ => 1
      simp only [mul_one, mle_one] at this; rw [this]; simp only [mle_eq, ip, kr_len, rf]
      refine ⟨?_, sum_congr rfl fun i m => by field_simp [ne i (mem_range.1 m)]; simp⟩
      rw [sum_congr rfl (g := fun n => (if n = 0 then 0 else eqT (kr p o) (n - 1)) * F n) fun i m => by field_simp [ne i (mem_range.1 m)]; simp [mul_comm]]
      obtain ⟨N, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos o).ne'; rw [e, sum_range_succ', sum_range_succ]; simp
      exact sum_congr rfl fun i m => (if_pos (mem_range.1 m)).symm
    have cm : ∀ (a b : List K) (F : ℕ → ℕ → K), (mle a fun i => mle b (F i)) = mle b fun j => mle a (F · j) := fun a b F => by
      simp only [mle_eq, ip, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have ad : ∀ (r : List K) f g, (mle r fun i => f i + g i) = mle r f + mle r g := fun r f g => mle_add ..
    have sm : ∀ (r : List K) (c : ℕ → K) (F : ℕ → ℕ → K), (mle r fun i => ∑ j ∈ range 3, c j * F j i) = ∑ j ∈ range 3, c j * mle r (F j) := fun r c F => folds_sum ..
    rw [← sm, kr_add, mle_app, kr_len, mle_congr (g := fun q => (mle (kr p o ++ rz) fun i => T.t o p 0 (i + 2 ^ (o + 6) * q) * T.t o p 1 (i + 2 ^ (o + 6) * q) + T.t o p 2 (i + 2 ^ (o + 6) * q) + T.t o p 3 (i + 2 ^ (o + 6) * q) * T.t o p 4 (i + 2 ^ (o + 6) * q) +
      T.t o p 5 (i + 2 ^ (o + 6) * q) * T.t o p 6 (i + 2 ^ (o + 6) * q)) + if 47 = q then be else 0) fun q _ => ?_, ad]
    · refine (congrArg (· + _) e.symm).trans ?_
      simp [mle_eq, ip, kr_len, mul_comm, CharTwo.add_self_eq_zero]
    rw [mle_app, kr_len, mle_congr (r := rz) (g := fun z => mle (kr p o) fun n => T.A n z q * th o p T.B n z q + th o p (T.C 0) n z q + rf o p 1 n * th o p (T.C 1) n z q + rf o p 2 n * th o p (T.C 2) n z q) fun z v => mle_congr fun n u => by
      rw [kr_len] at u; rw [lz] at v; simp only [Tb.t, fl, add_assoc n, pow_add, mul_assoc (2 ^ o), ← mul_add, dm u, dm v]; rfl]
    simp only [ad, a]; simp only [← ad]; rw [cm rz, show ∀ x y : K, x + y = x + mle (kr p o) fun _ => y from fun x y => by simpa [mle_one] using (mle_cmul (kr p o) y fun _ => 1).symm, ← ad]
    refine mle_congr fun n u => ?_
    rw [kr_len] at u; simp only [dm u, Tb.err, mul_add, sum_add_distrib, ← sm]
    refine congrArg₂ _ (congrArg _ (funext fun z => ?_)) (by simp [sum_range_succ, eq_comm])
    simp only [th, mul_sum, sum_comm (s := range (2 ^ o)), mul_left_comm (T.A n z q)]; split <;> simp
  · by_contra n; push Not at n
    have a := n 0 (by norm_num); have b := n 1 (by norm_num); have c := n 2 (by norm_num); simp only [List.getD_cons_zero, List.getD_cons_succ] at a b c
    exact z.2 (by rw [b, c] at a; linear_combination a - (mle _ (T.t o p 0) * mle _ (T.t o p 1)) * two0 (K := K))
  · simp only [sum_range_succ, range_zero, sum_empty, List.getD_cons_zero, List.getD_cons_succ] at e ⊢; linear_combination e
#print axioms ties_safe
end TowerProofs.OracleLayers

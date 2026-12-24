import TowerProofs.ChildOracleProof
/-! The ties of the child: Kronecker point, shifted and summed rows, rounds E_2, the pair (a, b). A list of candidates costs a factor. -/
open Finset Classical
namespace TowerProofs.OracleLayers
open IP
variable {K Msg Cell α : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable (dE : Msg → ℕ → K) (ch : Cell → Option K)
/-- coins p, x, c and the value; o row bits, rz the fixed point on the bit, 9 bits of place; be sits at place 47 -/
noncomputable def tiesS (o : ℕ) (rz : List K) (be : K) : IP Msg Cell (K × List K × K × K) := chal ch fun p => check (p ≠ 0 ∧ p ≠ 1) <|
  (er dE ch (kr p o ++ rz ++ kr (p ^ 2 ^ o) 9) [] (be * eqT (kr (p ^ 2 ^ o) 9) 47)).bind fun a => send 6 fun m => chal ch fun c => .ret (p, a.1, c, a.2 + dE m 0 * (dE m 1 + c) + c * c * dE m 1)
variable (o : ℕ) (T : Tb K)
def thS (p : K) (F : ℕ → ℕ → ℕ → ℕ → K) (n z q : ℕ) : K := ∑ j ∈ range 3, (p ^ 2 ^ (o + 9)) ^ j * F j n z q
def Tb.tS (p : K) (k : Fin 7) : ℕ → K := fl o (![T.A, thS o p T.B, thS o p (T.C 0), fun n _ _ => rf o p 1 n, thS o p (T.C 1), fun n _ _ => rf o p 2 n, thS o p (T.C 2)] k)
variable {ch o T} {δ : ℝ}
/-- a false row leaves a false linear claim -/
theorem tiesS_safe (d : Draw δ ((2 ^ (o + 9) * 3 : ℕ) / Fintype.card K) ch) {rz : List K} (lz : rz.length = 6) {be} (h : ∃ j < 3, ∃ n < 2 ^ o, ∃ q < 2 ^ 9, T.err o rz be j n q ≠ 0) :
    Safe δ (fun a => let f := fun k => mle a.2.1 (T.tS o a.1 k); a.2.1.length = o + 6 + 9 ∧ a.2.2.2 ≠ f 2 + f 3 * f 4 + f 5 * f 6 + a.2.2.1 * f 0 + a.2.2.1 ^ 2 * f 1) (tiesS dE ch o rz be) := by
  have d2 : Draw δ (2 / Fintype.card K) ch := d.le (by gcongr; exact_mod_cast (by have := Nat.two_pow_pos (o + 9); omega))
  obtain ⟨j, l, n, u, q, w, h⟩ := h
  refine safe_chal d _ (kron (e := fun j i => T.err o rz be j (i % 2 ^ o) (i / 2 ^ o)) ⟨j, l, n + 2 ^ o * q, by rw [pow_add]; nlinarith, by simpa only [dm u] using h⟩) fun p x => safe_check fun y =>
    (er_safe dE d2 (F := fun f : Fin 7 → K => f 0 * f 1 + f 2 + f 3 * f 4 + f 5 * f 6) (t := T.tS o p) (fun f a => ((((a 0).mul (a 1)).add ((a 2).le one_le_two)).add ((a 3).mul (a 4))).add ((a 5).mul (a 6))) _ [] _ rfl (Nat.zero_le _) fun e => x ?_).bind fun a z m =>
    safe_chal d2 _ (pow_ne (n := 3) (a := ([a.2 + dE m 0 * dE m 1, dE m 0, dE m 1].getD · 0)) (b := ([mle a.1 (T.tS o p 2) + mle a.1 (T.tS o p 3) * mle a.1 (T.tS o p 4) + mle a.1 (T.tS o p 5) * mle a.1 (T.tS o p 6), mle a.1 (T.tS o p 0), mle a.1 (T.tS o p 1)].getD · 0)) (m := 2) ?_ (by norm_num))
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
    rw [← sm, kr_add, mle_app, kr_len, mle_congr (g := fun q => (mle (kr p o ++ rz) fun i => T.tS o p 0 (i + 2 ^ (o + 6) * q) * T.tS o p 1 (i + 2 ^ (o + 6) * q) + T.tS o p 2 (i + 2 ^ (o + 6) * q) + T.tS o p 3 (i + 2 ^ (o + 6) * q) * T.tS o p 4 (i + 2 ^ (o + 6) * q) +
      T.tS o p 5 (i + 2 ^ (o + 6) * q) * T.tS o p 6 (i + 2 ^ (o + 6) * q)) + if 47 = q then be else 0) fun q _ => ?_, ad]
    · refine (congrArg (· + _) e.symm).trans ?_
      simp [mle_eq, ip, kr_len, mul_comm, CharTwo.add_self_eq_zero]
    rw [mle_app, kr_len, mle_congr (r := rz) (g := fun z => mle (kr p o) fun n => T.A n z q * thS o p T.B n z q + thS o p (T.C 0) n z q + rf o p 1 n * thS o p (T.C 1) n z q + rf o p 2 n * thS o p (T.C 2) n z q) fun z v => mle_congr fun n u => by
      rw [kr_len] at u; rw [lz] at v; simp only [Tb.tS, fl, add_assoc n, pow_add, mul_assoc (2 ^ o), ← mul_add, dm u, dm v]; rfl]
    simp only [ad, a]; simp only [← ad]; rw [cm rz, show ∀ x y : K, x + y = x + mle (kr p o) fun _ => y from fun x y => by simpa [mle_one] using (mle_cmul (kr p o) y fun _ => 1).symm, ← ad]
    refine mle_congr fun n u => ?_
    rw [kr_len] at u; simp only [dm u, Tb.err, mul_add, sum_add_distrib, ← sm]
    refine congrArg₂ _ (congrArg _ (funext fun z => ?_)) (by simp [sum_range_succ, eq_comm])
    simp only [thS, mul_sum, sum_comm (s := range (2 ^ o)), mul_left_comm (T.A n z q)]; split <;> simp
  · by_contra n; push Not at n
    have a := n 0 (by norm_num); have b := n 1 (by norm_num); have c := n 2 (by norm_num); simp only [List.getD_cons_zero, List.getD_cons_succ] at a b c
    exact z.2 (by rw [b, c] at a; linear_combination a - (mle _ (T.tS o p 0) * mle _ (T.tS o p 1)) * two0 (K := K))
  · simp only [sum_range_succ, range_zero, sum_empty, List.getD_cons_zero, List.getD_cons_succ] at e ⊢; linear_combination e
#print axioms tiesS_safe
end TowerProofs.OracleLayers

import Validator.ValidatorProofs.Cube
/-! The tests of the levels in closed form. -/
open Finset Polynomial
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace ByteValidator.SealLevels
/-- Entry (r, I) of the table on which a claim is tested. -/
def cellT (lm : ℕ) (eY y h : V) (r I : ℕ) : F := eY[r]! * (eqN (y[·]!) lm (I % 2 ^ lm) * h[I / 2 ^ lm]!)
theorem pw_get (a : V) (e i : ℕ) : (a.map (· ^ 2 ^ e))[i]! = a[i]! ^ 2 ^ e := by by_cases h : i < a.size <;> simp [h]
theorem conj1_eq (f sg) : ∀ n (U eu E : V) t, conj1 f sg n U eu E t = t + ∑ i ∈ range n,
    sg[i]! * f (U.map (· ^ 2 ^ (n - i))) (eu.map (· ^ 2 ^ (n - i))) (E.map (· ^ 2 ^ (n - i)))
  | 0, _, _, _, _ => by simp [conj1]
  | n + 1, U, eu, E, t => by
    have k : ∀ (a : V) j, (sq a).map (· ^ 2 ^ j) = a.map (· ^ 2 ^ (j + 1)) := fun a j => by
      simp only [sq, Array.map_map, Function.comp_def, ← pow_two, ← pow_mul, pow_succ' 2]
    rw [conj1, conj1_eq f sg n, sum_range_succ, add_assoc, add_comm (_ * _)]
    congr 2
    · exact sum_congr rfl fun i m => by rw [k, k, k, Nat.succ_sub (mem_range.mp m).le]
    · simp [sq, pow_two]
theorem ev1_eq {J P g lm H : ℕ} (hJ : 16 ∣ J) (h0 : 0 < J) (gl : g ≤ lm) (fit : J / 16 * 2 ^ g ≤ P * (2 ^ lm * H)) (r U sg eY y h : V)
    (hU : U.size = 1600) : ev1 J P g lm H r U sg eY y h = ∑ i ∈ range 128, sg[i]! * ∑ s ∈ range J, ∑ n ∈ range 1600,
      DB[8 * (s % 16) + n % 8]! * (eqN (r[·]!) (lg J) s * U[n]!) ^ 2 ^ (128 - i) *
      cellT lm eY y h ((200 * (s / 16 / (2 ^ lm * H / 2 ^ g)) + n / 8) / 2 ^ g)
        (2 ^ g * (s / 16 % (2 ^ lm * H / 2 ^ g)) + (200 * (s / 16 / (2 ^ lm * H / 2 ^ g)) + n / 8) % 2 ^ g) := by
  obtain ⟨J, rfl⟩ := hJ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le gl
  have G := Nat.two_pow_pos g
  have e1 : 2 ^ (g + d) * H / 2 ^ g = 2 ^ d * H := by rw [pow_add, mul_assoc, Nat.mul_div_cancel_left _ G]
  rw [Nat.mul_div_cancel_left _ (by decide), pow_add, mul_assoc, mul_left_comm, mul_comm, Nat.mul_le_mul_left_iff G, mul_comm] at fit
  obtain ⟨l, e2⟩ : ∃ l, lg (16 * J) = 4 + l := Nat.exists_eq_add_of_le (by
    rw [← Nat.pow_le_pow_iff_right one_lt_two]; have := lt_lg (show 15 < 16 * J by omega); omega)
  have e3 : ∀ x < J, x < 2 ^ l := fun x k => by have := lt_lg (show 16 * x < 16 * J by omega); rw [e2, pow_add] at this; omega
  rw [ev1, conj1_eq, zero_add, e1, e2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  generalize 128 - i = e
  let f := fun x => ∑ u ∈ range 16, ∑ i ∈ range 200, ∑ b ∈ range 8, DB[8 * u + b]! * (eqN (r[·]!) 4 u * (if x < J then eqN (r[4 + ·]!) l x else 0) *
    U[8 * i + b]!) ^ 2 ^ e * cellT (g + d) eY y h ((200 * (x / (2 ^ d * H)) + i) / 2 ^ g) (2 ^ g * (x % (2 ^ d * H)) + (200 * (x / (2 ^ d * H)) + i) % 2 ^ g)
  rw [sum_mul_range, sum_congr rfl (g := f) fun x k => sum_congr rfl fun u m => by
      rw [show 1600 = 8 * 200 from rfl, sum_mul_range, eqN_add, show 2 ^ 4 = 16 from rfl, mod_of (mem_range.mp m), div_of (mem_range.mp m),
        if_pos (mem_range.mp k)]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b n => by rw [mod_of (mem_range.mp n), div_of (mem_range.mp n)],
    sum_subset (range_mono fit) fun x _ k => by simp [f, mt mem_range.mpr k], sum_mul_range, sum_eq]
  refine sum_congr rfl fun p hp => ?_
  rw [dotAt_eq, dotAt_eq, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hp hx
  simp only [f, zero_add]
  rw [mod_of hx, div_of hx, sum_comm, sum_mul, pw_get, tab_get _ hx, tab_get _ (by nlinarith), eqt_N _ (Nat.mod_lt _ (Nat.two_pow_pos d)),
    ite_congr rfl (fun k => eqt_N _ (e3 _ k)) fun _ => rfl]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have m := Nat.mod_lt (200 * p + i) G
  rw [tab_get _ hi, tab_get _ (by omega), eqt_N _ m, dotAt_eq, sum_comm, sum_mul, sum_mul, cellT, eqN_add, pow_add, Nat.mod_mul_right_mod, mod_of m,
    Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, div_of m]
  refine sum_congr rfl fun b hb => ?_
  rw [zero_add, tab_get _ (mem_range.mp hb), sum_eq, sum_mul, sum_mul, sum_mul, pw_get]
  refine sum_congr rfl fun u hu => ?_
  rw [pw_get, eqt_N _ (mem_range.mp hu), mul_pow, mul_pow]; ring
noncomputable def Eqn.wt (E : Eqn) (yp : V) (i : ℕ) : F := E.c * (eqN (yp[·]!) E.f (i % 2 ^ E.f) * aeval E.x (Xp (i / 2 ^ E.f)))
theorem Eqn.wt_eq (E : Eqn) (yp : V) {n i} (f : E.f ≤ n) (h : i < 2 ^ n) : E.wt yp i = E.c * tenN (E.p yp) (E.q yp) n i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le f
  rw [Eqn.wt, tenN_add, Xp_eq (n := d) (Nat.div_lt_of_lt_mul (pow_add 2 _ _ ▸ h)), map_prod]
  congr 2
  · exact tenN_congr _ fun b l => by simp [Eqn.p, Eqn.q, l, CharTwo.sub_eq_add]
  · exact prod_congr rfl fun b _ => by split <;> simp [Eqn.p, Eqn.q, sb_eq]
theorem evUp_eq {nw lm H : ℕ} {Q : List Eqn} (hf : ∀ E ∈ Q, 2 ^ E.f ≤ 4 * nw) (yp sg eY y h : V) :
    evUp nw lm H yp Q sg eY y h = ∑ i ∈ range 4, sg[i]! * ∑ J ∈ range nw,
      (∑ j ∈ range 4, THS[j]! * (Q.map fun E => E.wt yp (4 * J + j)).sum ^ (2 ^ 32) ^ (4 - i)) *
      cellT lm eY y h (J / (2 ^ lm * H)) (J % (2 ^ lm * H)) := by
  have M := Nat.two_pow_pos lm
  have t := Nat.div_add_mod nw (2 ^ lm)
  have t' := Nat.mod_lt nw M
  have n1 := lt_lg (nw / 2 ^ lm).lt_succ_self
  have e : ∀ (x : F), ∀ i ∈ range 4, x ^ (2 ^ 32) ^ (4 - i) = x ^ 2 ^ (32 * ((4 - i) % 4)) := fun x i m => by
    rw [← pow_mul]; rcases i with _ | i
    · exact (F.card ▸ FiniteField.pow_card x).trans (pow_one x).symm
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [evUp, ← List.foldl_map (g := (· + ·)), ← List.sum_eq_foldl, sum_congr rfl fun i m => by simp only [e _ i m]; rfl]
  generalize lg (nw / 2 ^ lm + 1) = tb at *
  generalize nw / 2 ^ lm = nf at *
  induction Q with
  | nil => simp
  | cons E Q ih =>
    simp only [List.map_cons, List.sum_cons, add_pow_char_pow]
    rw [ih fun x m => hf x (.tail _ m), sum_eq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_add THS[_]!, sum_add_distrib, add_mul, mul_add sg[i]!]
    congr 1
    generalize 32 * ((4 - i) % 4) = e
    have b : 4 * nw < 2 ^ (2 + lm + tb) := by rw [pow_add, pow_add]; nlinarith
    have f := ((Nat.pow_lt_pow_iff_right one_lt_two).mp ((hf E (.head _)).trans_lt b)).le
    generalize hp : tab (2 + lm + tb) (fun b => if b < E.f then _ else _) = p
    generalize hq : tab (2 + lm + tb) _ = q
    have w : ∀ n < 2 ^ (2 + lm + tb), E.wt yp n ^ 2 ^ e = E.c.frob e * tenN (p[·]!) (q[·]!) (2 + (lm + tb)) n := fun n l => by
      rw [E.wt_eq yp f l, mul_pow, tenN_pow, frob_eq, ← add_assoc]
      congr 1; refine tenN_congr _ fun b l => ?_
      rw [← hp, ← hq, tab_get _ l, tab_get _ l, frob_eq, frob_eq]
      refine ⟨?_, rfl⟩
      split; exacts [rfl, by simp [Eqn.p, *]]
    have k : ∀ s ≤ nf, ∀ u < 2 ^ lm, (∑ j ∈ range 4, THS[j]! * E.wt yp (4 * (2 ^ lm * s + u) + j) ^ 2 ^ e) *
        cellT lm eY y h ((2 ^ lm * s + u) / (2 ^ lm * H)) ((2 ^ lm * s + u) % (2 ^ lm * H)) =
        E.c.frob e * dot THS (tens (p[·]!) (q[·]!) 1 2) 4 * ((tens (fun b => p[2 + lm + b]!) (fun b => q[2 + lm + b]!) 1 tb)[s]! *
        (tab (nf + 1) fun n => if n / H < eY.size then eY[n / H]! * h[n % H]! else 0)[s]! *
        (tens (fun b => p[2 + b]! * (1 + y[b]!)) (fun b => q[2 + b]! * y[b]!) 1 lm)[u]!) := fun s hs u hu => by
      rw [cellT, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, mod_of hu, div_of hu, tens_N _ _ hu,
        tens_N _ _ (hs.trans_lt n1), tab_get _ (by omega), ite_eq_left_iff.mpr fun l => by rw [get_ge (not_lt.mp l), zero_mul], ← tenN_mul, dot_eq,
        mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [w _ (by rw [pow_add, pow_add]; nlinarith), tenN_add, tenN_add, show 2 ^ 2 = 4 from rfl, mod_of hj, div_of hj, mod_of hu, div_of hu,
        tens_N _ _ hj, eqN]
      simp only [CharTwo.sub_eq_add, add_assoc]; ring
    conv_rhs => rw [← t, sum_range_add, sum_mul_range]
    rw [sum_congr rfl fun s a => sum_congr rfl fun u b => k s (mem_range.mp a).le u (mem_range.mp b),
      sum_congr rfl fun u b => k nf le_rfl u ((mem_range.mp b).trans t'), dot_eq _ _ nf, sum_eq, sum_eq]
    simp only [← mul_sum, ← sum_mul]; ring
/-- Σ a_i X_i -/
noncomputable def nv (n : ℕ) (a : ℕ → F) : F[X] := ∑ i ∈ range n, C (a i) * (Xp i).map (algebraMap F2 F)
theorem nv_congr {n} {a b : ℕ → F} (h : ∀ i < n, a i = b i) : nv n a = nv n b := sum_congr rfl fun i m => by rw [h i (mem_range.mp m)]
theorem nv_add (n a b) : nv n (fun i => a i + b i) = nv n a + nv n b := by simp only [nv, C_add, add_mul, sum_add_distrib]
theorem nv_two (n a) : nv (2 * 2 ^ n) a = nv (2 ^ n) a + (sP n).map (algebraMap F2 F) * nv (2 ^ n) fun i => a (2 ^ n + i) := by
  rw [nv, two_mul, sum_range_add, nv, nv, mul_sum]
  congr 1; refine sum_congr rfl fun i m => ?_
  have := Xp_split 1 (mem_range.mp m)
  rw [mul_one, show Xp 1 = X by simp [Xp, sP], X_comp] at this
  rw [this, Polynomial.map_mul]; ring
theorem mulN_eq (n : ℕ) (a b : V) : nv (2 * 2 ^ n) ((mulN n a b)[·]!) = nv (2 ^ n) (a[·]!) * nv (2 ^ n) (b[·]!) := by
  induction n generalizing a b with
  | zero => simp [nv, mulN, sum_range_succ, Xp]
  | succ n ih =>
    have c : ∀ a : V, nv (2 ^ n) ((cut a (2 ^ n) (2 ^ n))[·]!) = nv (2 ^ n) fun i => a[2 ^ n + i]! := fun a => nv_congr fun i l => tab_get _ l
    have v : ∀ (a b : V) k, nv k ((vadd a b k)[·]!) = nv k (a[·]!) + nv k (b[·]!) := fun a b k =>
      (nv_congr fun i l => tab_get _ l).trans (nv_add _ _ _)
    have hA := ih a b
    have hC := ih (cut a (2 ^ n) (2 ^ n)) (cut b (2 ^ n) (2 ^ n))
    have hM := v (mulN n (vadd a (cut a (2 ^ n) (2 ^ n)) (2 ^ n)) (vadd b (cut b (2 ^ n) (2 ^ n)) (2 ^ n))) (mulN n a b) (2 * 2 ^ n)
    rw [ih, v a, v b, hA] at hM
    rw [nv_two, pow_succ', nv_two, nv_two, nv_two n (a[·]!), nv_two n (b[·]!), mulN]
    rw [nv_two] at hA hC hM
    simp only [c] at hC hM
    generalize vadd _ _ (2 * 2 ^ n) = M at *
    generalize mulN n a b = A at *
    generalize mulN n _ _ = D at *
    have g : ∀ (f1 f2 f3 f4 : ℕ → F) k, let z := tab k f1 ++ tab k f2 ++ (tab k f3 ++ tab k f4); nv k (z[·]!) = nv k f1 ∧
        nv k (fun i => z[k + i]!) = nv k f2 ∧ nv k (fun i => z[2 * k + i]!) = nv k f3 ∧ nv k (fun i => z[2 * k + (k + i)]!) = nv k f4 := fun _ _ _ _ k => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> refine nv_congr fun i l => ?_ <;>
        simp [get_append, two_mul, l, tab, l.trans_le, -Array.append_assoc]
    obtain ⟨g1, g2, g3, g4⟩ := g (A[·]!) (fun i => A[2 ^ n + i]! + M[i]! + M[2 ^ n + i]!) (fun i => M[2 ^ n + i]! + D[i]!) (fun i => D[2 ^ n + i]!) (2 ^ n)
    rw [cut, g1, g2, g3, g4, nv_add, nv_add, nv_add, sP, Polynomial.map_add, Polynomial.map_pow]
    generalize (sP n).map (algebraMap F2 F) = s at *
    have two : (2 : F[X]) = 0 := CharTwo.two_eq_zero
    linear_combination hA + s * hM + (s ^ 2 + s) * hC + (s * (nv (2 ^ n) fun i => M[2 ^ n + i]!) + s * nv (2 ^ n) (a[·]!) * nv (2 ^ n) (b[·]!) +
      s * (nv (2 ^ n) fun i => a[2 ^ n + i]!) * nv (2 ^ n) fun i => b[2 ^ n + i]!) * two
theorem horner_eq (x : F) (U : V) (n : ℕ) : horner x U n 0 = ∑ r ∈ range n, x ^ r * U[r]! := by
  have : ∀ n s, horner x U n s = s * x ^ n + ∑ r ∈ range n, x ^ r * U[r]! := fun n => by
    induction n with
    | zero => simp [horner]
    | succ n ih => intro s; rw [horner, ih, sum_range_succ]; ring
  rw [this, zero_mul, zero_add]
end ByteValidator.SealLevels

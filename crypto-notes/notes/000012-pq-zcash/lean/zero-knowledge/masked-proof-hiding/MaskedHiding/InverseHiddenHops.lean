import MaskedHiding.InverseOuterBound
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B σ Hid Wv Rc Pt Ans Rq Out : Type} [Fintype B]
  (rd1 : σ → Pt → Ans) (rd2 : σ × Hid → Pt → Ans) (K1 : σ → Rq → Law (Rc × σ)) (ν : Rq → Law Wv)
  (mv : σ → Hid → Wv → Hid) (Good : σ → ℕ → Prop) (hit : Hid → Pt → Prop)

def Kmask (s : σ × Hid) (q : Rq) : Law (Rc × σ × Hid) :=
  (K1 s.1 q).bind fun a => (ν q).map fun w => (a.1, a.2, mv a.2 s.2 w)

theorem hidSets {m P' t D : ℝ} {N : ℕ} (m0 : 0 ≤ m) (P0 : 0 ≤ P') (ht : 0 < t)
    (hG : ∀ s r q, r < N → Good s r → ((K1 s q).Pr fun a => ¬ Good a.2 (r + 1)) ≤ P')
    (hrd : ∀ s r h p, Good s r → ¬ hit h p → rd2 (s, h) p = rd1 s p)
    (hm : ∀ q s h p, ¬ hit h p → ((ν q).Pr fun w => hit (mv s h w) p) ≤ m)
    (f : Out → ℝ) (hf : ∀ o, -1 ≤ f o ∧ f o ≤ 1) (A : QAdv B Pt Ans Rq Rc Out) :
    ∀ (d T C n r : ℕ) (e : ℝ) s φ (η : Law (Hid × Vec B × Prop)), A.Total d T C n → r + n ≤ N → Good s r →
      (∀ p, (η.Pr fun ω => hit ω.1 p) ≤ r * m) → 0 < e → e + d ≤ D →
      (η.E fun ω => if ω.2.2 then A.val rd1 (fun s _ => s) K1 (fun o _ => f o) s φ
        - A.val rd2 (fun s _ => s) (Kmask K1 ν mv) (fun o _ => f o) (s, ω.1) ω.2.1
        - (D / e / t * ‖φ - ω.2.1‖ ^ 2 + t / 2 * (‖φ‖ ^ 2 + ‖ω.2.1‖ ^ 2)) else 0)
      ≤ (4 * D / t * (T * (N * m)) + 2 * (C * (N * m) + n * P')) * ‖φ‖ ^ 2 := by
  have r1 : ∀ (d : ℕ) (e : ℝ), 0 < e → e + d ≤ D → 1 ≤ D / e ∧ 0 < D := fun d e e0 le => by
    have : (0:ℝ) ≤ d := by positivity
    exact ⟨(one_le_div e0).mpr (by linarith), by linarith⟩
  have halt : ∀ (A A' : QAdv B Pt Ans Rq Rc Out) s s' (u v : Vec B) {e : ℝ}, 1 ≤ D / e →
      A.val rd1 (fun s _ => s) K1 (fun o _ => f o) s u
      - A'.val rd2 (fun s _ => s) (Kmask K1 ν mv) (fun o _ => f o) s' v
      - (D / e / t * ‖u - v‖ ^ 2 + t / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ≤ 2 * ‖u‖ ^ 2 := fun A A' s s' u v e he => by
    linarith [(QAdv.val_abs rd1 (fun s _ => s) K1 (fun o _ => hf o) A s u).2,
      (QAdv.val_abs rd2 (fun s _ => s) (Kmask K1 ν mv) (fun o _ => hf o) A' s' v).1,
      done_ineq u v ht he (f := -1) (by norm_num)]
  induction A with
  | done o =>
    intro d T C n r e s φ η _ _ _ _ he h1
    obtain ⟨x1, x2⟩ := r1 d e he h1
    refine (E_le _ (c := 0) fun ω => ?_).trans (by positivity)
    split_ifs
    · exact sub_nonpos.mpr (done_ineq _ _ ht x1 (hf o))
    · exact le_rfl
  | call p k ih =>
    intro d T C n r e s φ η ⟨C2, a1, hA⟩ hr hs hη he h1
    obtain ⟨x1, x2⟩ := r1 d e he h1
    have a1 : (C2 : ℝ) + 1 ≤ C := by simp only [if_true] at a1; exact_mod_cast a1
    have i := ih (rd1 s p) d T C2 n r e s φ (η.map fun ω => (ω.1, ω.2.1, ω.2.2 ∧ ¬ hit ω.1 p)) (hA _) hr hs
      (fun p' => by simpa only [Pr, E_map] using hη p') he h1
    have j := mul_le_mul_of_nonneg_right ((hη p).trans (mul_le_mul_of_nonneg_right
      (show (r : ℝ) ≤ N by exact_mod_cast (by omega : r ≤ N)) m0)) (show 0 ≤ 2 * ‖φ‖ ^ 2 by positivity)
    rw [E_map] at i
    rw [Pr, ← E_mul'] at j
    have l := add_le_add i j
    rw [← E_add] at l
    refine le_trans (E_mono _ fun ω => ?_) (l.trans ?_)
    · by_cases c : hit ω.1 p
      · simp only [c, not_true, and_false, if_false, if_true, zero_add, one_mul]
        split_ifs
        · exact halt _ _ _ _ _ _ x1
        · positivity
      · simp only [c, not_false_iff, and_true, if_false, zero_mul, add_zero, QAdv.val, hrd s r _ p hs c]
        exact le_of_eq (by congr)
    · have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ N * m * ‖φ‖ ^ 2 by positivity)
      linarith
  | query Q k ih =>
    intro d T C n r e s φ η ⟨d2, T2, a1, a2, hA⟩ hr hs hη he h1
    obtain ⟨x1, x2⟩ := r1 d e he h1
    have a1 : (d2 : ℝ) + 1 ≤ d := by simp only [if_true] at a1; exact_mod_cast a1
    have a2 : (T2 : ℝ) + Q.s ≤ T := by simp only [if_true] at a2; exact_mod_cast a2
    have i := ih d2 T2 C n r (e + 1) s (Q.U (rd1 s) φ)
      (η.map fun ω => (ω.1, Q.U (rd2 (s, ω.1)) ω.2.1, ω.2.2)) hA hr hs
      (fun p' => by simpa only [Pr, E_map] using hη p') (by linarith) (by linarith)
    have j : (η.E fun ω => Q.wt (rd1 s) (rd2 (s, ω.1)) φ) ≤ Q.s * (N * m) * ‖φ‖ ^ 2 := by
      refine (wt_union η Q _ _ _).trans ?_
      rw [EuclideanSpace.norm_sq_eq, mul_sum]
      refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
        ((sum_le_card_nsmul _ _ (N * m) fun p _ => ?_).trans ?_) (sq_nonneg _)
      · exact (Pr_mono _ fun ω _ c => by by_contra z; exact c (hrd s r _ p hs z)).trans ((hη p).trans
          (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ N by exact_mod_cast (by omega : r ≤ N)) m0))
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (List.toFinset_card_le _).trans (Q.len b)
    have j := mul_le_mul_of_nonneg_left j (show 0 ≤ 4 * D / t by positivity)
    simp only [E_map, LinearIsometryEquiv.norm_map] at i
    rw [← E_mul] at j
    have l := add_le_add i j
    rw [← E_add] at l
    refine le_trans (E_mono _ fun ω => ?_) (l.trans ?_)
    · have w0 := Q.wt_nonneg (rd1 s) (rd2 (s, ω.1)) φ
      split_ifs
      · obtain ⟨w, -, e2, e3⟩ := Q.diff (rd1 s) (rd2 (s, ω.1)) φ ω.2.1
        have := mul_le_mul_of_nonneg_left (sq_split he (norm_nonneg _) e3) (show 0 ≤ D / t by positivity)
        rw [e2] at this
        simp only [QAdv.val, div_eq_mul_inv] at this ⊢
        linarith
      · positivity
    · have := mul_le_mul_of_nonneg_right a2 (show 0 ≤ 4 * D / t * (N * m) * ‖φ‖ ^ 2 by positivity)
      linarith
  | meas n' M hM k ih =>
    intro d T C n r e s φ η hA hr hs hη he h1
    have := sum_le_sum fun i (_ : i ∈ univ) => ih i d T C n r e s (M i φ)
      (η.map fun ω => (ω.1, M i ω.2.1, ω.2.2)) (hA i) hr hs
      (fun p' => by simpa only [Pr, E_map] using hη p') he h1
    simp only [E_map, ← mul_sum, hM, ← E_sum] at this
    refine le_trans (le_of_eq (E_congr _ fun ω => ?_)) this
    split_ifs
    · simp only [QAdv.val, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← map_sub, hM]
    · simp
  | req q k ih =>
    intro d T C n r e s φ η ⟨n', a1, hA⟩ hr hs hη he h1
    obtain ⟨x1, x2⟩ := r1 d e he h1
    simp only [if_true] at a1
    have j := mul_le_mul_of_nonneg_right (hG s r q (by omega) hs) (show 0 ≤ 2 * ‖φ‖ ^ 2 by positivity)
    rw [Pr, ← E_mul'] at j
    refine le_trans (le_of_eq (b := (K1 s q).E fun a => (η.bind fun ω => (ν q).map fun w =>
      (mv a.2 ω.1 w, ω.2)).E fun ω => if ω.2.2 then (k a.1).val rd1 (fun s _ => s) K1 (fun o _ => f o) a.2 φ
        - (k a.1).val rd2 (fun s _ => s) (Kmask K1 ν mv) (fun o _ => f o) (a.2, ω.1) ω.2.1
        - (D / e / t * ‖φ - ω.2.1‖ ^ 2 + t / 2 * (‖φ‖ ^ 2 + ‖ω.2.1‖ ^ 2)) else 0) ?_) ?_
    · simp only [E_bind, E_map]
      rw [E_comm]
      refine E_congr _ fun ω => ?_
      split_ifs
      · simp only [E_sub, E_const, QAdv.val]
        rw [Kmask, E_bind]; simp only [E_map]
      · simp
    refine (E_mono _ (g := fun a => (4 * D / t * (T * (N * m)) + 2 * (C * (N * m) + n' * P')) * ‖φ‖ ^ 2
      + (@ite _ (¬ Good a.2 (r + 1)) (propDecidable _) 1 0) * (2 * ‖φ‖ ^ 2)) fun a => ?_).trans ?_
    · by_cases c : Good a.2 (r + 1)
      · rw [if_neg (not_not.mpr c), zero_mul, add_zero]
        refine ih a.1 d T C n' (r + 1) e a.2 φ _ (hA _) (by omega) c (fun p => ?_) he h1
        have := hη p
        simp only [Pr, E_bind, E_map] at this ⊢
        refine (E_mono _ (g := fun ω => (@ite _ (hit ω.1 p) (propDecidable _) 1 0) + m) fun ω => ?_).trans ?_
        · split_ifs with c
          · exact le_add_of_le_of_nonneg (E_le _ fun w => by split_ifs <;> norm_num) m0
          · rw [zero_add]; exact hm q a.2 ω.1 p c
        · rw [E_add, E_const]; push_cast; linarith
      · rw [if_pos c, one_mul]
        refine le_add_of_nonneg_of_le (by positivity) (E_le _ fun ω => ?_)
        split_ifs
        · exact halt _ _ _ _ _ _ x1
        · positivity
    · rw [E_add, E_const]
      have := mul_le_mul_of_nonneg_right (show (n' : ℝ) + 1 ≤ n by exact_mod_cast a1)
        (show 0 ≤ P' * ‖φ‖ ^ 2 by positivity)
      linarith

theorem hidSets_abs {m P' : ℝ} {d T C N : ℕ} (m0 : 0 ≤ m) (P0 : 0 ≤ P')
    (hG : ∀ s r q, r < N → Good s r → ((K1 s q).Pr fun a => ¬ Good a.2 (r + 1)) ≤ P')
    (hrd : ∀ s r h p, Good s r → ¬ hit h p → rd2 (s, h) p = rd1 s p)
    (hm : ∀ q s h p, ¬ hit h p → ((ν q).Pr fun w => hit (mv s h w) p) ≤ m)
    (A : QAdv B Pt Ans Rq Rc Bool) (hA : A.Total d T C N) (s h) (hs : Good s 0) (hh : ∀ p, ¬ hit h p)
    {ψ : Vec B} (hψ : ‖ψ‖ = 1) : |A.win rd1 K1 s ψ - A.win rd2 (Kmask K1 ν mv) (s, h) ψ|
      ≤ 2 * √(d * (T * (N * m))) + (C * (N * m) + N * P') := by
  have key : ∀ c : ℝ, c = 1 ∨ c = -1 → c * (A.win rd1 K1 s ψ - A.win rd2 (Kmask K1 ν mv) (s, h) ψ)
      ≤ 2 * √(d * (T * (N * m))) + (C * (N * m) + N * P') := fun c hc =>
    opt_t (by positivity) (by positivity) fun e t e0 t0 => by
      have := hidSets rd1 rd2 K1 ν mv Good hit (D := e + d) m0 P0 t0 hG hrd hm
        (fun o => 2 * c * (if o = true then 1 else 0) + -c)
        (fun o => by rcases hc with rfl | rfl <;> split_ifs <;> norm_num) A d T C N 0 e s ψ (ret (h, ψ, True))
        hA (by omega) hs (fun p => by simp [Pr, hh p]) e0 le_rfl
      simp only [E_ret, if_true, QAdv.val_aff _ _ _ fun (o : Bool) _ => if o = true then (1 : ℝ) else 0,
        sub_self, norm_zero, hψ] at this
      unfold QAdv.win
      linarith
  have a := key 1 (Or.inl rfl)
  have b := key (-1) (Or.inr rfl)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end MaskedHiding

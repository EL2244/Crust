import TowerProofs.SeededPin
import TowerProofs.ComputableVerifierSound
/-! Round lemmas of the NL front: tensor folds, top coins in steps, two variables a round, the product coins of the ring switch. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2]
theorem pr2 {C D : Type} [Fintype C] [Fintype D] (p : C → D → Prop) {b : C → Prop} {a δ : ℝ} (hb : pr b ≤ a) (h0 : 0 ≤ δ) (h : ∀ c, ¬ b c → pr (p c) ≤ δ) :
    (pr fun z : C × D => p z.1 z.2) ≤ a + δ := (pr_prod2 (p := fun z : C × D => p z.1 z.2) (b := b) h0 fun c x => by simpa only using h c x).trans (add_le_add hb le_rfl)
def mon (r : List K) : List (K × K) := r.map fun x => (1, x)
def tf (l : List (K × K)) (f : ℕ → K) : ℕ → K := l.foldl (fun f p => hf p.1 p.2 f) f
theorem tf_eq : ∀ (l : List (K × K)) (f : ℕ → K), tf l f 0 = ∑ i ∈ range (2 ^ l.length), ten l i * f i
  | [], f => by simp [tf, ten]
  | p :: l, f => by
    rw [List.length_cons, sum_pow]
    refine (tf_eq l _).trans (sum_congr rfl fun i _ => ?_)
    have a : (2 * i + 1) / 2 = i := by omega
    simp [hf, ten, a]; ring
/-- the first n coins are eq coins, the others monomial coins -/
def prs : ℕ → List K → List (K × K)
  | _, [] => []
  | n, x :: l => (if n = 0 then 1 else 1 + x, x) :: prs (n - 1) l
theorem prs_eq : ∀ (n) (l : List K), prs n l = eqP (l.take n) ++ mon (l.drop n)
  | _, [] => by simp [prs, eqP, mon]
  | 0, x :: l => by simpa [prs, eqP, mon] using prs_eq 0 l
  | n + 1, x :: l => by simpa [prs, eqP, mon] using prs_eq n l
theorem prs_app : ∀ (a b : List K) (n), prs n (a ++ b) = prs n a ++ prs (n - a.length) b
  | [], _, _ => rfl
  | x :: a, b, n => by simp [prs, prs_app a, Nat.sub_sub, add_comm]
theorem prs_nz : ∀ (m N n) (f : ℕ → K), (∃ i < 2 ^ m * N, f i ≠ 0) → (pr fun c : Fin m → K => ¬ ∃ i < N, tf (prs n (List.ofFn c)) f i ≠ 0) ≤ m / Fintype.card K
  | 0, N, n, f, h => by rw [pr_false (by simpa [prs, tf] using h)]; simp
  | m + 1, N, n, f, ⟨i, hi, h⟩ => by
    rw [← pr_equiv (Fin.consEquiv fun _ => K), Nat.cast_succ, add_comm (m : ℝ), add_div]
    refine (pr_prod2 (b := fun x => f (2 * (i / 2)) + x * (f (2 * (i / 2) + 1) + if n = 0 then 0 else f (2 * (i / 2))) = 0) (by positivity) fun x z => ?_).trans
      (add_le_add (((Deg.lin _ _).pr (Deg.const 0) fun e => h ?_).trans (by simp)) le_rfl)
    · simpa [Fin.consEquiv, List.ofFn_succ, prs, tf] using prs_nz m N (n - 1) (hf (if n = 0 then 1 else 1 + x) x f) ⟨i / 2, by rw [pow_succ', mul_assoc] at hi; omega,
        fun e => z (Eq.trans (by rw [hf]; split_ifs <;> ring) e)⟩
    · have e0 := congrFun e 0; have e1 := congrFun e 1
      simp only [zero_mul, add_zero] at e0; simp only [e0, one_mul, zero_add, ite_self, add_zero] at e1
      rcases Nat.mod_two_eq_zero_or_one i with m | m
      · rwa [show 2 * (i / 2) = i by omega] at e0
      · rwa [show 2 * (i / 2) + 1 = i by omega] at e1
def tops {m} (ct : Cell → Option (Fin m → K)) : ℕ → IP Msg Cell (List K)
  | 0 => .ret []
  | t + 1 => chal ct fun c => (tops ct t).bind fun l => .ret (List.ofFn c ++ l)
def cw (a b x y : K) (i : ℕ) : K := x ^ ((i + 1) % 3) * y ^ ((i + 1) / 3) + if i < 2 then a else if (i + 1) % 3 = 0 then b else a * b
variable (dK : Msg → ℕ → K) (c1 : Cell → Option K) (c2 : Cell → Option (K × K))
/-- padded rounds -/
def q2 : List K → K → List K → IP Msg Cell (List K × K × List K)
  | [], v, l => .ret ([], v, l)
  | [a], v, l => send 4 fun h => chal c1 fun x => .ret ([x], v + dot 2 (cw a 0 x 0) (dK h), l ++ (List.range 2).map (cw a 0 x 0))
  | a :: b :: r, v, l => send 16 fun h => chal c2 fun z => (q2 r (v + dot 8 (cw a b z.1 z.2) (dK h)) (l ++ (List.range 8).map (cw a b z.1 z.2))).bind fun o => .ret (z.1 :: z.2 :: o.1, o.2)
variable [Fintype Cell] {ε : ℝ} {c1 c2}
theorem tops_safe {m} {ct : Cell → Option (Fin m → K)} (d : Draw ε (m / Fintype.card K) ct) : ∀ t n (f : ℕ → K), (∃ i < 2 ^ (m * t), f i ≠ 0) →
    Safe ε (fun l => tf (prs n l) f 0 ≠ 0) (tops (Msg := Msg) ct t)
  | 0, _, _, h => by simpa [tops, Safe, prs, tf] using h
  | t + 1, n, f, h => safe_chal d _ (prs_nz m (2 ^ (m * t)) n f (by rwa [← pow_add, add_comm])) fun c x => (tops_safe d t (n - m) _ (not_not.mp x)).bind fun l z => by
      simpa only [Safe, prs_app, tf, List.foldl_append, List.length_ofFn] using z
theorem tops_len {m} {ct : Cell → Option (Fin m → K)} : ∀ t, Safe 0 (fun l => l.length = m * t) (tops (Msg := Msg) ct t)
  | 0 => rfl
  | t + 1 => safe_chal0 le_rfl fun c => (tops_len t).bind fun l z => by simp [Safe, z]; ring
theorem q2_len : ∀ r v l, Safe 0 (fun o => o.1.length = r.length) (q2 dK c1 c2 r v l)
  | [], _, _ => rfl
  | [_], _, _ => fun _ => safe_chal0 le_rfl fun _ => rfl
  | _ :: _ :: r, _, _ => fun _ => safe_chal0 le_rfl fun _ => (q2_len r _ _).bind fun _ z => by simp [Safe, z]
theorem rr_len {ch : ℕ → Cell → Option K} {R d} : ∀ ms v l, Safe 0 (fun o => o.2.2.length = l.length + (ms.map fun m => d * (m - 1)).sum) (rr dK ch R d ms v l)
  | [], _, _ => rfl
  | _ :: ms, _, _ => fun _ => safe_chal0 le_rfl fun _ => (rr_len ms _ _).bind fun _ z => by simp [Safe, z, add_assoc]
theorem pr_bi {h t : K → K → K} (a : ∀ y, Deg 2 (h · y)) (b : ∀ y, Deg 2 (t · y)) (c : ∀ x, Deg 2 (h x)) (d : ∀ x, Deg 2 (t x)) (n : h ≠ t) :
    (pr fun z : K × K => h z.1 z.2 = t z.1 z.2) ≤ 4 / Fintype.card K := by
  obtain ⟨x, n⟩ := Function.ne_iff.mp n
  obtain ⟨y, n⟩ := Function.ne_iff.mp n
  exact (pr2 (fun x y => h x y = t x y) ((a y).pr (b y) fun e => n (congrFun e x)) (by positivity) fun x z => (c x).pr (d x) fun e => z (congrFun e y)).trans
    (le_of_eq (by push_cast; ring))
theorem ff_x (y : K) (f j) : Deg 1 fun x => fold y (fold x f) j := (fold_deg f _).add (((fold_deg f _).sub (fold_deg f _)).cmul y)
variable (d1 : Draw ε ((2 : ℕ) / Fintype.card K) c1) (d2 : Draw ε (4 / Fintype.card K) c2)
include d1 d2
theorem q2_safe {κ : Type} (G : (κ → K) → K) (hG : ∀ f : κ → K → K, (∀ m, Deg 1 (f m)) → Deg 2 fun x => G fun m => f m x) (p : ℕ → K) : ∀ r (t : κ → ℕ → K) v l,
    v ≠ pdot l p + ∑ i ∈ range (2 ^ r.length), eqT r i * G (t · i) → Safe ε (fun o => o.2.1 ≠ pdot o.2.2 p + G fun k => mle o.1 (t k)) (q2 dK c1 c2 r v l)
  | [], t, v, l, h => by simpa [q2, Safe, eqT, mle] using h
  | [a], t, v, l, h => fun m => safe_chal d1 _ (by
      have dc : ∀ f : ℕ → K, Deg 2 fun x => ∑ i ∈ range 2, cw a 0 x 0 i * f i := fun f => Deg.sum _ fun i _ => ((((Deg.pow _).le (by omega)).mulc _).add (Deg.const _)).mulc _
      simp only [pdot_app, dot]
      refine Deg.pr ((Deg.const _).add (dc _)) (((Deg.const _).add (dc _)).add (hG _ fun k => fold_deg _ _)) fun e => h ?_
      have e0 := congrFun e 0; have e1 := congrFun e 1
      simp [sum_range_succ, cw, mle, eqT] at e0 e1 ⊢
      linear_combination (1 - a) * e0 + a * e1 - a * (dK m 0 + dK m 1 - p l.length - p (l.length + 1)) * two0 (K := K)) fun x n => n
  | a :: b :: r, t, v, l, h => fun m => safe_chal d2 _ (by
      have dx : ∀ (f : ℕ → K) y, Deg 2 fun x => ∑ i ∈ range 8, cw a b x y i * f i := fun f y => Deg.sum _ fun i _ => ((((Deg.pow _).le (by omega)).mulc _).add (Deg.const _)).mulc _
      have dy : ∀ (f : ℕ → K) x, Deg 2 fun y => ∑ i ∈ range 8, cw a b x y i * f i := fun f y => Deg.sum _ fun i m =>
        ((((Deg.pow _).le (by have := mem_range.mp m; omega)).cmul _).add (Deg.const _)).mulc _
      have z : ∀ f : ℕ → K, (1 - a) * (1 - b) * ∑ i ∈ range 8, cw a b 0 0 i * f i + a * (1 - b) * ∑ i ∈ range 8, cw a b 1 0 i * f i +
          (1 - a) * b * ∑ i ∈ range 8, cw a b 0 1 i * f i + a * b * ∑ i ∈ range 8, cw a b 1 1 i * f i = 0 := fun f => by
        simp [sum_range_succ, cw]; linear_combination (a * (f 0 + f 1) + b * (f 2 + f 5) + a * b * (f 3 + f 4 + f 6 + f 7)) * two0 (K := K)
      simp only [pdot_app, dot]
      refine pr_bi (h := fun x y => v + ∑ i ∈ range 8, cw a b x y i * dK m i) (t := fun x y => pdot l p + ∑ i ∈ range 8, cw a b x y i * p (l.length + i) +
        ∑ i ∈ range (2 ^ r.length), eqT r i * G fun k => fold y (fold x (t k)) i) (fun y => (Deg.const _).add (dx _ _))
        (fun y => ((Deg.const _).add (dx _ _)).add (Deg.sum _ fun i _ => (hG _ fun k => ff_x _ _ _).cmul _)) (fun x => (Deg.const _).add (dy _ _))
        (fun x => ((Deg.const _).add (dy _ _)).add (Deg.sum _ fun i _ => (hG _ fun k => fold_deg _ _).cmul _)) fun e => h ?_
      have e := fun x y => congrFun (congrFun e x) y
      have e0 := e 0 0; have e1 := e 1 0; have e2 := e 0 1; have e3 := e 1 1
      have q : ∀ i, (2 * i + 1) / 2 = i := fun i => by omega
      simp only [fold_zero, fold_one] at e0 e1 e2 e3
      simp only [List.length_cons, sum_pow, eqT, q, Nat.mul_mod_right, Nat.mul_add_mod, Nat.one_mod, if_true, one_ne_zero, if_false, Nat.mul_div_cancel_left _ two_pos, sum_add_distrib, mul_assoc, ← mul_sum]
      linear_combination (1 - a) * (1 - b) * e0 + a * (1 - b) * e1 + (1 - a) * b * e2 + a * b * e3 - z (dK m) + z fun i => p (l.length + i))
      fun z n => (q2_safe G hG p r (fun k => fold z.2 (fold z.1 (t k))) _ _ n).bind fun _ y => y
theorem q2_nz : ∀ r (t : ℕ → K) v l, (∃ i < 2 ^ r.length, t i ≠ 0) → Safe ε (fun o => mle o.1 t ≠ 0) (q2 dK c1 c2 r v l)
  | [], t, v, l, h => by simpa [q2, Safe, mle] using h
  | [a], t, v, l, h => fun m => safe_chal d1 _ ((fold_nz (N := 1) h).trans (by gcongr; norm_num)) fun x n => by simpa [Safe, mle] using n
  | a :: b :: r, t, v, l, h => fun m => safe_chal d2 _ ((pr2 (fun x y => ¬ ∃ i < 2 ^ r.length, fold y (fold x t) i ≠ 0) (fold_nz (N := 2 * 2 ^ r.length) (by simpa only [List.length_cons, pow_succ'] using h))
      (by positivity) fun x n => fold_nz (not_not.mp n)).trans (by rw [← add_div]; gcongr; norm_num))
      fun z n => (q2_nz r _ _ _ (not_not.mp n)).bind fun _ y => y
omit d1 d2 in
theorem sig_pr {d : K} {D : ℕ → K} (h : d ≠ 0 ∨ ∃ j < 16, D j ≠ 0) : (pr fun c : (Fin 4 → K) × (Fin 4 → K) =>
    d + ∑ j ∈ range 16, c.1 (.ofNat 4 j) * c.2 (.ofNat 4 (j / 4)) * D j = 0) ≤ 2 / Fintype.card K := by
  have e : ∀ a b : Fin 4 → K, ∑ j ∈ range 16, a (.ofNat 4 j) * b (.ofNat 4 (j / 4)) * D j = ∑ k : Fin 4, b k * (0 + ∑ i : Fin 4, a i * D (i + 4 * k)) := fun a b => by
    simp [sum_range_succ, Fin.sum_univ_four, Fin.ofNat]; ring
  simp only [e]
  rcases h with h | ⟨j, l, h⟩
  · refine pr_prod (by positivity) fun a => ?_
    dsimp only; exact (aff_pr 4 d (fun k => 0 + ∑ i : Fin 4, a i * D (i + 4 * k)) (.inl h)).trans (by gcongr; norm_num)
  · exact (pr2 (fun a b : Fin 4 → K => d + ∑ k : Fin 4, b k * (0 + ∑ i : Fin 4, a i * D (i + 4 * k)) = 0) (aff_pr 4 0 (fun i => D (i + 4 * (j / 4))) (.inr ⟨j % 4, by omega, by rwa [Nat.mod_add_div]⟩))
      (by positivity) fun a n => aff_pr 4 d (fun k => 0 + ∑ i : Fin 4, a i * D (i + 4 * k)) (.inr ⟨j / 4, by omega, n⟩)).trans (le_of_eq (by ring))
end TowerProofs

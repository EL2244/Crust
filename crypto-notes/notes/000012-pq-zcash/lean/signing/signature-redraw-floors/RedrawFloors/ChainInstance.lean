import RedrawFloors.ChainInstanceStatement
import RedrawFloors.ChainSlotBound
import RedrawFloors.MainArithmetic
import Mathlib.Data.Nat.Choose.Central
/-! Chain trees meet parts (c) to (e) of the main theorem. -/
open Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}
lemma Early.Calls.more {a : Early X Y M S} : ∀ {N N' T}, a.Calls N T → N ≤ N' → a.Calls N' T := by
  induction a with
  | late => exact fun h _ => h
  | query x k ih => exact fun h e => ⟨h.1, fun y => ih y (h.2 y) e⟩
  | sign m k ih => exact fun h e => ⟨h.1.trans e, fun y => ih y (h.2 y) (by omega)⟩
  | coin Ω L k ih => exact fun h e ω => ih ω (h ω) e
lemma EarlyR.Calls.more {a : EarlyR X Y M S} : ∀ {N N' T}, a.Calls N T → N ≤ N' → a.Calls N' T := by
  induction a with
  | late => exact fun h _ => h
  | query x k ih => exact fun h e => ⟨h.1, fun y => ih y (h.2 y) e⟩
  | sign m k ih => exact fun h e => ⟨h.1.trans e, fun y => ih y (h.2 y) (by omega)⟩
  | coin Ω L k ih => exact fun h e ω => ih ω (h ω) e
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
  {sc : Scheme X Y M R0 R SK PK S}
lemma err_le {v n W T : ℕ} (hW : (2 * v + 3) * 2 ^ n ≤ W) (hT : 1 ≤ T) :
    (T + v : ℕ) * (2 / W : ℝ) + 1 / W ≤ T * (2 : ℝ) ^ (-(n : ℝ)) := by
    have a : ((2 * v + 3) * 2 ^ n : ℝ) ≤ W := by exact_mod_cast hW
    have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have p : (0 : ℝ) < 2 ^ n := by positivity
    have v0 : (0 : ℝ) ≤ v := by positivity
    have W0 : (0 : ℝ) < W := lt_of_lt_of_le (by positivity) a
    rw [rpow_neg (by norm_num), rpow_natCast, ← div_eq_mul_inv, ← mul_div_assoc, ← add_div,
      div_le_div_iff₀ W0 p]
    push_cast
    have b : ((T + v) * 2 + 1 : ℝ) ≤ T * (2 * v + 3) := by nlinarith
    exact (mul_le_mul_of_nonneg_right b p.le).trans (by rw [mul_assoc]; gcongr)
lemma Scheme.AnyBound.level {qs v n W : ℕ} (h : sc.AnyBound qs fun T => (T + v : ℕ) * (2 / W))
    (hW : (2 * v + 3) * 2 ^ n ≤ W) : sc.LevelAny n qs := fun A T hT hA =>
  (h T A hA).trans ((le_add_of_nonneg_right (by positivity)).trans (err_le hW hT))
lemma Scheme.ForgeBound.levels {qs qs' v n W : ℕ} {err : ℕ → ℝ} (h : sc.ForgeBound qs' err) (hq : qs ≤ qs')
    (he : ∀ T, err T ≤ (T + v : ℕ) * (2 / W) + 1 / W) (hW : (2 * v + 3) * 2 ^ n ≤ W) : sc.Levels n qs := by
  have key := fun T hT => (he T).trans (err_le hW hT)
  exact fun N hN => ⟨fun A T hT hA => ((h T).1 A fun k => (hA k).more (hN.trans hq)).1.trans (key T hT),
    fun A T hT hA => ((h T).1 A fun k => (hA k).more (hN.trans hq)).2.trans (key T hT),
    fun A T hT hA => ((h T).2 A fun k => (hA k).more (hN.trans hq)).trans (key T hT)⟩
lemma Scheme.main_of {Q0 qS v q c n : ℕ} (b : sc.Bounds Q0 qS v) (a : ∀ z f ρ, sc.Acc z f ρ f) (h1 : 1 ≤ v)
    (h2 : Q0 ≤ q) (h3 : qS + v ≤ q) (h4 : n ≤ q) (h5 : q ≤ n ^ c) (h6 : 2 ^ (2 * n) ≤ Fintype.card M) :
    sc.Main c n Q0 qS v q :=
  ⟨b, h1, h2, h3, by exact_mod_cast h4, by exact_mod_cast h5, by simp [Scheme.alpha, Scheme.EW, ind_pos (a _ _ _)],
    by rw [show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring, rpow_natCast]; exact_mod_cast h6⟩
end

namespace Chain
open Tree (Balanced unif_eq)

lemma bal_equiv {Y D E : Type} [Fintype Y] [Nonempty Y] [Fintype D] [Fintype E] [Nonempty E] (e : Y ≃ D × E) :
    Balanced fun y => (e y).1 := fun d => by
  have hc : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Law.E, Law.unif, ← Finset.mul_sum]
  rw [Fintype.sum_equiv e _ (fun p => ind (p.1 = d)) fun _ => rfl, Fintype.sum_prod_type_right,
    Fintype.card_congr e]
  simp [ind]
  field_simp

structure Par (n t s m : ℕ) : Prop where
  t1 : 13 ≤ t
  ts : 600 * t ≤ s
  n1 : s * s ≤ n
  n2 : n < 4 * (s * s)
  m1 : n < t * m
  m2 : t * m ≤ n + t
  m3 : 600 * s ≤ m
  m4 : 3 * m + 1 ≤ s * s
  lg : logb 2 n ≤ 2.16 * t
  lg1 : 26 ≤ logb 2 n
  ex : 2 * n ^ 3 + 3 ≤ 2 ^ n

lemma par {n : ℕ} (h : 4 ^ 13 ≤ n) : Par n (tOf n) (2 ^ tOf n) (mOf n) := by
  have t1 : 13 ≤ tOf n := Nat.le_log_of_pow_le (by norm_num) h
  have e : ∀ t, 2 ^ t * 2 ^ t = 4 ^ t := fun t => by rw [← mul_pow]; norm_num
  have n1 : 2 ^ tOf n * 2 ^ tOf n ≤ n := e _ ▸ Nat.pow_log_le_self 4 (by omega)
  have n2 : n < 4 * (2 ^ tOf n * 2 ^ tOf n) := by
    rw [e, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have ts : ∀ t, 13 ≤ t → 600 * t ≤ 2 ^ t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih => rw [pow_succ]; omega
  have m1 : n < tOf n * mOf n := Nat.lt_mul_div_succ n (by omega)
  have m2 : tOf n * mOf n ≤ n + tOf n := by
    have := Nat.mul_div_le n (tOf n); rw [mOf, mul_add]; omega
  have ex : ∀ n, 20 ≤ n → 2 * n ^ 3 + 3 ≤ 2 ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ 2]
      have : 20 * n ^ 2 ≤ n ^ 3 := by nlinarith
      nlinarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have lg : logb 2 n ≤ ((2 * tOf n + 2 : ℕ) : ℝ) := by
    rw [logb_le_iff_le_rpow (by norm_num) n0, rpow_natCast]
    have : n ≤ 2 ^ (2 * tOf n + 2) := by rw [pow_add, two_mul, pow_add]; omega
    exact_mod_cast this
  have ts' := ts _ t1
  have t1' : (13 : ℝ) ≤ tOf n := by exact_mod_cast t1
  refine ⟨t1, ts', n1, n2, m1, m2, ?_, ?_, by push_cast at lg; linarith, ?_, ex n (by omega)⟩
  · generalize 2 ^ tOf n = s at *
    by_contra hc
    nlinarith
  · generalize 2 ^ tOf n = s at *
    nlinarith
  · rw [le_logb_iff_rpow_le (by norm_num) n0]
    have : ((4 ^ 13 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
    norm_num at this ⊢; exact this

lemma Par.cost {n t s m : ℕ} (p : Par n t s m) {w k D : ℕ} (hk : k * (w + 1) ≤ (2 * m + 3) * s) (hD : D ≤ k * (w + 1)) :
    verCost (m + 1) t (3 * t) (2 * m) D ≤ 3 * m ^ 2 * s ∧ (3 * m ^ 2 * s) ^ 2 ≤ n ^ 5 ∧
    3 + (m + 1) * (s * (k * (w + 1) + 2)) + (3 * (2 * m) * s ^ 3 + 1) + 3 * m ^ 2 * s ≤ n ^ 3 := by
  obtain ⟨t1, ts, n1, n2, m1, m2, m3, m4, -⟩ := p
  have s1 : 7800 ≤ s := by omega
  have mn : 12 * m ≤ n := by nlinarith
  have ms : 1000 * m ≤ m * m := by nlinarith
  have a0 : (m + 1) * ((2 * m + 3) * s) = (2 * (m * m) + 5 * m + 3) * s := by ring
  have a1 : (m + 1) * ((2 * m + 3) * s + s) ≤ 2 * (m * m) * s + m * m * s / 2 := by
    have : (6 * m + 4) * s * 2 ≤ m * m * s := by nlinarith
    have : (6 * m + 4) * s ≤ m * m * s / 2 := by omega
    nlinarith
  have a2 : m ^ 2 * (s * s) * 144 ≤ n ^ 3 := by
    calc _ = (12 * m) ^ 2 * (s * s) := by ring
      _ ≤ n ^ 2 * n := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have b1 : (m + 1) * (D + t + 1) ≤ (m + 1) * ((2 * m + 3) * s + s) := Nat.mul_le_mul_left _ (by omega)
    have b2 : 2 * m * (3 * t + 1) ≤ 2 * m * s := by gcongr; omega
    have b3 : (2 + 2 * m * s) * 2 ≤ m * m * s := by nlinarith
    have : 3 * m ^ 2 * s = 3 * (m * m * s) := by ring
    have : 2 * (m * m) * s = 2 * (m * m * s) := by ring
    unfold verCost; omega
  · calc _ = 9 * m ^ 2 * (m ^ 2 * (s * s)) := by ring
      _ ≤ n ^ 2 * n ^ 3 := by gcongr <;> nlinarith
      _ = _ := by ring
  · have b1 : (m + 1) * (s * (k * (w + 1) + 2)) ≤ s * ((m + 1) * ((2 * m + 3) * s + s)) := by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have b2 : s * ((m + 1) * ((2 * m + 3) * s + s)) ≤ s * (3 * (m * m * s)) := by
      refine Nat.mul_le_mul_left _ ?_
      have : 2 * (m * m) * s = 2 * (m * m * s) := by ring
      omega
    have b3 : m * s ^ 3 ≤ m ^ 2 * (s * s) := by
      calc _ = m * s * (s * s) := by ring
        _ ≤ m * m * (s * s) := by gcongr; omega
        _ = _ := by ring
    have b4 : m ^ 2 * s ≤ m ^ 2 * (s * s) := by gcongr; nlinarith
    have b5 : 4 ≤ m ^ 2 * (s * s) := by nlinarith
    nlinarith

lemma shape {n w : ℕ} {K : Type} [Fintype K] (h : 4 ^ 13 ≤ n) {enc : Val n → K → Fin (w + 1)} (hA : Anti enc) :
    Shape (fun y : Ans n => y.1) (fun y => y.2.1) (fun y => y.2.2) enc (Fintype.card K * w) (3 * mOf n + 1) := by
  have p := par h
  refine ⟨bal_equiv (Equiv.refl _), bal_equiv (Equiv.prodComm _ _ |>.trans (Equiv.prodAssoc _ _ _)),
    by convert bal_equiv (Y := Ans n) ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)) using 1; rfl,
    hA, fun x => Finset.sum_le_card_nsmul _ _ w fun g _ => Nat.le_of_lt_succ (enc x g).2, by omega, ?_, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc _ ≤ 2 ^ (2 * tOf n * mOf n) * (2 ^ tOf n * 2 ^ tOf n) ^ (2 * mOf n) := by gcongr; exact p.m4
      _ = _ := by simp only [← pow_add, ← pow_mul]; congr 1; ring
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add, ← pow_mul]
    exact le_of_eq (by congr 1; ring)

lemma Par.wide {n t s m v : ℕ} (p : Par n t s m) (hv : v ≤ n ^ 3) : (2 * v + 3) * 2 ^ n ≤ 2 ^ (2 * t * m) :=
  calc _ ≤ 2 ^ n * 2 ^ n := by gcongr; have := p.ex; omega
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by have := p.m1; nlinarith)

lemma Par.tm {n t s m : ℕ} (p : Par n t s m) : (t * m : ℝ) ≤ 1.01 * n := by
  have : 100 * (t * m) ≤ 101 * n := by have := p.m2; have := p.ts; have := p.n1; nlinarith [p.t1]
  have : (100 * (t * m) : ℝ) ≤ 101 * n := by exact_mod_cast this
  linarith

lemma Par.bitsA {n t s m : ℕ} (p : Par n t s m) :
    2 * t * m * (1 + 2 * m * (3 * t + 1) + (m + 1) * (2 * m + 3 + t)) + t * (m + 1) ≤ 5 * t * m ^ 3 := by
  have := p.m3; have := p.ts; have := p.t1
  have b1 : 100 * t ≤ m := by omega
  have b2 : 100 * (t * m) ≤ m * m := by nlinarith
  have b3 : 1000 * m ≤ m * m := by nlinarith
  have b4 : 2 * (1 + 2 * m * (3 * t + 1) + (m + 1) * (2 * m + 3 + t)) + 2 ≤ 5 * (m * m) := by nlinarith
  have b5 := Nat.mul_le_mul_left (t * m) b4
  nlinarith

lemma Par.bitsF {n t s m : ℕ} (p : Par n t s m) :
    2 * t * m * (2 + 2 * m * (2 * (3 * t) + 2) + (m + 1) * (2 * (t * (2 * m + 3)) + 1 + 2 * t + 1))
      + (t * (m + 1) + 3 * t * (2 * m)) ≤ 9 * t ^ 2 * m ^ 3 := by
  have := p.m3; have := p.ts; have := p.t1
  have b1 : 1000 ≤ m := by omega
  have b2 : 1000 * (t * m) ≤ t * (m * m) := by nlinarith
  have b3 : 13 * m ≤ t * m := by nlinarith
  have b6 : t ≤ t * m := by nlinarith
  have b4 : 2 * (2 + 2 * m * (2 * (3 * t) + 2) + (m + 1) * (2 * (t * (2 * m + 3)) + 1 + 2 * t + 1)) + 8
    ≤ 9 * (t * (m * m)) := by nlinarith
  have b5 := Nat.mul_le_mul_left (t * m) b4
  nlinarith

lemma exists_enc {n k w : ℕ} (e : (k * w + 1) * 2 ^ (2 * tOf n * mOf n) ≤ (w + 1) ^ k) :
    ∃ enc : Val n → Fin k → Fin (w + 1), Anti enc :=
  let ⟨enc, _, h, _⟩ := constSumExists w (Fin k) (Val n) (by simpa [mul_comm] using e); ⟨enc, h⟩

lemma logb_le_of {x n : ℝ} {j : ℕ} (n1 : 1 ≤ n) (x0 : 0 < x) (h : x ≤ n ^ j) : logb 2 x ≤ j * logb 2 n := by
  rw [← logb_pow]; exact logb_le_logb_of_le (by norm_num) x0 h

theorem chain_instance : ChainInstance := by
  intro n hn
  have p := par hn
  have s1 : 2 ^ tOf n - 1 + 1 = 2 ^ tOf n := Nat.sub_add_cancel Nat.one_le_two_pow
  refine ⟨exists_enc ?_, fun enc hA q c M _ _ h1 h2 h3 => ?_⟩
  · rw [s1]
    calc _ ≤ (2 ^ tOf n * 2 ^ tOf n * 2 ^ tOf n) * 2 ^ (2 * tOf n * mOf n) := by
          gcongr
          have := p.m4; have := p.m3; have := p.ts; have := p.t1
          generalize 2 ^ tOf n = s at *
          obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; nlinarith
      _ = _ := by simp only [← pow_add, ← pow_mul]; congr 1; ring
  obtain ⟨a1, -, a3, a4⟩ := chain_forge_bound _ _ _ _ _ _ _ _ M _ _ _ enc _ _ _ _ _ (shape hn hA) rfl rfl rfl
  simp only [Fintype.card_fin] at a1 a4
  obtain ⟨c1, c2, c3⟩ := p.cost (k := 2 * mOf n + 3) (w := 2 ^ tOf n - 1) (D := (2 * mOf n + 3) * (2 ^ tOf n - 1))
    (by rw [s1]) (by gcongr; omega)
  have e3 : 2 ^ (3 * tOf n) = (2 ^ tOf n) ^ 3 := by rw [← pow_mul, mul_comm]
  have n3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have v1 : ∀ a b c d e, 1 ≤ verCost a b c d e := fun _ _ _ _ _ => by unfold verCost; omega
  have cV : Fintype.card (Val n) = 2 ^ (2 * tOf n * mOf n) := by simp
  have tm := p.tm
  have lg := p.lg
  have lg1 := p.lg1
  have l1 : 1 ≤ 5 * tOf n * mOf n ^ 3 := Nat.mul_pos (by have := p.t1; omega) (by positivity)
  have key : ((5 * tOf n * mOf n ^ 3 : ℕ) : ℝ) * logb 2 n ^ 2 ≤ 30 * (n : ℝ) ^ 3 := by
    calc _ ≤ ((5 * tOf n * mOf n ^ 3 : ℕ) : ℝ) * (2.16 * tOf n) ^ 2 := by gcongr
      _ = 5 * 2.16 ^ 2 * ((tOf n : ℝ) * mOf n) ^ 3 := by push_cast; ring
      _ ≤ 5 * 2.16 ^ 2 * (1.01 * n) ^ 3 := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  refine ⟨_, _, _, 5 * tOf n * mOf n ^ 3, Scheme.main_of a1 a3 (v1 ..) ?_ ?_ (by omega) h2 h3,
    (a4 _ le_rfl).levels ?_ (fun T => le_rfl) (cV ▸ p.wide (by omega)), (Nat.pow_le_pow_left c1 2).trans c2, l1, ?_,
    key, ?_⟩
  · unfold nodeCost; rw [add_mul (mOf n)] at c3; omega
  · unfold nodeCost keyCost; rw [e3]; omega
  · rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos p.m1.le
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (le_of_eq_of_le (by ring) p.bitsA)
  · have N1 : (4 : ℝ) ^ 13 ≤ n := by exact_mod_cast hn
    have V1 : (1 : ℝ) ≤ verCost (mOf n + 1) (tOf n) (3 * tOf n) (2 * mOf n) ((2 * mOf n + 3) * (2 ^ tOf n - 1)) := by
      exact_mod_cast v1 ..
    have V2 : (verCost (mOf n + 1) (tOf n) (3 * tOf n) (2 * mOf n) ((2 * mOf n + 3) * (2 ^ tOf n - 1)) : ℝ) ≤ n ^ 3 := by
      exact_mod_cast (by omega)
    have L1 : (1 : ℝ) ≤ (5 * tOf n * mOf n ^ 3 : ℕ) := by exact_mod_cast l1
    have Q1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega)
    have Q2 : (q : ℝ) ≤ n ^ c := by exact_mod_cast h2
    generalize (verCost _ _ _ _ _ : ℝ) = v at *
    generalize ((5 * tOf n * mOf n ^ 3 : ℕ) : ℝ) = l at *
    have e1 := exp_one_lt_d9
    have e0 := exp_pos 1
    have b1 : logb 2 (exp 1 + exp 1 * v * n / l) ≤ (5 : ℕ) * logb 2 n := logb_le_of (by linarith) (by positivity) (by
      have : exp 1 * v * n / l ≤ 3 * n ^ 3 * n := (div_le_self (by positivity) L1).trans (by gcongr; linarith)
      have : (1 : ℝ) ≤ n ^ 4 := one_le_pow₀ (by linarith)
      nlinarith)
    have b2 : logb 2 (q * v) ≤ (c + 3 : ℕ) * logb 2 n := logb_le_of (by linarith) (by positivity) (by
      rw [pow_add]; gcongr)
    have b3 : 0 ≤ logb 2 (q * v) := logb_nonneg (by norm_num) (by nlinarith)
    push_cast at b1 b2
    calc _ ≤ l * (5 * logb 2 n) * ((c + 3) * logb 2 n) := by gcongr
      _ = 5 * (c + 3) * (l * logb 2 n ^ 2) := by ring
      _ ≤ 5 * (c + 3) * (30 * n ^ 3) := by gcongr
      _ = _ := by ring

theorem fixed_instance : FixedInstance := by
  intro n hn
  have p := par hn
  have k0 : 0 < kOf n := Nat.mul_pos (by have := p.t1; omega) (by omega)
  have ks : kOf n * (1 + 1) ≤ (2 * mOf n + 3) * 2 ^ tOf n := by
    have := p.ts; rw [kOf, mul_comm (tOf n), mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, fun enc lst hA hl q c M _ _ h1 h2 h3 => ?_⟩
  · obtain ⟨enc, hA⟩ := exists_enc (n := n) (k := kOf n) (w := 1) (by
      calc _ ≤ (2 ^ tOf n * 2 ^ tOf n * 2 ^ tOf n) * 2 ^ (2 * tOf n * mOf n) := by
            gcongr
            have := p.m4; have := p.m3; have := p.ts; have := p.t1
            generalize 2 ^ tOf n = s at *
            nlinarith
        _ = _ := by simp only [← pow_add, kOf]; congr 1; ring)
    have : Nonempty (Fin (kOf n)) := ⟨⟨0, k0⟩⟩
    obtain ⟨lst, hl⟩ := listsExist 1 (kOf n) _ (Fin (2 * kOf n + 1)) _ enc (fun x => by
      simpa using (shape hn hA).depth x) (by simp; omega)
    exact ⟨enc, lst, hA, hl⟩
  obtain ⟨a1, a0, -, a3, a4⟩ :=
    chain_fixed_bound _ _ _ _ _ _ _ _ _ M _ _ _ enc lst _ _ _ _ _ (shape hn hA) hl rfl rfl rfl
  simp only [Fintype.card_fin] at a1 a4
  obtain ⟨c1, c2, c3⟩ := p.cost (k := kOf n) (w := 1) (D := kOf n * 1) ks (by omega)
  have e3 : 2 ^ (3 * tOf n) = (2 ^ tOf n) ^ 3 := by rw [← pow_mul, mul_comm]
  have n3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have v1 : ∀ a b c d e, 1 ≤ verCost a b c d e := fun _ _ _ _ _ => by unfold verCost; omega
  have cV : Fintype.card (Val n) = 2 ^ (2 * tOf n * mOf n) := by simp
  have tm := p.tm
  have lg := p.lg
  have lg1 := p.lg1
  have l1 : 1 ≤ 9 * tOf n ^ 2 * mOf n ^ 3 := by have := p.t1; exact Nat.mul_pos (by positivity) (by positivity)
  have key : ((9 * tOf n ^ 2 * mOf n ^ 3 : ℕ) : ℝ) * logb 2 n ≤ 30 * (n : ℝ) ^ 3 := by
    calc _ ≤ ((9 * tOf n ^ 2 * mOf n ^ 3 : ℕ) : ℝ) * (2.16 * tOf n) := by gcongr
      _ = 9 * 2.16 * ((tOf n : ℝ) * mOf n) ^ 3 := by push_cast; ring
      _ ≤ 9 * 2.16 * (1.01 * n) ^ 3 := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  refine ⟨_, _, _, 9 * tOf n ^ 2 * mOf n ^ 3, Scheme.main_of a1 a3 (v1 ..) ?_ ?_ (by omega) h2 h3,
    (a4 _ le_rfl).levels ?_ (fun T => le_rfl) (cV ▸ p.wide (by omega)), a0, l1, ?_, key, ?_⟩
  · unfold nodeCost; rw [add_mul (mOf n)] at c3; omega
  · unfold nodeCost keyCost; rw [e3]; omega
  · rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos p.m1.le
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (le_of_eq_of_le (by unfold kOf; ring) p.bitsF)
  · have N1 : (4 : ℝ) ^ 13 ≤ n := by exact_mod_cast hn
    have L1 : (1 : ℝ) ≤ (9 * tOf n ^ 2 * mOf n ^ 3 : ℕ) := by exact_mod_cast l1
    have Q1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega)
    have Q2 : (q : ℝ) ≤ n ^ c := by exact_mod_cast h2
    generalize ((9 * tOf n ^ 2 * mOf n ^ 3 : ℕ) : ℝ) = l at *
    have n0 : (0 : ℝ) < n ^ 3 := by positivity
    have b2 : logb 2 (q * l / n) ≤ (c + 3 : ℕ) * logb 2 n := logb_le_of (by linarith) (by positivity) (by
      have : l ≤ n ^ 3 * n := by nlinarith
      rw [div_le_iff₀ (by linarith), pow_add, mul_assoc]; gcongr)
    push_cast at b2
    calc _ ≤ l * ((c + 3) * logb 2 n) := by gcongr
      _ = (c + 3) * (l * logb 2 n) := by ring
      _ ≤ (c + 3) * (30 * n ^ 3) := by gcongr
      _ = _ := by ring

lemma word_nontrivial {b : ℕ} (hb : 0 < b) : Nontrivial (Word b) :=
  ⟨fun _ => false, fun _ => true, fun e => by simpa using congrFun e ⟨0, hb⟩⟩

lemma central (j : ℕ) : 4 ^ (j + 1) ≤ 4 * (j + 1) * (2 * (j + 1) - 1).choose (j + 1) := by
  have a := Nat.four_pow_le_two_mul_self_mul_centralBinom (j + 1) (Nat.succ_pos _)
  have b : (j + 1).centralBinom = 2 * (2 * (j + 1) - 1).choose (j + 1) := by
    rw [Nat.centralBinom, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.choose_succ_succ', Nat.add_sub_cancel,
      ← Nat.choose_symm_half, two_mul ((2 * j + 1).choose (j + 1))]
  rw [b] at a
  exact a.trans_eq (by ring)

theorem slot_instance : SlotInstance := by
  refine ⟨fun n hn => ?_, fun ε e0 => ?_⟩
  · have p := par hn
    have := p.t1; have := p.ts; have := p.n1; have := p.n2
    have tn : 600 * tOf n ≤ n := by nlinarith
    have e4 : 2 ^ (2 * tOf n + 4) = 16 * (2 ^ tOf n * 2 ^ tOf n) := by ring
    refine ⟨?_, fun enc lst hA hD hl q c M _ _ h1 h2 h3 => ?_⟩
    · obtain ⟨enc, hA, hD⟩ := sumKShort (k1 n) (w1 n) (Val1 n)
        (le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by rw [k1]; omega)) (Nat.le_pow_clog (by norm_num) _)) (by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        refine Nat.le_of_mul_le_mul_left (le_trans ?_ (show 4 ^ k1 n ≤ 4 * k1 n * (2 * k1 n - 1).choose (k1 n) from central _)) (show 0 < 4 * k1 n by positivity)
        calc _ ≤ 2 ^ (2 * tOf n + 4) * (2 * 2 ^ (n + 2 * tOf n + 4)) := Nat.mul_le_mul_right _ (by rw [e4, k1]; omega)
          _ ≤ _ := by
            rw [← pow_succ', ← pow_add, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
            exact Nat.pow_le_pow_right two_pos (by rw [k1]; omega))
      obtain ⟨lst, hl⟩ := listsExist _ (k1 n) _ (Fin (2 * k1 n)) _ enc (fun x => (hD x).le) (by simp; omega)
      exact ⟨enc, lst, hA, hD, hl⟩
    have := word_nontrivial (b := n + 2 * tOf n + 4) (by omega)
    obtain ⟨a1, a2, a3, a4, a5⟩ := (slot_forge_bound _ _ _ _ M id enc (k1 n) (k1 n)
      (fun d => by convert unif_eq d; rfl) hA (fun x => (hD x).le) (by simp)).2 _ lst hl
    have kn : 10 * k1 n ≤ 6 * n := by rw [k1]; omega
    have k2 : 5 ≤ k1 n := by rw [k1]; omega
    have k3 : w1 n ≤ 2 * k1 n := Nat.clog_le_of_le_pow (by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    have k4 : k1 n * (w1 n + 1) ≤ k1 n * (2 * k1 n + 1) := Nat.mul_le_mul_left _ (by omega)
    have wd : (2 * (k1 n + 2) + 3) * 2 ^ n ≤ Fintype.card (Val1 n) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [add_assoc n, pow_add 2 n, mul_comm, e4]
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨⟨_, _, _, Scheme.main_of a1 a3 (by omega) (by nlinarith) (by nlinarith) (by nlinarith) h2 h3⟩,
      a4.levels le_rfl (fun T => le_add_of_nonneg_right (by positivity)) wd, a5.level wd, a2, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right two_pos ?_
      calc _ = (n + 2 * tOf n + 4) * (2 * k1 n + 3) := by ring
        _ ≤ (n + 5 * tOf n) * (n + 5 * tOf n) := Nat.mul_le_mul (by omega) (by rw [k1]; omega)
        _ = _ := by ring
  · obtain ⟨j, hj⟩ := exists_nat_ge (1 / ε)
    refine ⟨4 ^ (15 * j + 13), fun n hn => ?_⟩
    have p := par ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hn)
    have t1 : 15 * j + 13 ≤ tOf n := Nat.le_log_of_pow_le (by norm_num) hn
    have := p.ts; have := p.n1
    have a : 15 * j * tOf n ≤ n ∧ 600 * tOf n ≤ n := by
      generalize 2 ^ tOf n = s at *
      have : s ≤ s * s := by nlinarith
      have : tOf n * tOf n ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      exact ⟨by nlinarith, by omega⟩
    have a1 : (15 * j * tOf n : ℝ) ≤ n := by exact_mod_cast a.1
    have a2 : (600 * tOf n : ℝ) ≤ n := by exact_mod_cast a.2
    have t0 : (0 : ℝ) ≤ tOf n := by positivity
    rw [div_le_iff₀ e0] at hj
    have b : 15 * (tOf n : ℝ) ≤ ε * n := by nlinarith [mul_le_mul_of_nonneg_left a1 e0.le]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)]

theorem slot_adaptive_instance : SlotAdaptiveInstance := by
  intro n hn enc hA q c M _ _ h1 h2 h3
  have p := par hn
  have := p.t1; have := p.ts; have := p.n1; have := p.m1; have := p.m2; have := p.m3
  have s1 : 2 ^ tOf n - 1 + 1 = 2 ^ tOf n := Nat.sub_add_cancel Nat.one_le_two_pow
  have := word_nontrivial (b := 2 * tOf n * mOf n) (by nlinarith)
  obtain ⟨a1, a3, a4, a5⟩ := (slot_forge_bound _ _ _ _ M id enc _ (2 * mOf n + 3)
    (fun d => by convert unif_eq d; rfl) hA (shape hn hA).depth (by simp)).1
  simp only [Fintype.card_fin, s1] at a1 a4 a5
  have b : (2 * mOf n + 3) * (2 ^ tOf n - 1) ≤ (2 * mOf n + 3) * 2 ^ tOf n := by gcongr; omega
  have b' : 2 * ((2 * mOf n + 3) * 2 ^ tOf n) + 6 ≤ n ^ 2 := by
    have : 12 * mOf n ≤ n := by nlinarith
    have : 2 ^ tOf n ≤ n := by nlinarith
    have : (2 * mOf n + 3) * 4 ≤ n := by omega
    nlinarith
  have n2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have n3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine ⟨⟨_, _, _, Scheme.main_of a1 a3 (by omega) (by omega) (by omega) (by omega) h2 h3⟩,
    a4.levels le_rfl (fun T => le_add_of_nonneg_right (by positivity)) ?_, a5.level ?_,
    2 * tOf n * mOf n * (2 * mOf n + 5), ?_, ?_⟩
  · simpa using p.wide (by omega)
  · simpa using p.wide (by omega)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
    exact le_of_eq (by congr 1; ring)
  · have tm := p.tm
    have m1 : (1000 : ℝ) ≤ mOf n := by exact_mod_cast (by omega)
    calc _ ≤ 2 * tOf n * mOf n * (2.01 * mOf n) * (2.16 * (tOf n : ℝ)) := by
          have := p.lg; have := p.lg1
          simp only [Nat.cast_mul, Nat.cast_add (2 * mOf n), Nat.cast_ofNat]; gcongr; linarith
      _ = 2 * 2.01 * 2.16 * ((tOf n : ℝ) * mOf n) ^ 2 := by ring
      _ ≤ 2 * 2.01 * 2.16 * (1.01 * n) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (n : ℝ)]

theorem range_top : RangeTop := fun K => by
  obtain ⟨e0, h⟩ : ∃ e0 : ℕ, K ≤ e0 := exists_nat_ge K
  refine ⟨4 ^ (e0 + 13), fun n hn => ?_⟩
  have p := par ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hn)
  have t1 : e0 + 13 ≤ tOf n := Nat.le_log_of_pow_le (by norm_num) hn
  have := p.ts; have := p.n1
  have a : 3 * (e0 * tOf n) ≤ n ∧ e0 ≤ n := by
    generalize 2 ^ tOf n = s at *
    have : s ≤ s * s := by nlinarith
    have : e0 * (3 * tOf n) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    exact ⟨by nlinarith, by omega⟩
  have a1 : (3 * (e0 * tOf n) : ℝ) ≤ n := by exact_mod_cast a.1
  have a2 : (e0 : ℝ) ≤ n := by exact_mod_cast a.2
  have := p.lg; have := p.lg1
  refine ⟨h.trans a2, ?_, by rw [rpow_natCast]; push_cast; rfl⟩
  rw [Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one (by norm_num), mul_one]
  calc _ ≤ e0 * (3 * (tOf n : ℝ)) := by gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) (tOf n)]
    _ ≤ _ := by linarith
end Chain
end PlainSigFloors
#print axioms PlainSigFloors.Chain.chain_instance
#print axioms PlainSigFloors.Chain.fixed_instance
#print axioms PlainSigFloors.Chain.slot_instance
#print axioms PlainSigFloors.Chain.slot_adaptive_instance
#print axioms PlainSigFloors.Chain.range_top

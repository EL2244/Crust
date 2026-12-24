import RedrawFloors.MainArithmetic
import RedrawFloors.ShortSignatureForms
/-! Parts (c), (d) and (e) of the main theorem. -/
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

def LateR.toE : LateR X Y M S → Late X Y M S
  | .giveup => .giveup
  | .out m s => .out m s
  | .query x k => .query x fun y => (k y).toE
  | .sample x k => .sample x fun y => (k y).toE
  | .rewind _ _ _ => .giveup
  | @LateR.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).toE

def EarlyR.toE : EarlyR X Y M S → Early X Y M S
  | .late a => .late a.toE
  | .query x k => .query x fun y => (k y).toE
  | .sign m k => .sign m fun s => (k s).toE
  | @EarlyR.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).toE

lemma LateR.toE_calls : ∀ (t : LateR X Y M S) (T : ℕ), t.Calls T → t.toE.Calls T
  | .giveup, _, _ => trivial
  | .out _ _, _, _ => trivial
  | .query _ k, _, h => ⟨h.1, fun y => (k y).toE_calls _ (h.2 y)⟩
  | .sample _ k, _, h => ⟨h.1, fun y => (k y).toE_calls _ (h.2 y)⟩
  | .rewind _ _ _, _, _ => trivial
  | @LateR.coin _ _ _ _ _ _ _ k, _, h => fun ω => (k ω).toE_calls _ (h ω)

lemma EarlyR.toE_calls : ∀ (t : EarlyR X Y M S) (N N' T : ℕ), N ≤ N' → t.Calls N T → t.toE.Calls N' T
  | .late a, _, _, _, _, h => a.toE_calls _ h
  | .query _ k, _, _, _, n, h => ⟨h.1, fun y => (k y).toE_calls _ _ _ n (h.2 y)⟩
  | .sign _ k, _, _, _, n, h => ⟨h.1.trans n, fun y => (k y).toE_calls _ _ _ (by omega) (h.2 y)⟩
  | @EarlyR.coin _ _ _ _ _ _ _ k, _, _, _, n, h => fun ω => (k ω).toE_calls _ _ _ n (h ω)

lemma EarlyR.Calls.monoN : ∀ {t : EarlyR X Y M S} {n n' a : ℕ}, t.Calls n a → n ≤ n' → t.Calls n' a
  | .late _, _, _, _, h, _ => h
  | .query _ _, _, _, _, h, hab => ⟨h.1, fun y => EarlyR.Calls.monoN (h.2 y) hab⟩
  | .sign _ _, _, _, _, h, hab => ⟨h.1.trans hab, fun y => EarlyR.Calls.monoN (h.2 y) (by omega)⟩
  | @EarlyR.coin _ _ _ _ _ _ _ _, _, _, _, h, hab => fun ω => EarlyR.Calls.monoN (h ω) hab

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma winLate_toE (pk : PK) (ms : List M) : ∀ (t : LateR X Y M S) f tab, t.NoRew →
    sc.winLateR (sc.verPay pk) ms t f tab = sc.winLate pk ms t.toE f
  | .giveup, _, _, _ => rfl
  | .out m s, f, _, _ => by
      simp only [winLateR, LateR.toE, winLate, verPay]
      by_cases h : m ∈ ms <;> simp [h, ind]
  | .query x k, f, tab, h => winLate_toE pk ms (k (f x)) f tab (h _)
  | .sample x k, f, tab, h => by
      simp only [winLateR, LateR.toE, winLate]
      exact congrArg _ (funext fun y => winLate_toE pk ms (k y) _ _ (h y))
  | .rewind _ _ _, _, _, h => h.elim
  | @LateR.coin _ _ _ _ _ _ _ k, f, tab, h => by
      simp only [winLateR, LateR.toE, winLate]
      exact congrArg _ (funext fun ω => winLate_toE pk ms (k ω) _ _ (h ω))

lemma winEarly_toE (sk : SK) (pk : PK) (f : X → Y) : ∀ (t : EarlyR X Y M S) ms, t.NoRew →
    sc.winEarlyR (sc.verPay pk) sk f t ms = sc.winEarly sk pk f t.toE ms
  | .late a, ms, h => sc.winLate_toE pk ms a f [] h
  | .query x k, ms, h => winEarly_toE sk pk f (k (f x)) ms (h _)
  | .sign m k, ms, h => by
      simp only [winEarlyR, EarlyR.toE, winEarly]
      exact congrArg _ (funext fun r => winEarly_toE sk pk f _ _ (h _))
  | @EarlyR.coin _ _ _ _ _ _ _ k, ms, h => by
      simp only [winEarlyR, EarlyR.toE, winEarly]
      exact congrArg _ (funext fun ω => winEarly_toE sk pk f _ _ (h ω))

variable [Fintype S]

def Cap (lam : ℝ) (qs : ℕ) (nr : Prop) : Prop :=
  ∀ (N : ℕ) (T p : ℝ), N ≤ qs → sc.Forges sc.verPay N T p nr → p ≤ (T + 1) * 2 ^ (-lam)

lemma Level.cap {lam qs} (h : sc.Level lam qs) : sc.Cap lam qs True := by
  rintro N T p hN ⟨A, T', h1, h2, h3, h4⟩
  have := h (fun k => (A k).toE) (T' + 1) (by omega) fun k =>
    (A k).toE_calls N qs _ hN ((h2 k).mono (by omega))
  have e : sc.advR sc.verPay A = sc.adv fun k => (A k).toE := by
    simp only [advR, adv, sc.winEarly_toE _ _ _ _ _ (h3 trivial _)]
  rw [e] at h4
  refine h4.trans (this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  push_cast; linarith

lemma LevelR.cap {lam qs} (h : sc.LevelR lam qs) : sc.Cap lam qs False := by
  rintro N T p hN ⟨A, T', h1, h2, -, h4⟩
  have := h A (T' + 1) (by omega) fun k => ((h2 k).mono (by omega)).monoN hN
  refine h4.trans (this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  push_cast; linarith

set_option maxHeartbeats 1000000 in
/-- At every affordable scale the level forces a large cost. -/
lemma scales {η lam e w : ℝ} {c v q r qs : ℕ} {nr : Prop} (cap : sc.Cap lam qs nr) (η0 : 0 < η)
    (η1 : η ≤ 1 / 20) (L : Large η (6 * c + 14) lam) (X1 : (6 * c + 14) * log lam ≤ η * log qs)
    (X2 : log qs ≤ lam * log 2) (X3 : (1 : ℝ) < qs) (hv : 1 ≤ v) (vq : v ≤ q) (hq : (q : ℝ) ≤ lam ^ c)
    (r2 : 2 ≤ r) (hr : (r : ℝ) ≤ lam ^ (2 * c + 5)) (hM : (2 : ℝ) ^ (2 * lam) ≤ Fintype.card M)
    (hw : 0.3 ≤ w) (he : e ≤ budget (1 - η) lam) (cost : ℕ → ℝ → ℝ) (cost0 : ∀ j g, 0 < g → 0 ≤ cost j g)
    (F : ∀ (j n : ℕ) (γ γ2 h : ℝ), n = 2 * q * (1 * r ^ j) → γ2 = γ * log 2 - log (v * r) → 0 < γ2 →
      cost j γ2 ≤ (1 - η) * h → sc.Assembled sc.verPay n v q (n * r / 2) γ (1 - η) h e w nr) :
    ∃ (J : ℕ) (A x : ℝ), 1 ≤ J ∧ x ≤ log qs ∧ (1 - η) * log qs ≤ x ∧
      lam * log 2 - (6 * c + 14) * log lam ≤ A ∧ A ≤ log (budget (1 - η) lam / (20 * v ^ 2)) ∧
      A ≤ lam * log 2 ∧ (J - 1) * log r ≤ x ∧ x - (6 * c + 14) * log lam ≤ J * log r ∧
      ∀ j < J, 0 < A - j * log r ∧ (1 - 3 * η) * (lam * log 2) + 2 * log 2 ≤ cost j (A - j * log r) := by
  obtain ⟨Lu, Ld, Ll⟩ := L
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  have big : 2000 / η ≤ 100 / η ^ 2 := by
    rw [div_le_div_iff₀ η0 (by positivity)]; nlinarith only [η0, η1]
  have big' : (40000 : ℝ) ≤ 2000 / η := by rw [le_div_iff₀ η0]; linarith
  have lamη : 2000 ≤ lam * η := (div_le_iff₀ η0).1 (big.trans Ll)
  have l1 : 40000 ≤ lam := by linarith
  have u1 : 40000 ≤ log lam := by linarith
  have c0 : (0 : ℝ) ≤ c := by positivity
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have vq' : (v : ℝ) ≤ q := by exact_mod_cast vq
  have q1 : (1 : ℝ) ≤ q := by linarith
  have r2' : (2 : ℝ) ≤ r := by exact_mod_cast r2
  set s := lam * log 2 with hs
  set D := (6 * c + 14) * log lam with hD
  set a := 1 - η with ha
  have a0 : 0.95 ≤ a := by linarith
  set W := budget a lam with hW
  have W0 : 0 < W := by rw [hW, budget]; positivity
  have Ws : W ≤ 2 ^ lam := by
    rw [hW, budget, div_le_iff₀ (by linarith)]
    nlinarith only [rpow_pos_of_pos two_pos lam, l1, mul_pos η0 (rpow_pos_of_pos two_pos lam), ha]
  have ηs : 1000 ≤ η * s := by nlinarith only [lamη, l2, hs]
  have Ds : D ≤ η * s / 2000 := by nlinarith only [Ld, ηs, η1]
  have s0 : 0 < s := by positivity
  have η2 : η * s ≤ s / 20 := by nlinarith only [η1, s0]
  have as : a * s = s - η * s := by rw [ha]; ring
  have rl : 20 ≤ 4 * r * lam * r := by
    have : 2 * 1 ≤ r * lam := mul_le_mul r2' (by linarith) zero_le_one (by linarith)
    nlinarith only [this, r2', l1]
  have cu : 0 ≤ c * log lam := by positivity
  have a1 : a ≤ 1 := by linarith
  set ρ := log (r : ℝ) with hρ
  have ρ0 : 0 < ρ := log_pos (by linarith)
  set z := 4 * q * r * lam * v * r / a with hz
  have z0 : 0 < z := by positivity
  have p1 : 1 ≤ lam ^ c := one_le_pow₀ (by linarith)
  have zl : z ≤ lam ^ (6 * c + 12) := by
    have : z = (4 / a) * q * r * lam * v * r := by rw [hz]; ring
    rw [this, show lam ^ (6 * c + 12) = lam * lam ^ c * lam ^ (2 * c + 5) * lam * lam ^ c * lam ^ (2 * c + 5) by ring]
    have : 4 / a ≤ lam := by rw [div_le_iff₀ (by linarith)]; nlinarith only [l1, a0]
    have := vq'.trans hq
    gcongr
  have z20 : 20 * (v : ℝ) ^ 2 ≤ z := by
    rw [hz, le_div_iff₀ (by linarith)]
    have b2 := mul_le_mul vq' rl (by norm_num) (by linarith)
    have b3 := mul_le_mul_of_nonneg_right b2 (show (0 : ℝ) ≤ v by linarith)
    have b4 := mul_le_of_le_one_right (show 0 ≤ 20 * (v : ℝ) ^ 2 by positivity) a1
    linarith
  have A1 := log_budget (m := 6 * c + 12) (a := a) (by linarith) (by linarith) z0 zl
  set A := log (W / z) with hA
  have A1' : s - D ≤ A := by push_cast at A1; rw [hD]; linarith
  have B1 := log_budget (m := c + 1) (a := a) (z := 3 * q) (lam := lam) (by linarith) (by linarith) (by positivity)
    (by rw [pow_succ]; nlinarith only [hq, p1, l1])
  have B2 : s - D ≤ log (W / (3 * q)) := by push_cast at B1; rw [hD]; linarith
  have lq : log (2 * q) ≤ D := by
    have := log_le_log (by positivity) (show 2 * (q : ℝ) ≤ lam ^ (c + 1) by rw [pow_succ]; nlinarith only [hq, p1, l1])
    rw [log_pow] at this; push_cast at this; rw [hD]; linarith
  have lq0 : 0 ≤ log (2 * (q : ℝ)) := log_nonneg (by linarith)
  set x := min (log qs) (a * s) with hx
  have x1 : x ≤ log qs := min_le_left _ _
  have x2 : x ≤ a * s := min_le_right _ _
  have X0 : 0 < log (qs : ℝ) := log_pos X3
  have x3 : a * log qs ≤ x := le_min (mul_le_of_le_one_left X0.le a1) (mul_le_mul_of_nonneg_left X2 (by linarith))
  have y0 : 0 ≤ (x - log (2 * q)) / ρ := div_nonneg (by
    have : η * log qs ≤ log qs / 20 := by nlinarith only [η1, X0]
    rw [ha] at x3; linarith) ρ0.le
  have j1 := Nat.floor_le y0
  have j2 := Nat.lt_floor_add_one ((x - log (2 * q)) / ρ)
  rw [le_div_iff₀ ρ0] at j1
  rw [div_lt_iff₀ ρ0] at j2
  refine ⟨⌊(x - log (2 * q)) / ρ⌋₊ + 1, A, x, by omega, x1, x3, A1',
    log_le_log (by positivity) (div_le_div_of_nonneg_left W0.le (by positivity) z20), ?_,
    by push_cast; linarith, by push_cast; linarith, fun j hj => ?_⟩
  · have := log_le_log (by positivity) ((div_le_self W0.le (show 1 ≤ z by nlinarith only [z20, v1])).trans Ws)
    rwa [log_rpow two_pos] at this
  have hj' : (j : ℝ) ≤ ⌊(x - log (2 * q)) / ρ⌋₊ := by exact_mod_cast Nat.lt_succ_iff.1 hj
  have j3 : j * ρ ≤ x - log (2 * q) := (mul_le_mul_of_nonneg_right hj' ρ0.le).trans j1
  have g0 : 0 < A - j * ρ := by linarith
  refine ⟨g0, ?_⟩
  set n := 2 * q * (1 * r ^ j) with hn
  have P0 : (0 : ℝ) < r ^ j := by positivity
  have P1 : (1 : ℝ) ≤ r ^ j := one_le_pow₀ (by linarith)
  have eP : exp (j * ρ) = r ^ j := by rw [exp_nat_mul, hρ, exp_log (by linarith)]
  have en : (n : ℝ) = 2 * q * r ^ j := by rw [hn]; push_cast; ring
  have nq : n ≤ qs := by
    have : (n : ℝ) ≤ qs := by
      rw [en, ← eP, ← exp_log (show (0 : ℝ) < 2 * q by positivity), ← exp_add, ← exp_log (show (0 : ℝ) < qs by linarith)]
      exact exp_le_exp.2 (by linarith)
    exact_mod_cast this
  set γ := (A - j * ρ + log (v * r)) / log 2 with hγ
  have eγ : γ * log 2 = A - j * ρ + log (v * r) := div_mul_cancel₀ _ (by linarith)
  have eG : (2 : ℝ) ^ γ = W / z / r ^ j * (v * r) := by
    rw [rpow_def_of_pos two_pos, mul_comm (log 2), eγ, exp_add, exp_sub, eP, hA, exp_log (by positivity),
      exp_log (by positivity)]
  have nv : n * v ≤ W := by
    have : exp (j * ρ) ≤ exp A := exp_le_exp.2 (by linarith)
    rw [eP, hA, exp_log (by positivity), le_div_iff₀ z0] at this
    refine le_trans ?_ this
    have b : 2 * q * v ≤ z := by
      rw [hz, le_div_iff₀ (by linarith)]
      have b2 := mul_le_mul_of_nonneg_left rl (show (0 : ℝ) ≤ q * v by positivity)
      have b3 := mul_le_of_le_one_right (show 0 ≤ 2 * (q : ℝ) * v by positivity) a1
      have b4 : (0 : ℝ) ≤ q * v := by positivity
      linarith
    have b5 := mul_le_mul_of_nonneg_left b P0.le
    rw [en]; linarith
  have n1 : (1 : ℝ) ≤ n := by rw [en]; nlinarith only [q1, P1]
  have n2 : (n : ℝ) ≤ n * v := le_mul_of_one_le_right (by linarith) v1
  set h := cost j (A - j * ρ) / a with hh
  have eh : a * h = cost j (A - j * ρ) := mul_div_cancel₀ _ (by linarith)
  have h0 : 0 ≤ h := div_nonneg (cost0 _ _ g0) (by linarith)
  have key : log (W / (3 * q)) < h + 1 := by
    by_contra hc
    obtain ⟨t1, t2, t3, t4⟩ := tries_fit (lam := lam) (a := a) (by linarith) (by linarith) (by linarith) q1 h0 (not_lt.1 hc)
    have G := F j n γ _ h rfl (by rw [eγ]; ring) g0 eh.ge (h + 1) _ (Or.inl ⟨rfl, rfl⟩) (by
      refine le_trans ?_ hM
      rw [two_mul lam, rpow_add two_pos]
      exact mul_le_mul (by linarith) (by linarith) (exp_pos _).le (by positivity))
    refine level_clash (lam := lam) (a := a) (by linarith) (by linarith) h0 t3 ?_
      (mul_le_mul_of_nonneg_right hw (by positivity)) (cap _ _ _ nq G)
    have pl : 4 * (n * r / 2) * (2 : ℝ) ^ γ / (a / (h + 1)) ≤ W := by
      have : 4 * (n * r / 2) * (2 : ℝ) ^ γ / (a / (h + 1)) = W * ((h + 1) / lam) := by
        rw [eG, en, hz]; field_simp
      rw [this]
      exact mul_le_of_le_one_right W0.le ((div_le_one (by linarith)).2 t3)
    linarith
  rw [← eh]
  have := mul_le_mul_of_nonneg_left (show s - D - 1 ≤ h by linarith) (show 0 ≤ a by linarith)
  have := mul_le_of_le_one_left (show 0 ≤ D + 1 by linarith) a1
  linarith
end Scheme

/-- from nats to bits -/
lemma to_bits {ε η lam Q l E lq : ℝ} (h8 : 8 * η ≤ ε) (l0 : 0 ≤ lam) (X0 : 0 ≤ log Q) (X2 : log Q ≤ lam * log 2)
    (h : (1 - 8 * η) * (lam * log 2) * log Q * (lam * log 2 - log Q / 2) ≤ l * log 2 * E * lq) :
    (1 - ε) * lam * logb 2 Q * (lam - logb 2 Q / 2) ≤ l * (E / log 2) * (lq / log 2) := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have P : 0 ≤ (lam * log 2) * log Q * (lam * log 2 - log Q / 2) :=
    mul_nonneg (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 - 8 * η by linarith) P
  refine le_of_mul_le_mul_right ?_ (show 0 < log 2 ^ 3 by positivity)
  have e1 : (1 - ε) * lam * logb 2 Q * (lam - logb 2 Q / 2) * log 2 ^ 3
      = (1 - ε) * ((lam * log 2) * log Q * (lam * log 2 - log Q / 2)) := by rw [logb]; field_simp
  have e2 : l * (E / log 2) * (lq / log 2) * log 2 ^ 3 = l * log 2 * E * lq := by field_simp
  rw [e1, e2]; linarith

/-- ln (k z/η) ≤ (1 + η) ln z for k ≤ 20 and z ≥ lam -/
lemma log_loss {η D0 lam z y : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 20) (L : Large η D0 lam) (hz : lam ≤ z) (y0 : 0 < y)
    (hy : y ≤ 20 * z / η) : log y ≤ (1 + η) * log z := by
  have p : 0 < 100 / η ^ 2 := by positivity
  have l0 : 0 < lam := p.trans_le L.lam
  have a := log_le_log y0 hy
  rw [show 20 * z / η = 20 / η * z by ring, log_mul (by positivity) (by linarith)] at a
  have b := log_le_sub_one_of_pos (show 0 < 20 / η by positivity)
  have c := mul_le_mul_of_nonneg_left (L.u.trans (log_le_log l0 hz)) η0.le
  have d : η * (100 / η ^ 2) = 5 * (20 / η) := by field_simp; norm_num
  have : 0 < 20 / η := by positivity
  linarith

set_option maxHeartbeats 1000000 in
theorem main_c : MainC := by
  intro ε c hε
  obtain ⟨η, η0, η1, η2⟩ := eta_pick hε
  have c0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨K, -, K2, K3⟩ := large (D0 := 6 * c + 14) η0 (by linarith)
  refine ⟨K, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc Q0 qS v q qs lam l hm hR hL hl hS
  have L := K3 lam hR.1
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  have big : 20 / η ≤ 100 / η ^ 2 := by rw [div_le_div_iff₀ η0 (by positivity)]; nlinarith only [η0, η1]
  have big' : (400 : ℝ) ≤ 20 / η := by rw [le_div_iff₀ η0]; linarith
  have l1 : 400 ≤ lam := by linarith [L.lam]
  have u1 : 400 ≤ log lam := by linarith [L.u]
  obtain ⟨X1, X2, X3⟩ := hR.nats η0 K2 (by linarith) (by linarith)
  have vq : v ≤ q := by have := hm.run; omega
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hm.ver
  have vq' : (v : ℝ) ≤ q := by exact_mod_cast vq
  have q1 := hm.low
  have qv : lam ≤ q * v := q1.trans (le_mul_of_one_le_right (by positivity) v1)
  set r := ⌈2 * q * v / η⌉₊ with hr
  have r1 : 2 * q * v / η ≤ r := Nat.le_ceil _
  have r0 : 2 * (q : ℝ) * v ≤ 2 * q * v / η := le_div_self (by positivity) η0 (by linarith)
  have r3 : (r : ℝ) ≤ 20 * (q * v) / η := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (q : ℝ) * v / η by positivity)
    have e : 20 * ((q : ℝ) * v) / η = 10 * (2 * q * v / η) := by ring
    linarith
  have p1 : 1 ≤ lam ^ c := one_le_pow₀ (by linarith)
  have r4 : (r : ℝ) ≤ lam ^ (2 * c + 5) := by
    refine r3.trans ?_
    rw [show 20 * ((q : ℝ) * v) / η = 20 / η * q * v by ring,
      show lam ^ (2 * c + 5) = lam ^ 5 * lam ^ c * lam ^ c by ring]
    have : 20 / η ≤ lam ^ 5 := (big.trans L.lam).trans (le_self_pow₀ (by linarith) (by norm_num))
    have := hm.poly
    have := vq'.trans hm.poly
    gcongr
  obtain ⟨ζ, w, z0, z1, z2⟩ := sc.redraw_floor Q0 qS v q 1 r l η hm.bounds hm.ver hm.run hS le_rfl
    (by simpa using hm.gen) η0 (by rw [hm.complete]; linarith) hr
  rw [hm.complete] at z1 z2
  set θ := l / (lam * v) with hθ
  have θ0 : 0 < θ := by positivity
  have c1 : 0 ≤ log (1 + 1 / θ) := log_nonneg (le_add_of_nonneg_right (by positivity))
  obtain ⟨J, A, x, J1, x1, x2, A1, -, A3, J2, J3, H⟩ := sc.scales (e := 0) (w := 0.38 * 1) (Scheme.Level.cap sc hL) η0 η1
    L X1 X2 X3 hm.ver vq hm.poly (by exact_mod_cast (show (2 : ℝ) ≤ r by linarith)) r4 hm.msgs (by norm_num)
    (by unfold budget; have : 0 < 1 - η := by linarith
        positivity)
    (fun j g => (ζ j + 2) / g * log (1 + 1 / θ) + θ * w j + 2 * log 2)
    (fun j g g0 => by have := (z0 j).1; have := (z0 j).2; positivity)
    fun j n γ γ2 h a b c d => z2 j n γ γ2 θ h a b c θ0 d
  have el : log (exp 1 + exp 1 * v * lam / l) = 1 + log (1 + 1 / θ) := by
    rw [show exp 1 + exp 1 * v * lam / l = exp 1 * (1 + 1 / θ) by rw [hθ]; field_simp,
      log_mul (by positivity) (by positivity), log_exp]
  have ρ0 : 0 < log (r : ℝ) := log_pos (by linarith)
  have E1 : 1 + log (1 + 1 / θ) ≤ (6 * c + 14) * log lam := by
    have a : 1 / θ ≤ lam * lam ^ c := by
      rw [hθ, one_div_div]
      exact (div_le_self (by positivity) hl).trans (mul_le_mul_of_nonneg_left (vq'.trans hm.poly) (by linarith))
    have := log_le_log (by positivity) (show 1 + 1 / θ ≤ lam ^ (c + 2) by
      have b := mul_le_mul_of_nonneg_left p1 (show 0 ≤ lam by linarith)
      rw [pow_add]; nlinarith only [a, b, l1])
    have cu : 0 ≤ c * log lam := by positivity
    rw [log_pow] at this; push_cast at this; linarith
  obtain ⟨-, fin⟩ := sum_scales (lb := l * log 2) (B := (1 - 3 * η) * (lam * log 2)) (E := 1 + log (1 + 1 / θ))
    η0 η1 (by nlinarith only [l1, l2]) X2 x1 x2 X1 L.d A1 le_rfl ρ0 J1 J2 J3 (by linarith) E1 (by
      have a : ∀ j ∈ range J, (1 - 3 * η) * (lam * log 2) * (A - j * log r)
          ≤ (ζ j + 2) * log (1 + 1 / θ) + lam * log 2 * θ * w j := fun j hj => by
        obtain ⟨g0, g1⟩ := H j (mem_range.1 hj)
        have g2 : A - j * log r ≤ lam * log 2 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ρ0.le]
        set g := A - j * log r
        have b1 := mul_le_mul_of_nonneg_right (show (1 - 3 * η) * (lam * log 2)
          ≤ (ζ j + 2) / g * log (1 + 1 / θ) + θ * w j by linarith) g0.le
        have b2 : ((ζ j + 2) / g * log (1 + 1 / θ) + θ * w j) * g = (ζ j + 2) * log (1 + 1 / θ) + g * (θ * w j) := by
          field_simp
        have b3 := mul_le_mul_of_nonneg_right g2 (mul_nonneg θ0.le (z0 j).2)
        linarith
      rw [mul_sum]
      refine (sum_le_sum a).trans ?_
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have b1 := mul_le_mul_of_nonneg_right (show ∑ i ∈ range J, ζ i + J * 2 ≤ l * log 2 + 3 + 2 * J by
        linarith [(z1 J).1]) c1
      have b2 := mul_le_mul_of_nonneg_left (z1 J).2 (show 0 ≤ lam * log 2 * θ by positivity)
      have b3 : lam * log 2 * θ * (1 * v) = l * log 2 := by rw [hθ]; field_simp
      have : (0 : ℝ) ≤ J := by positivity
      linarith)
  have := to_bits η2 (by linarith) (log_nonneg X3.le) X2 (fin _ (log_loss η0 η1 L qv (by linarith) r3))
  rwa [← el] at this

set_option maxHeartbeats 1000000 in
theorem main_d : MainD := by
  intro ε c hε
  obtain ⟨η, η0, η1, η2⟩ := eta_pick hε
  have c0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨K, -, K2, K3⟩ := large (D0 := 6 * c + 14) η0 (by linarith)
  refine ⟨K, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc Q0 qS v q qs lam l hm hR hL hdq hl hS
  have L := K3 lam hR.1
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  have big : 20 / η ≤ 100 / η ^ 2 := by rw [div_le_div_iff₀ η0 (by positivity)]; nlinarith only [η0, η1]
  have big' : (400 : ℝ) ≤ 20 / η := by rw [le_div_iff₀ η0]; linarith
  have l1 : 400 ≤ lam := by linarith [L.lam]
  have u1 : 400 ≤ log lam := by linarith [L.u]
  obtain ⟨X1, X2, X3⟩ := hR.nats η0 K2 (by linarith) (by linarith)
  have vq : v ≤ q := by have := hm.run; omega
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hm.ver
  have vq' : (v : ℝ) ≤ q := by exact_mod_cast vq
  have q1 := hm.low
  rcases le_total (lam ^ 3) l with l4 | l4
  · have b0 : 0 ≤ logb 2 (qs : ℝ) := logb_nonneg (by norm_num) X3.le
    have b1 : logb 2 (qs : ℝ) ≤ lam := by rw [logb, div_le_iff₀ (by linarith)]; exact X2
    have b2 : 1 ≤ logb 2 (q * l / lam) := by
      rw [le_logb_iff_rpow_le (by norm_num) (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)), rpow_one,
        le_div_iff₀ (by linarith)]
      have : lam ≤ lam ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith only [this, l4, q1, l1]
    have b3 : 0 ≤ lam * logb 2 qs * (lam - logb 2 qs / 2) := mul_nonneg (by positivity) (by linarith)
    have b4 : logb 2 qs * (lam - logb 2 qs / 2) ≤ lam * lam := mul_le_mul b1 (by linarith) (by linarith) (by linarith)
    have b5 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ lam by linarith)
    have b6 := le_mul_of_one_le_right (show 0 ≤ l by linarith) b2
    linarith [mul_nonneg hε.le b3]
  have p1 : 1 ≤ lam ^ c := one_le_pow₀ (by linarith)
  set W := budget (1 - η) lam with hW
  have W0 : 0 < W := by
    have : 0 < 1 - η := by linarith
    rw [hW, budget]; positivity
  have G1 := log_budget (lam := lam) (a := 1 - η) (z := 20 * v ^ 2) (m := 2 * c + 1) (by linarith) (by linarith)
    (by positivity) (by
      rw [show lam ^ (2 * c + 1) = lam * (lam ^ c) ^ 2 by ring]
      have := vq'.trans hm.poly
      gcongr; linarith)
  rw [← hW] at G1
  set γ0 := log (W / (20 * v ^ 2)) / log 2 + 1 with hγ0
  have eγ : (γ0 - 1) * log 2 = log (W / (20 * v ^ 2)) := by rw [hγ0]; field_simp; ring
  have G2 : lam * log 2 / 2 ≤ (γ0 - 1) * log 2 := by
    have := L.d
    have : η ^ 2 * (lam * log 2) ≤ lam * log 2 := mul_le_of_le_one_left (by positivity) (by nlinarith only [η0, η1])
    have cu : 0 ≤ c * log lam := by positivity
    have : 0 ≤ lam * log 2 := by positivity
    push_cast at G1; linarith
  have G3 : lam / 2 ≤ γ0 - 1 := le_of_mul_le_mul_right (by linarith) (show 0 < log 2 by linarith)
  have eG : (2 : ℝ) ^ γ0 = W / (10 * v ^ 2) := by
    rw [rpow_def_of_pos two_pos, show log 2 * γ0 = (γ0 - 1) * log 2 + log 2 by ring, eγ, exp_add,
      exp_log (by positivity), exp_log two_pos]; field_simp; ring
  have G4 : 1 ≤ (2 : ℝ) ^ γ0 := one_le_rpow (by norm_num) (by linarith)
  set m := max 1 ((sc.alpha * (l + 2) + 1) * log 2 / ((γ0 - 1) * log 2)) with hmx
  have em : (sc.alpha * (l + 2) + 1) * log 2 / ((γ0 - 1) * log 2) = (l + 3) / (γ0 - 1) := by
    have : γ0 - 1 ≠ 0 := by linarith
    rw [hm.complete]; field_simp; ring
  have m1 : 1 ≤ m := le_max_left _ _
  have m2 : ∀ t, 1 ≤ t → l + 3 ≤ t * (lam / 2) → m ≤ t := fun t a b => max_le a (by
    rw [em, div_le_iff₀ (by linarith)]
    exact b.trans (mul_le_mul_of_nonneg_left G3 (by linarith)))
  set r := ⌈2 * q * m / η⌉₊ with hr
  have r1 : 2 * q * m / η ≤ r := Nat.le_ceil _
  have qm : lam ≤ q * m := q1.trans (le_mul_of_one_le_right (by positivity) m1)
  have r0 : 2 * (q : ℝ) * m ≤ 2 * q * m / η := le_div_self (by positivity) η0 (by linarith)
  have r3 : ∀ t, m ≤ t → (r : ℝ) ≤ 4 * (q * t) / η := fun t ht => by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (q : ℝ) * m / η by positivity)
    have e : 2 * (2 * q * m / η) ≤ 4 * ((q : ℝ) * t) / η := by
      rw [show 2 * (2 * q * m / η) = 4 * ((q : ℝ) * m) / η by ring]; gcongr
    linarith
  have l5 : lam ≤ lam ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have r4 : (r : ℝ) ≤ lam ^ (2 * c + 5) := by
    refine (r3 _ (m2 (lam ^ 3) (by linarith) (by nlinarith only [l4, l5, l1]))).trans ?_
    rw [show 4 * ((q : ℝ) * lam ^ 3) / η = 4 / η * q * lam ^ 3 * 1 by ring,
      show lam ^ (2 * c + 5) = lam ^ 2 * lam ^ c * lam ^ 3 * lam ^ c by ring]
    have : 4 / η ≤ lam ^ 2 := (div_le_div_of_nonneg_right (by norm_num) η0.le).trans
      ((big.trans L.lam).trans (le_self_pow₀ (by linarith) (by norm_num)))
    have := hm.poly
    gcongr
  obtain ⟨ζ, w, z0, z1, z2⟩ := sc.redraw_floor_form Q0 qS v q 1 r l η γ0 _ hm.bounds hdq hm.ver hm.run hS le_rfl
    (by simpa using hm.gen) η0 (by rw [hm.complete]; linarith) (by linarith) rfl hr
  rw [hm.complete] at z1 z2
  obtain ⟨J, A, x, J1, x1, x2, A1, A2, -, J2, J3, H⟩ := sc.scales (e := v * (8 * v * 2 ^ γ0 + 2)) (w := 0.3 * 1)
    (Scheme.LevelR.cap sc hL) η0 η1
    L X1 X2 X3 hm.ver vq hm.poly (by exact_mod_cast (show (2 : ℝ) ≤ r by linarith)) r4 hm.msgs (by norm_num)
    (by
      have a : (v : ℝ) * (8 * v * 2 ^ γ0 + 2) ≤ 10 * v ^ 2 * 2 ^ γ0 := by
        nlinarith only [mul_le_mul v1 G4 zero_le_one (by linarith), v1]
      refine a.trans (le_of_eq ?_)
      rw [eG, ← hW]; field_simp)
    (fun j g => ((ζ j + 2) / g + w j + 2) * log 2)
    (fun j g g0 => by have := (z0 j).1; have := (z0 j).2; positivity) z2
  rw [← hW, ← eγ] at A2
  have ρ0 : 0 < log (r : ℝ) := log_pos (by linarith)
  obtain ⟨fin0, fin⟩ := sum_scales (lb := l * log 2) (B := (1 - 3 * η) * (lam * log 2)) (E := log 2)
    η0 η1 (by nlinarith only [l1, l2]) X2 x1 x2 X1 L.d A1 le_rfl ρ0 J1 J2 J3 (by linarith) (by linarith [mul_nonneg c0 (show 0 ≤ log lam by linarith)]) (by
      have a : ∀ j ∈ range J, (1 - 3 * η) * (lam * log 2) * (A - j * log r)
          ≤ (ζ j + (γ0 - 1) * log 2 * w j + 2) * log 2 := fun j hj => by
        obtain ⟨g0, g1⟩ := H j (mem_range.1 hj)
        have g2 : A - j * log r ≤ (γ0 - 1) * log 2 := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ρ0.le]
        set g := A - j * log r
        have b1 := mul_le_mul_of_nonneg_right (show (1 - 3 * η) * (lam * log 2)
          ≤ ((ζ j + 2) / g + w j) * log 2 by linarith) g0.le
        have b2 : ((ζ j + 2) / g + w j) * log 2 * g = (ζ j + 2 + g * w j) * log 2 := by field_simp
        have b3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g2 (z0 j).2) (show 0 ≤ log 2 by linarith)
        linarith
      rw [mul_sum]
      refine (sum_le_sum a).trans ?_
      rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [z1 J]) (by linarith))
  have l6 : lam ^ 2 / 5 ≤ l := by
    refine le_of_mul_le_mul_right ?_ (show 0 < log 2 ^ 2 by positivity)
    linarith
  have l8 : lam ≤ l := by nlinarith only [l6, l1]
  have l7 : 1 ≤ l / lam := (one_le_div (by linarith)).2 l8
  have r5 := r3 _ (m2 (4 * (l / lam)) (by linarith) (by
    rw [show 4 * (l / lam) * (lam / 2) = 2 * l by field_simp; ring]; linarith))
  have := to_bits η2 (by linarith) (log_nonneg X3.le) X2 (fin _ (log_loss (z := q * l / lam) η0 η1 L
    (by rw [mul_div_assoc]; exact q1.trans (le_mul_of_one_le_right (by positivity) l7)) (by linarith) (r5.trans (by
      rw [mul_div_assoc (q : ℝ)]
      exact div_le_div_of_nonneg_right (by
        have : 0 ≤ q * (l / lam) := by positivity
        linarith) η0.le))))
  rwa [div_self (by linarith), mul_one] at this

theorem main_e : MainE := by
  intro ε c hε
  obtain ⟨η, η0, η1, η2⟩ := eta_pick hε
  have c0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨K, -, -, K3⟩ := large (D0 := 3 * c + 3) η0 (by linarith)
  refine ⟨K, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ _ sc Q0 qS v q lam L hm hK hL hdq hS
  have La := K3 lam hK
  have l2 := log_two_gt_d9
  have big : 20 / η ≤ 100 / η ^ 2 := by rw [div_le_div_iff₀ η0 (by positivity)]; nlinarith only [η0, η1]
  have big' : (400 : ℝ) ≤ 20 / η := by rw [le_div_iff₀ η0]; linarith
  have l1 : 400 ≤ lam := by linarith [La.lam]
  have lη : 20 ≤ lam * η := (div_le_iff₀ η0).1 (big.trans La.lam)
  have q1 := hm.low
  have run : (qS : ℝ) + v ≤ q := by exact_mod_cast hm.run
  have q0 : (0 : ℝ) < q := by linarith
  have t1 : logb 2 (10 * ((q : ℝ) + qS + v) / sc.alpha) ≤ (c + 1) * log lam / log 2 := by
    rw [hm.complete, div_one, logb]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have := log_le_log (by positivity) (show 10 * ((q : ℝ) + qS + v) ≤ lam ^ (c + 1) by
      rw [pow_succ]; nlinarith [hm.poly])
    rw [log_pow] at this; push_cast at this; exact this
  have t2 : 3 * ((c + 1) * log lam / log 2) ≤ η * lam := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have : η ^ 2 * (lam * log 2) ≤ η * (lam * log 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have : 0 ≤ η * (lam * log 2) := by positivity
    nlinarith [La.d]
  have H := sc.verifier_floor_level q qS v L lam ⟨fun r => (hm.bounds.gen r).mono hm.gen, hm.bounds.sign, hm.bounds.ver⟩
    hdq hS (by exact_mod_cast (show (2 : ℝ) ≤ q by linarith)) (by rw [hm.complete]; norm_num)
    (le_trans (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hm.msgs)
    (fun A T a b => by rw [div_eq_mul_inv, ← rpow_neg (by norm_num)]; exact hL A T a b) (by nlinarith)
  have t3 : logb 2 (10 / sc.alpha) ≤ 4 := by
    rw [hm.complete, div_one, logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
  have t4 := pow_le_pow_left₀ (show 0 ≤ (1 - η) * lam by nlinarith)
    (show (1 - η) * lam ≤ lam - 3 * logb 2 (10 * ((q : ℝ) + qS + v) / sc.alpha) by linarith) 2
  have t5 := mul_le_mul_of_nonneg_right η2 (sq_nonneg lam)
  nlinarith [sq_nonneg (η * lam)]
end PlainSigFloors
#print axioms PlainSigFloors.main_c
#print axioms PlainSigFloors.main_d
#print axioms PlainSigFloors.main_e

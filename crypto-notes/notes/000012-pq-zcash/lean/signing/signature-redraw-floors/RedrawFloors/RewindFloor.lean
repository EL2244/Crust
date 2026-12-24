import RedrawFloors.FairColouring
import Mathlib.Analysis.Complex.ExponentialBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

lemma EarlyR.Calls.mono : ∀ {t : EarlyR X Y M S} {n a b : ℕ}, t.Calls n a → a ≤ b → t.Calls n b
  | .late _, _, _, _, h, hab => LateR.Calls.mono h hab
  | .query _ _, _, _, _, h, hab => ⟨h.1.trans hab, fun y => EarlyR.Calls.mono (h.2 y) (by omega)⟩
  | .sign _ _, _, _, _, h, hab => ⟨h.1, fun y => EarlyR.Calls.mono (h.2 y) hab⟩
  | @EarlyR.coin _ _ _ _ _ _ _ _, _, _, _, h, hab => fun ω => EarlyR.Calls.mono (h ω) hab

lemma split_s {a s : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    1 ≤ 1 / a ^ s * a ^ n + (2 : ℝ) ^ s * (1 / 2) ^ n := by
  have a0 : 0 < a := by linarith
  have h1 : 0 < a ^ s := Real.rpow_pos_of_pos a0 s
  rcases le_total s n with h | h
  · have := Real.rpow_le_rpow_of_exponent_le ha h
    rw [Real.rpow_natCast] at this
    have h2 : 1 ≤ 1 / a ^ s * a ^ n := by rw [one_div, ← div_eq_inv_mul, one_le_div h1]; exact this
    have : 0 ≤ (2 : ℝ) ^ s * (1 / 2) ^ n := by positivity
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) h
    rw [Real.rpow_natCast] at this
    have h2 : 1 ≤ (2 : ℝ) ^ s * (1 / 2) ^ n := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]; exact this
    have : 0 ≤ 1 / a ^ s * a ^ n := by positivity
    linarith

def askAll {β : Type} : List X → (List Y → β) → Q X Y β
  | [], k => .ret (k [])
  | x :: l, k => .ask x fun y => askAll l fun ys => k (y :: ys)
lemma askAll_run {β : Type} (f : X → Y) : ∀ (l : List X) (k : List Y → β),
    (askAll l k).run f = k (l.map f) ∧ (askAll l k).calls f = l
  | [], _ => ⟨rfl, rfl⟩
  | x :: l, k => by simp [askAll, Q.run, Q.calls, askAll_run f l]
lemma askAll_depth {β : Type} : ∀ (l : List X) (k : List Y → β), (askAll l k).Depth l.length
  | [], _ => trivial
  | _ :: l, _ => ⟨by simp, fun _ => askAll_depth l _⟩

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
  [Fintype PK] [Fintype S]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

theorem verifier_floor : sc.KeySigLenFloor := by
  intro Q0 qS v L γ δ hb hdq hc hQ hγ d0 d1 hM
  obtain ⟨f0⟩ := (Law.pi sc.μ).nonempty
  have hQ' : (2 : ℝ) ≤ Q0 := by exact_mod_cast hQ
  have hl : 0 < Real.logb 2 (Q0 : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  set Vc : PK → M → S → Finset X := fun k m s => ((sc.Ver k m s).calls f0).toFinset
  have hV : ∀ k m s f, ((sc.Ver k m s).calls f).toFinset = Vc k m s := fun k m s f => hdq k m s f f0
  choose A I hI using fun k m s => imp_exists sc.μ (show 0 < γ by linarith) (Vc k m s)
    (fun f => (sc.Ver k m s).run f = true) fun f g h h1 =>
      ((sc.Ver k m s).congr fun x hx => h x (hV k m s f ▸ List.mem_toFinset.2 hx)).1.trans h1
  set s := sKeySig L γ δ Q0 with hs
  set G := (2 : ℝ) ^ γ with hG
  set a := G / Q0 with ha
  have G0 : 0 < G := by positivity
  have ea : a = 2 ^ (γ - Real.logb 2 Q0) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  have a1 : 1 ≤ a := ea ▸ Real.one_le_rpow (by norm_num) (by linarith)
  have G1 : 1 ≤ G := Real.one_le_rpow (by norm_num) (by linarith)
  have a2 : a ≤ 2 ^ (γ - 1) := by
    rw [Real.rpow_sub_one (by norm_num)]
    exact div_le_div_of_nonneg_left G0.le (by norm_num) hQ'
  have eas : a ^ s = 2 ^ (L + 2) * 8 / δ := by
    rw [ea, ← Real.rpow_mul (by norm_num), hs, sKeySig, mul_div_cancel₀ _ (by linarith),
      Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      show L + 5 = (L + 2) + (3 : ℕ) by push_cast; ring, Real.rpow_add (x := 2) (by norm_num) (L + 2),
      Real.rpow_natCast]
    ring
  have he : (1 + a / G) ^ Q0 ≤ 4 := by
    have h1 : 1 + a / G ≤ Real.exp (a / G) := by linarith [Real.add_one_le_exp (a / G)]
    have h2 := pow_le_pow_left₀ (by positivity) h1 Q0
    rw [← Real.exp_nat_mul, show Q0 * (a / G) = 1 by rw [ha]; field_simp] at h2
    linarith [Real.exp_one_lt_d9]
  have s0 : 0 < (2 : ℝ) ^ s := by positivity
  have es : (2 : ℝ) ^ (s + 1) = 2 ^ s * 2 := Real.rpow_add_one (by norm_num) s
  set ε := δ / 2 ^ s with hε
  set K := ⌈2 ^ (s + 1) * Real.log (1 / δ) / δ⌉₊ with hK
  set N := ⌊Q0 * G / δ⌋₊
  set n := ⌊v * G / δ⌋₊ + 1 with hn
  have n1 : (n : ℝ) ≤ v * G / δ + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le (show 0 ≤ v * G / δ by positivity)]
  have n2 : v * G / n ≤ δ := by
    have := Nat.lt_floor_add_one (v * G / δ)
    rw [div_lt_iff₀ d0] at this
    rw [div_le_iff₀ (by positivity), hn]; push_cast; linarith
  have N1 : (N : ℝ) ≤ Q0 * G / δ := Nat.floor_le (by positivity)
  have N2 : Q0 * G < (N + 1) * δ := (div_lt_iff₀ d0).1 (Nat.lt_floor_add_one _)
  have M1 : 1 / (Fintype.card M : ℝ) ≤ ε / 2 := by
    refine (one_div_le_one_div_of_le (by positivity) hM).trans (le_of_eq ?_)
    rw [es, hε]; field_simp
  have K1 : Real.exp (-(K * ε / 2)) ≤ δ := by
    have h1 : 2 ^ (s + 1) * Real.log (1 / δ) / δ ≤ K := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ε / 2 by positivity)
    rw [show 2 ^ (s + 1) * Real.log (1 / δ) / δ * (ε / 2) = Real.log (1 / δ) by
      rw [es, hε]; field_simp, one_div, Real.log_inv] at h2
    rw [← Real.exp_log d0]
    exact Real.exp_le_exp.2 (by linarith)
  refine ⟨sc.forgerF Vc A I G ε N n K, _, ?_, sc.forgerF_calls hb hV G ε N n K, ?_⟩
  · have := mul_le_mul_of_nonneg_left n1 (show (0 : ℝ) ≤ v by positivity)
    unfold callsKeySig
    rw [← hs, ← hK, ← hG]
    push_cast; linarith
  unfold alpha advR EW
  rw [← sc.coin0.E_const (5 * δ), ← Law.E_sub]
  refine Law.E_mono _ fun r0 => ?_
  set Lo : (X → Y) → M × R → ℝ := fun f ρ =>
    ind (sc.Lose Vc A I G ε r0 (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ f) f)
  have hLo : ((Law.pi sc.μ).E fun f => sc.rho.E fun ρ => Lo f ρ) ≤ 2 * δ := by
    have c1 := sc.fair hI (G := G) (ε := ε) (by positivity) r0
    have c2 := sc.rho.E_le fun ρ => sc.count hb hI (ε := ε) a1 G0 a2 r0 ρ.1 (sc.pk r0)
      fun f => sc.sg r0 f ρ f
    rw [Law.E_comm] at c2
    have c3 := c2.trans (mul_le_mul hc (show _ ≤ (8 : ℝ) by linarith) (by positivity) (by positivity))
    have c4 := add_le_add (mul_le_mul_of_nonneg_left c3 (show 0 ≤ 1 / a ^ s by positivity))
      (mul_le_mul_of_nonneg_left c1 s0.le)
    simp only [← Law.E_mul, ← Law.E_add] at c4
    refine le_trans (Law.E_mono _ fun f => Law.E_mono _ fun ρ => ?_) (c4.trans (le_of_eq ?_))
    · have := mul_le_mul_of_nonneg_left (split_s (s := s) a1
        ((I (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ f) f).card +
          (sc.pinF Vc A I G ε r0 (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ f) f).card))
        (show 0 ≤ Lo f ρ from ind_nonneg _)
      simp only [Lo] at this ⊢
      linarith
    · rw [eas, hε]; field_simp; ring
  refine le_trans (b := (Law.pi sc.μ).E fun f => sc.rho.E fun ρ =>
    ind (sc.Acc r0 f ρ f) - Lo f ρ - 3 * δ) ?_ (sum_le_sum fun f _ => ?_)
  · simp only [Law.E_sub, Law.E_const]; linarith
  by_cases hf : (Law.pi sc.μ).p f = 0
  · simp [hf]
  refine mul_le_mul_of_nonneg_left ?_ ((Law.pi sc.μ).nonneg f)
  simp only [forgerF, winEarlyR, win_qR, Q.run_traceV, tabOf_map, hV]
  rw [rho, Law.E_prod]
  refine Law.E_mono _ fun m => Law.E_mono _ fun r => ?_
  have hnn := fun t => sc.winLateR_nonneg [m] (pay := sc.verPay (sc.pk r0 f))
    (fun _ _ _ => ind_nonneg _) t f []
  have L0 : 0 ≤ Lo f (m, r) := ind_nonneg _
  by_cases hA : sc.Acc r0 f (m, r) f
  swap
  · rw [ind_neg hA]; exact le_trans (by linarith) (hnn _)
  rw [ind_pos hA, lateF]
  split_ifs with hw
  · refine le_trans ?_ (sc.win_plant [m] (lam := (1 - δ) * (1 - δ) / (N + 1)) _ _
      (div_nonneg (mul_self_nonneg _) (by positivity)) G1 N (fun c B f tab h1 h2 => ?_)
      _ Q0 _ _ N f [] (hb.gen _) hw.choose_spec le_rfl fun x y h _ => (restr_real h).2)
    · have h1 : 1 - δ ≤ (N + 1 - Q0 * G) / (N + 1) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_self_nonneg (1 - δ))
      rw [div_mul_eq_mul_div, mul_div_assoc]
      nlinarith [mul_nonneg (mul_self_nonneg δ) (show 0 ≤ 3 - δ by linarith)]
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact sc.win_kontF hb hV hI (by omega) d1 n2 M1 K1 _ _ c B f tab h1 h2
  · have : Lo f (m, r) = 1 := ind_pos ⟨(hI _ _ _).ae f hA hf, fun h => hw ⟨r0, h⟩⟩
    exact le_trans (by linarith) (hnn _)

lemma winLateR_ver (W : PK → M → S → Q X Y Bool) (pay : M → S → (X → Y) → ℝ) (ms : List M) :
    ∀ (t : LateR X Y M S) f tab,
      ({ sc with Ver := W } : Scheme X Y M R0 R SK PK S).winLateR pay ms t f tab
        = sc.winLateR pay ms t f tab
  | .giveup, _, _ => rfl
  | .out _ _, _, _ => rfl
  | .query x k, f, _ => winLateR_ver W pay ms (k (f x)) f _
  | .sample _ k, _, _ => by
      simp only [winLateR]; congr 1; funext y; exact winLateR_ver W pay ms (k y) _ _
  | .rewind _ _ k, _, _ => by
      simp only [winLateR]; split_ifs <;> exact winLateR_ver W pay ms _ _ _
  | @LateR.coin _ _ _ _ _ _ _ k, _, _ => by
      simp only [winLateR]; congr 1; funext y; exact winLateR_ver W pay ms (k y) _ _

lemma winEarlyR_scale (W : PK → M → S → Q X Y Bool) {pay pay' : M → S → (X → Y) → ℝ} {a : ℝ}
    (h : ∀ m s f, a * pay m s f ≤ pay' m s f) (k : SK) (f : X → Y) : ∀ (t : EarlyR X Y M S) ms,
      a * ({ sc with Ver := W } : Scheme X Y M R0 R SK PK S).winEarlyR pay k f t ms
        ≤ sc.winEarlyR pay' k f t ms
  | .late t, ms => by
      simp only [winEarlyR, winLateR_ver]; exact sc.winLateR_scale ms h t f []
  | .query x c, _ => winEarlyR_scale W h k f (c (f x)) _
  | .sign _ _, _ => by
      simp only [winEarlyR, ← Law.E_mul]; exact Law.E_mono _ fun _ => winEarlyR_scale W h k f _ _
  | @EarlyR.coin _ _ _ _ _ _ _ _, _ => by
      simp only [winEarlyR, ← Law.E_mul]; exact Law.E_mono _ fun _ => winEarlyR_scale W h k f _ _

theorem verifier_floor_coins : sc.KeySigLenFloorCoins := by
  intro C _ lawC cells dec Q0 qS v L γ δ av pay honest alphaC alpha' hg hs hv hc hQ hγ d0 d1 ha hM
  have p0 : ∀ k m s f, 0 ≤ pay k m s f := fun _ _ _ _ => Law.E_nonneg _ fun _ => ind_nonneg _
  have p1 : ∀ k m s f, pay k m s f ≤ 1 := fun _ _ _ _ => Law.E_le _ fun _ => ind_le_one _
  constructor
  · have : alphaC - av = sc.EW fun r0 f => sc.rho.E fun ρ => honest r0 f ρ - av := by
      simp only [alphaC, EW, Law.E_sub, Law.E_const]
    rw [this]
    refine Law.E_mono _ fun r0 => Law.E_mono _ fun f => Law.E_mono _ fun ρ => ?_
    have : honest r0 f ρ ≤ 1 := p1 ..
    by_cases h : av ≤ honest r0 f ρ
    · rw [ind_pos h]; linarith
    · rw [ind_neg h]; linarith
  let W : PK → M → S → Q X Y Bool := fun k m s => askAll (cells k m s) fun ys =>
    decide (av ≤ lawC.E fun c => ind (dec c k m s ys = true))
  have hW : ∀ k m s f, ((W k m s).run f = true) = (av ≤ pay k m s f) := fun k m s f => by
    simp only [W, (askAll_run f _ _).1, decide_eq_true_eq, pay]
  obtain ⟨A, T, h1, h2, h3⟩ := verifier_floor ({ sc with Ver := W } : Scheme X Y M R0 R SK PK S)
    Q0 qS v L γ δ ⟨hg, hs, fun k m s => (askAll_depth _ _).mono (hv k m s)⟩
    (fun k m s f g => by simp only [W, (askAll_run _ _ _).2]) hc hQ hγ d0 d1 hM
  refine ⟨A, T, h1, h2, ?_⟩
  have e : ({ sc with Ver := W } : Scheme X Y M R0 R SK PK S).alpha = alpha' := by
    simp only [alpha, Acc, verT, hW]; rfl
  rw [e] at h3
  refine (mul_le_mul_of_nonneg_left h3 ha).trans ?_
  simp only [advR, EW, ← Law.E_mul]
  refine Law.E_mono _ fun r0 => Law.E_mono _ fun f => ?_
  refine sc.winEarlyR_scale W (fun m s g => ?_) _ f _ _
  simp only [verPay, hW]
  unfold ind
  split_ifs with h
  · rw [mul_one]; exact h
  · rw [mul_zero]; exact p0 ..

theorem verifier_floor_level : sc.KeySigLenFloorLevel := by
  intro Q0 qS v L lam hb hdq hc hQ hα hM hlev hlam
  have α1 : sc.alpha ≤ 1 := Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _
  have hQ' : (2 : ℝ) ≤ Q0 := by exact_mod_cast hQ
  have q0 : (0 : ℝ) ≤ qS := by positivity
  have v0 : (0 : ℝ) ≤ v := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, sc.alpha = 10 * δ := ⟨sc.alpha / 10, by ring⟩
  have d0 : 0 < δ := by linarith
  have d1 : δ ≤ 1 := by linarith
  set W : ℝ := Q0 + qS + v with hW
  have W2 : 2 ≤ W := by linarith
  have e1 : 10 * W / sc.alpha = W / δ := by rw [hδ]; field_simp
  have e2 : 10 / sc.alpha = 1 / δ := by rw [hδ]; field_simp
  rw [e1] at hlam ⊢
  rw [e2]
  set u := Real.logb 2 (W / δ) with hu
  have eu : (2 : ℝ) ^ u = W / δ := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hWδ : W ≤ W / δ := le_div_self (by linarith) d0 d1
  have hQu : Real.logb 2 Q0 ≤ u :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  by_contra hcon
  rw [not_le] at hcon
  set s := sKeySig L (lam - 2 * u) δ Q0 with hs
  have s1 : s ≤ lam - 3 * u := by
    rw [hs, sKeySig, div_le_iff₀ (by linarith)]; nlinarith
  set P := (2 : ℝ) ^ lam with hP
  have P0 : 0 < P := by positivity
  have pw : ∀ j : ℕ, (2 : ℝ) ^ (lam - j * u) = P * (δ / W) ^ j := fun j => by
    rw [Real.rpow_sub (by norm_num), mul_comm (j : ℝ), Real.rpow_mul (by norm_num), eu,
      Real.rpow_natCast, div_pow, div_pow]
    field_simp
    rfl
  have eG := pw 2
  have e3 := pw 3
  push_cast at eG e3
  set z := P * (δ / W) ^ 3 with hz
  have z1 : 1 ≤ z := e3 ▸ Real.one_le_rpow (by norm_num) (by linarith)
  have s2 : (2 : ℝ) ^ (s + 1) ≤ z * 2 := by
    rw [Real.rpow_add_one (by norm_num), ← e3]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) s1)
      (by norm_num)
  -- B = z / δ^2 = δ P / W^3
  set B := δ * P / W ^ 3 with hB
  have eB : z = B * δ ^ 2 := by rw [hz, hB]; field_simp
  have B0 : 0 < B := by positivity
  have dd : δ ^ 2 ≤ 1 := pow_le_one₀ d0.le d1
  have B1 : 1 ≤ B := z1.trans (eB ▸ mul_le_of_le_one_right B0.le dd)
  have eP : δ * P = B * W ^ 3 := by rw [hB]; field_simp
  have W4 : 4 ≤ W ^ 2 := by nlinarith only [W2]
  have W3 : 4 * W ≤ W ^ 3 := by nlinarith only [W2, W4]
  have BW : B * (4 * W) ≤ δ * P := eP ▸ mul_le_mul_of_nonneg_left W3 B0.le
  have s3 : (2 : ℝ) ^ (s + 1) / δ ≤ 2 * B * δ := by rw [div_le_iff₀ d0]; linarith only [s2, eB]
  obtain ⟨A, T, h1, h2, h3⟩ := sc.verifier_floor Q0 qS v L (lam - 2 * u) δ hb hdq hc hQ (by linarith) d0 d1
    (le_trans (s3.trans (by
      linarith only [mul_le_of_le_one_right B0.le d1, mul_le_of_le_one_left P0.le d1, BW, B0,
        mul_le_mul_of_nonneg_left W2 B0.le])) hM)
  have h4 := h3.trans (hlev A (T + 1) (by omega) fun k => (h2 k).mono (by omega))
  rw [le_div_iff₀ P0, hδ] at h4
  unfold callsKeySig at h1
  rw [← hs, eG] at h1
  have lg0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div d0 d1)
  have lg : Real.log (1 / δ) ≤ 1 / δ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity)]
  have k1 : (2 : ℝ) ^ (s + 1) * Real.log (1 / δ) / δ ≤ 2 * B := by
    rw [mul_div_right_comm]
    refine (mul_le_mul s3 lg lg0 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have k2 := (Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ (s + 1) * Real.log (1 / δ) / δ by positivity)).le
  have k3 := mul_le_mul (show (⌈(2 : ℝ) ^ (s + 1) * Real.log (1 / δ) / δ⌉₊ : ℝ) ≤ 3 * B by linarith)
    (show (qS + v : ℝ) ≤ W by linarith) (by positivity) (by positivity)
  have g1 : P * (δ / W) ^ 2 / δ = B * W := by rw [hB]; field_simp
  rw [mul_div_assoc, mul_div_assoc (v : ℝ), g1] at h1
  have g2 : (Q0 + v * v : ℝ) ≤ W ^ 2 := by
    rw [hW]; nlinarith only [hQ', mul_nonneg q0 q0, mul_nonneg q0 v0, q0, v0]
  have g3 := mul_le_mul_of_nonneg_right g2 (show 0 ≤ B * W by positivity)
  have g4 : W ≤ B * W := le_mul_of_one_le_left (by linarith) B1
  have g5 : W ^ 2 * (B * W) = δ * P := by rw [eP]; ring
  have g6 : (v : ℝ) ≤ W := by linarith
  push_cast at h4
  linarith only [h1, h4, k3, g3, g4, g5, g6, BW, W2]
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.verifier_floor
#print axioms PlainSigFloors.Scheme.verifier_floor_coins
#print axioms PlainSigFloors.Scheme.verifier_floor_level

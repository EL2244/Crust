import SeededPolynomialPin.RunningExample
import SeededPolynomialPin.ChallengeWitnessHiding
/-! Bad seeds exist; the check of g is needed; where the weaker form of the pin's bound is below 1; the round format of the page, and the claim that wi_open assumes. -/
open Polynomial Finset EvaluationGadget
namespace SeededPinCounts
variable {B B2 ι : Type*} [Field B] [Field B2] [Algebra B B2] [Fintype ι]

/-- For the word x^(k+r) every seed with y = 0 is bad. With w = 1, r ≤ 1 and n = A* = k+2r+1 these |K|^ρ seeds
are exactly the right side of pin_sharp. -/
theorem bad_zero {pt : ι → B} (hpt : Function.Injective pt) {k r As : ℕ} (h : k + 2 * r + 1 ≤ Fintype.card ι)
    (hA : As ≤ Fintype.card ι) (α : Fin (r + 1) → B2) :
    Bad (w := 1) pt (fun _ x => pt x ^ (k + r)) (0 : ι → B2) k r As fun j => (0, α j) := by
  classical
  have e : agree (w := 1) pt (fun _ x => pt x ^ (k + r)) (0 : ι → B2) (fun j : Fin (r + 1) => (0, α j)) 0 = univ := by
    simp [agree, Uz, zpoly]
  refine ⟨0, by simp, by rw [e]; simpa using hA, ?_⟩
  rintro ⟨D, hD⟩
  obtain ⟨P, h0, h1, h2, h3⟩ := hD 0
  rw [e] at h3
  have : D * X ^ (k + r) - P = 0 := eq_zero_of_degree_lt_of_eval_index_eq_zero univ hpt.injOn
    (lt_of_lt_of_le (deg_sub_lt (n := k + 2 * r + 1) ((deg_lt_iff _ _).2 (.inr (by
      rw [natDegree_mul h0 (by simp), natDegree_X_pow]; omega))) (h2.trans_le (by norm_cast; omega)))
      (by exact_mod_cast h)) fun x _ => by simp [h3 x (mem_univ _)]
  rw [← sub_eq_zero.1 this, degree_mul, degree_X_pow, degree_eq_natDegree h0] at h2
  norm_cast at h2
  omega

/-- The view gives away the quantity of hc, so wi_open fails without it. -/
theorem Chal.view_claim {B F B2 J α : Type*} [Field B] [Field F] [Field B2] [Algebra B F] [Algebra B B2]
    [Fintype J] [Fintype α] {w t : ℕ} (c : Chal B F B2 J α w t) (hb : c.b ≠ 0) (tv : J → F) (ω) :
    let v := c.view tv ω
    c.a v.2.2.2.2.2.1 + c.l v.2.2.2.2.2.1 / c.b - c.b * v.2.2.1 - v.2.2.2.1 / c.b - c.b ^ 2 * v.2.2.2.2.1
      - ∑ j, c.lam j * v.2.1 j = c.a (c.fr ω.1) - ∑ j, c.lam j * tv j := by
  have : c.l ω.2.1 = ∑ j, c.lam j * ω.2.1.coeff (c.col j) := by simp [Chal.l, LinearMap.sum_apply]
  simp only [Chal.view, map_add, map_smul, smul_eq_mul, mul_add, sum_add_distrib, ← this]
  field_simp
  ring
end SeededPinCounts

namespace OneTreeOpening
section
variable {F : Type} [Field F]
/-- The page's round format: the value at ξ of a round polynomial follows from its sum over the first R nodes and
its values at the nodes 1, …, 2R - 2. -/
theorem round_format {ν : ℕ → F} {R : ℕ} (hR : 1 ≤ R) (hν : Set.InjOn ν (range (2 * R - 1))) {s : F[X]}
    (hs : s.natDegree ≤ 2 * (R - 1)) (ξ : F) :
    s.eval ξ = (Lam ν R 0).eval ξ * ∑ i ∈ range R, s.eval (ν i) + ∑ i ∈ Ico 1 (2 * R - 1),
      (Lam ν R i - if i < R then Lam ν R 0 else 0).eval ξ * s.eval (ν i) := by
  classical
  have e := Lagrange.eq_interpolate hν (f := s) (lt_of_le_of_lt (degree_le_of_natDegree_le hs) (by
    rw [card_range]; norm_cast; omega))
  have e1 : s.eval ξ = ∑ i ∈ range (2 * R - 1), (Lam ν R i).eval ξ * s.eval (ν i) := by
    conv_lhs => rw [e]
    simp [Lagrange.interpolate_apply, eval_finsetSum, Lam, mul_comm]
  have e2 : ∑ i ∈ Ico 1 (2 * R - 1), (if i < R then Lam ν R 0 else 0).eval ξ * s.eval (ν i)
      = (Lam ν R 0).eval ξ * ∑ i ∈ Ico 1 R, s.eval (ν i) := by
    rw [mul_sum, ← sum_subset (Ico_subset_Ico_right (show R ≤ 2 * R - 1 by omega))]
    · exact sum_congr rfl fun i hi => by rw [if_pos (mem_Ico.1 hi).2]
    · intro i h1 h2
      rw [if_neg (fun h => h2 (mem_Ico.2 ⟨(mem_Ico.1 h1).1, h⟩))]; simp
  simp only [eval_sub, sub_mul, sum_sub_distrib, e2]
  rw [e1, range_eq_Ico, range_eq_Ico, sum_eq_sum_Ico_succ_bot (show 0 < 2 * R - 1 by omega),
    sum_eq_sum_Ico_succ_bot (show 0 < R by omega)]
  ring

variable [Fintype F]
/-- the honest round polynomial -/
noncomputable def roundPoly {J : Type*} [Fintype J] (ν : ℕ → F) (R k : ℕ) (a : Fin R × J → ℕ → F)
    (g : Fin R × J → F[X]) : F[X] :=
  ∑ t, ∑ d ∈ range k, (∑ i, C (a (i, t) d) * lw ν R i) * ∑ i, C ((g (i, t)).coeff d) * lw ν R i

/-- ⟨ω', f⟩ - ∑ lam_j tv_j after the row rounds at the challenges ξ n, ξ (n + 1), …; u follows the update of l,
with the true messages in place of the unit vectors -/
noncomputable def endClaim (ν ξ : ℕ → F) (k : ℕ) :
    (lr : List ℕ) → ℕ → (Idx lr → ℕ → F) → (Idx lr → F[X]) → F → F
  | [], _, a, g, u => ip k (a ()) (g ()) - u
  | R :: lr, n, a, g, u => endClaim ν ξ k lr (n + 1) (fun t d => ∑ i, (lw ν R i).eval (ξ n) * a (i, t) d)
      (fun t => ∑ i, C ((lw ν R i).eval (ξ n)) * g (i, t))
      ((Lam ν R 0).eval (ξ n) * u + ∑ i ∈ Ico 1 (2 * R - 1),
        (Lam ν R i - if i < R then Lam ν R 0 else 0).eval (ξ n) * (roundPoly ν R k a g).eval (ν i))

noncomputable def scale (ν ξ : ℕ → F) : List ℕ → ℕ → F
  | [], _ => 1
  | R :: lr, n => scale ν ξ lr (n + 1) * (Lam ν R 0).eval (ξ n)

/-- The quantity in the hypothesis hc of wi_open is a public multiple of ⟨ω, W⟩. -/
theorem endClaim_eq (ν ξ : ℕ → F) (k : ℕ) : ∀ (lr : List ℕ),
    (∀ R ∈ lr, 1 ≤ R ∧ Set.InjOn ν (range (2 * R - 1))) → ∀ n a g u,
    endClaim ν ξ k lr n a g u = scale ν ξ lr n * (∑ t, ip k (a t) (g t) - u)
  | [], _, n, a, g, u => by
    rw [endClaim, scale, one_mul]
    exact congrArg (· - u) (Fintype.sum_unique (fun t : Unit => ip k (a t) (g t))).symm
  | R :: lr, h, n, a, g, u => by
    obtain ⟨h1, h2⟩ := h R (by simp)
    have hν : Function.Injective fun i : Fin R => ν i := fun i j e => Fin.ext
      (h2 (by have := i.2; simp; omega) (by have := j.2; simp; omega) e)
    have dg : (roundPoly ν R k a g).natDegree ≤ 2 * (R - 1) :=
      natDegree_sum_le_of_forall_le _ _ fun t _ => natDegree_sum_le_of_forall_le _ _ fun d _ =>
        natDegree_mul_le.trans (by
          have h1 := lw_deg hν fun i => a (i, t) d
          have h2 := lw_deg hν fun i => (g (i, t)).coeff d
          omega)
    have e1 : ∑ i ∈ range R, (roundPoly ν R k a g).eval (ν i) = ∑ t, ip k (a t) (g t) := by
      rw [sum_range, show ∑ t, ip k (a t) (g t) = ∑ t : Fin R × Idx lr, ip k (a t) (g t) from rfl,
        Fintype.sum_prod_type]
      simp [roundPoly, eval_finsetSum, lw_eval hν, ip]
    have e2 : ∑ t, ip k (fun d => ∑ i, (lw ν R i).eval (ξ n) * a (i, t) d)
        (∑ i, C ((lw ν R i).eval (ξ n)) * g (i, t)) = (roundPoly ν R k a g).eval (ξ n) := by
      simp [roundPoly, eval_finsetSum, ip, mul_comm]
    rw [endClaim, endClaim_eq ν ξ k lr fun R hR => h R (by simp [hR]), scale, e2, round_format h1 h2 dg, e1]
    ring
end

section Mono
variable {B F ι : Type} [Field B] [Field F] [Algebra B F] [Fintype F]
lemma val_mono {mu : ℕ} (ν : ℕ → F) (P : List F → F[X]) {f f' : List F → (Fin mu → F) → F → ℚ}
    (h : ∀ a b c, f a b c ≤ f' a b c) : ∀ l hist U y, val ν P f l hist U y ≤ val ν P f' l hist U y
  | [], _, _, _ => h _ _ _
  | R :: l, hist, U, y => by
    rw [EvaluationGadget.val, EvaluationGadget.val]
    split_ifs
    · exact div_le_div_of_nonneg_right (sum_le_sum fun ρ _ => val_mono ν P h l _ _ _) (by positivity)
    · rfl

lemma qVal_mono (π : Par B F ι) {A A' : Finset ι} (h : A ⊆ A') : qVal π A ≤ qVal π A' := by
  classical
  unfold qVal
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun q hq => ?_)) (by positivity)
  simp only [mem_filter] at hq ⊢
  exact ⟨hq.1, fun i => h (hq.2 i)⟩

/-- A verifier that demands less of the queried points accepts at least as often. -/
lemma valRows_mono (π : Par B F ι) (P : Prover B F) {S S' : Finset ι} (h : S ⊆ S') (Vp Vm : ι → F) :
    ∀ lr hist V a l c, valRows π P S Vp Vm lr hist V a l c ≤ valRows π P S' Vp Vm lr hist V a l c
  | [], hist, V, a, l, c => by
    classical
    refine div_le_div_of_nonneg_right (sum_le_sum fun b _ => ?_) (by positivity)
    split_ifs
    · refine val_mono _ _ (fun x y z => ?_) _ _ _ _
      unfold finQ
      split_ifs
      · refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (by positivity)
        split_ifs
        · exact qVal_mono π fun x hx => by
            simp only [mem_filter] at hx ⊢
            exact ⟨h hx.1, hx.2⟩
        · rfl
      · rfl
    · rfl
  | R :: lr, hist, V, a, l, c => by
    rw [valRows, valRows]
    split_ifs
    · exact div_le_div_of_nonneg_right (sum_le_sum fun ρ _ => valRows_mono π P h Vp Vm lr _ _ _ _ _) (by positivity)
    · rfl

/-- A set that holds j of the m points of every stratum takes all the queries with chance at least (j/m)^t. -/
lemma qVal_ge (π : Par B F ι) {S : Finset ι} {A : Fin π.t → Finset ι} {j m : ℕ} (hm : ∀ i, #(π.strata i) = m)
    (h : ∀ i, A i ⊆ π.strata i ∧ A i ⊆ S ∧ j ≤ #(A i)) : ((j : ℚ) / m) ^ π.t ≤ qVal π S := by
  classical
  unfold qVal
  have e : (#(Fintype.piFinset π.strata) : ℚ) = m ^ π.t := by simp [Fintype.card_piFinset, hm]
  rw [e, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : j ^ π.t ≤ #(Fintype.piFinset A) := by
    rw [Fintype.card_piFinset]
    simpa using prod_le_prod' (s := univ) (f := fun _ : Fin π.t => j) fun i _ => (h i).2.2
  refine Nat.cast_le.2 (this.trans (card_le_card fun q hq => ?_)) |>.trans' (by simp)
  simp only [mem_filter, Fintype.mem_piFinset] at hq ⊢
  exact ⟨fun i => (h i).1 (hq i), fun i => (h i).2.1 (hq i)⟩
end Mono

/-- Without the check of g at the queries, g does not bind at the parameters of the running example. After any one g, words that
are 0 on 8,872 points of each stratum and 1 on the rest open one linear claim to both 0 and 1, each with chance at least
2^(-14), and on no set of points do rows extract for both values. -/
theorem g_check_needed : ∃ (π : Par B32 F128 (Pts 17745)),
    (π.OK [3, 3, 3, 3, 3] (Fintype.card (Pts 17745)) ∧ π.mu = 18 ∧ π.H = 23 ∧ π.t = 13 ∧ π.lg = [3, 3, 2] ∧
      2 ^ 127 ≤ #π.Fo ∧ ∀ R hist l d, π.pad R hist l d = padRule π.ν R (fun i => if hist.length = 4 ∧ i = 4 then 13
        else 13 + 4 * hist.length + i) l d) ∧
    ∃ (U : Fin 212 → Pts 17745 → B32) (a : Idx [3, 3, 3, 3, 3] → ℕ → F128),
      ∀ (θ : Fin 4 → F128) (rf : Idx [3, 3, 3, 3, 3] → Fin 212) rp rm,
        (∀ c : F128, c = 0 ∨ c = 1 → ∃ P, 1 / 2 ^ 14 ≤ acc π P U univ θ rf rp rm a c) ∧
        ∀ S, ¬ ((∃ q, Extracts π.pt 414 105 729 U S rf a 0 q) ∧ ∃ q, Extracts π.pt 414 105 729 U S rf a 1 q) := by
  classical
  obtain ⟨π, ok, e1, e2, e3, e4, hFo, -, hpad⟩ := par_exists (m := 17745) (by norm_num) (by norm_num)
  obtain ⟨m, hm, hn⟩ := ok.size
  obtain rfl : m = 17745 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, e3] at hn; omega
  choose A hA hc using fun i => exists_subset_card_eq (s := π.strata i) (n := 8872) (by rw [hm]; norm_num)
  let S : Finset (Pts 17745) := univ.biUnion A
  let t0 : Idx [3, 3, 3, 3, 3] := (0, 0, 0, 0, 0, ())
  have ek : π.mu * π.H = 414 := by rw [e1, e2]
  refine ⟨π, ⟨ok, e1, e2, e3, e4, hFo, hpad⟩, fun _ x => if x ∈ S then 0 else 1, fun t _ => if t = t0 then 1 else 0,
    fun θ rf rp rm => ⟨fun c hc' => ?_, fun T ⟨⟨q, h⟩, q', h'⟩ => ?_⟩⟩
  · have key : ∀ (T : Finset (Pts 17745)) (v : B32), (∀ x ∈ T, (if x ∈ S then 0 else 1) = v) →
        ((8872 : ℕ) / (17745 : ℕ) : ℚ) ^ π.t ≤ qVal π T → ∃ P, 1 / 2 ^ 14 ≤
          acc π P (fun _ x => if x ∈ S then 0 else 1) univ θ rf rp rm (fun t _ => if t = t0 then 1 else 0)
            (algebraMap B32 F128 v) := fun T v hv hq => by
      obtain ⟨P, h⟩ := opening_complete ok (card_pos.1 (by omega)) (fun _ x => if x ∈ S then 0 else 1) T θ rf rp rm
        (fun _ => C v) (fun _ => degree_C_le.trans_lt (by rw [ek]; norm_num)) (fun _ x hx => by rw [eval_C, hv x hx])
        (fun t _ => if t = t0 then 1 else 0) (algebraMap B32 F128 v) (by
          rw [sum_eq_single t0 (fun t _ e => by simp [ip, e]) (by simp), ek]
          simp [ip, coeff_C])
      refine ⟨P, le_trans ?_ (h.ge.trans (valRows_mono π P (subset_univ T) _ _ _ _ _ _ _ _))⟩
      rw [e3] at hq
      rw [cF]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hq (by norm_num))
    rcases hc' with rfl | rfl
    · simpa using key S 0 (fun x hx => if_pos hx)
        (qVal_ge π hm fun i => ⟨hA i, subset_biUnion_of_mem A (mem_univ i), (hc i).ge⟩)
    · simpa using key Sᶜ 1 (fun x hx => if_neg (mem_compl.1 hx))
        (qVal_ge π (A := fun i => π.strata i \ A i) hm fun i => ⟨sdiff_subset, fun x hx => mem_compl.2 fun hS => by
          obtain ⟨j, -, hj⟩ := mem_biUnion.1 hS
          by_cases e : i = j
          · exact (mem_sdiff.1 hx).2 (e ▸ hj)
          · exact disjoint_left.1 (ok.disj e) (mem_sdiff.1 hx).1 (hA j hj),
          by rw [card_sdiff_of_subset (hA i), hm, hc]; norm_num⟩)
  · obtain rfl := h.unique ok.pt (by norm_num) h'
    exact zero_ne_one (h.2.2.2.symm.trans h'.2.2.2)

open Classical in
/-- At the prototype's six shapes (w, n, k, r, A*), over fields of 32 and 64 bits, pin_prob gives 2^(-128). -/
theorem weak_form_shapes : ∀ x ∈ [(148, 93312, 546, 109, 900), (180, 227448, 418, 109, 748), (260, 99144, 782, 149, 1230),
      (244, 233280, 814, 176, 1596), (276, 629856, 672, 197, 1292), (260, 233280, 960, 211, 1596)],
    let (w, n, k, r, As) := x
    Nonempty (Fin n ↪ B32) ∧ ∀ (pt : Fin n ↪ B32) (U : Fin w → Fin n → B32) (U0 : Fin n → K64),
      (#{s | SeededPinCounts.Bad pt U U0 k r As s} : ℝ) / Fintype.card (Fin (r + 1) → K64 × K64) ≤ 1 / 2 ^ 128 := by
  have num : ∀ x ∈ [(148, 93312, 546, 109, 900), (180, 227448, 418, 109, 748), (260, 99144, 782, 149, 1230),
      (244, 233280, 814, 176, 1596), (276, 629856, 672, 197, 1292), (260, 233280, 960, 211, 1596)],
      x.2.1 ≤ 2 ^ 32 ∧ x.2.2.1 + 2 * x.2.2.2.1 + 1 ≤ x.2.2.2.2 ∧ x.2.2.1 + 3 * x.2.2.2.1 ≤ x.2.2.2.2 ∧
      x.1 ^ (x.2.2.2.1 + 1) * x.2.1.choose (x.2.2.1 + 2 * x.2.2.2.1 + 1) *
        (x.2.2.1 + 2 * x.2.2.2.1 + 1).choose (x.2.2.2.1 + 1) * 2 ^ 128 ≤
        (2 ^ 64) ^ (x.2.2.2.1 + 1) * x.2.2.2.2.choose (x.2.2.1 + x.2.2.2.1) := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  rintro ⟨w, n, k, r, As⟩ hx
  obtain ⟨h0, h1, h2, h3⟩ := num _ hx
  dsimp only at h0 h1 h2 h3 ⊢
  refine ⟨Function.Embedding.nonempty_of_card_le (by simpa [cB] using h0), fun pt U U0 => ?_⟩
  refine (SeededPinCounts.pin_prob pt.injective U U0 k r As h1 h2).trans ?_
  have hC : (0 : ℝ) < As.choose (k + r) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [cK, Fintype.card_fin, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h3

/-- At the eight sets (w', b, n, k, r) of Section G, where A* = k + 3r, the right side of pin_prob exceeds 1. -/
theorem weak_form_sets : ∀ x ∈ [(211, 64, 230685, 414, 105), (380, 64, 61965, 486, 91), (240, 64, 605748, 342, 110),
      (244, 64, 226590, 945, 199), (291, 64, 203008, 1188, 233), (485, 80, 185955, 1647, 220),
      (200, 64, 271854, 1175, 246), (311, 64, 156907, 1944, 320)],
    let (w, b, n, k, r) := x
    (2 ^ b) ^ (r + 1) * (k + 3 * r).choose (k + r) <
      w ^ (r + 1) * n.choose (k + 2 * r + 1) * (k + 2 * r + 1).choose (r + 1) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Honest rows with a false claim do not extract. -/
theorem false_claim {B F ι J : Type} [Field B] [Field F] [Algebra B F] [Fintype F] [Fintype J] {w : ℕ} {pt : ι → B}
    (hpt : Function.Injective pt) {k r As : ℕ} (hA : k + 2 * r + 1 ≤ As) {S : Finset ι} (rf : J → Fin w)
    (q : Fin w → B[X]) (hq : ∀ i, (q i).degree < k) (a : J → ℕ → F) {c : F}
    (hc : ∑ t, ip k (a t) ((q (rf t)).map (algebraMap B F)) ≠ c) :
    ¬ ∃ q', Extracts pt k r As (fun i x => (q i).eval (pt x)) S rf a c q' := fun ⟨_, h⟩ =>
  hc ((h.unique hpt hA (q' := q) (a' := a) ⟨h.1, hq, ⟨1, fun i => ⟨one_ne_zero, by simp,
    by rw [one_mul]; exact (hq i).trans_le (by norm_cast; omega), by simp⟩⟩, rfl⟩) ▸ h.2.2.2)
end OneTreeOpening
#print axioms SeededPinCounts.bad_zero
#print axioms OneTreeOpening.round_format
#print axioms OneTreeOpening.endClaim_eq
#print axioms OneTreeOpening.g_check_needed
#print axioms OneTreeOpening.weak_form_shapes
#print axioms OneTreeOpening.weak_form_sets
#print axioms OneTreeOpening.false_claim
#print axioms SeededPinCounts.Chal.view_claim

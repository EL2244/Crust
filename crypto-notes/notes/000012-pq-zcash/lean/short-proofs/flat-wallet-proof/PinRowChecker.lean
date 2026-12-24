import PinListTestFormula

/-! A verified checker for rows of the pin bound: integer arithmetic on hinted tables. -/
open Finset
namespace SampledLists
open PinProtocolCounts

def fc (x : ℕ) (k : ℕ → ℕ) : ℕ := Nat.rec (k 0) (fun n _ => k n.succ) x
lemma fc_eq (x k) : fc x k = k x := by cases x <;> rfl
def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n
lemma sumN_eq (f n) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
def allN (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun i s => f i && s) n
lemma allN_spec {f n} (h : allN f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : (f n && allN f n) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    exacts [ih h'.2 i c, h'.1]

/-- entry i of a packed table is tm * 2^te -/
def tbPacked (T i : ℕ) : ℕ := fc (i / 32) (fun h => (T >>> (3072 * h)) % 2 ^ 3072) >>> (96 * (i % 32))
def tm (T i : ℕ) : ℕ := tbPacked T i % 2 ^ 64
def te (T i : ℕ) : ℕ := (tbPacked T i >>> 64) % 2 ^ 32
def tv (T i : ℕ) : ℕ := tm T i * 2 ^ te T i

def up (x y p q : ℕ) : ℕ := x * 2 ^ (p - q) / (y * 2 ^ min (q - p) 400) + 1
lemma up_spec (x p q : ℕ) {y : ℕ} (hy : 0 < y) : (x * 2 ^ p : ℚ) / (y * 2 ^ q) ≤ up x y p q := by
  have h1 : ((x * 2 ^ (p - q) : ℕ) : ℚ) / (y * 2 ^ min (q - p) 400 : ℕ) ≤ up x y p q := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (mul_comm (y * _) _ ▸ Nat.lt_mul_div_succ _ (by positivity)).le
  refine le_trans ?_ h1
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_mul_mul_comm, mul_mul_mul_comm _ (2 ^ (p - q) : ℚ),
    ← pow_add, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

/-- The parameters of one certificate, with its untrusted tables. κ is the degree bound k - 1, so the certified statement shows κ + 1. -/
structure Row where
  (L η n κ a t0 D D' s0 p lp off lτ lmu lal l0 l1 g nb S FU FL CN NU RH : ℕ)

namespace Row
variable (r : Row)
def tabs : Bool := decide (1 ≤ tv r.FU 0 ∧ tv r.FL 0 = 1 ∧ 1 ≤ tv r.CN 0 ∧ 1 ≤ tv r.NU 0) &&
  allN (fun i => Nat.ble (tv r.FU i * (i + 1)) (tv r.FU (i + 1)) &&
    (Nat.ble (tv r.FL (i + 1)) (tv r.FL i * (i + 1)) && (Nat.ble 1 (tm r.FL (i + 1)) &&
    (Nat.ble (tv r.CN i * (r.n - i)) (tv r.CN (i + 1) * (i + 1)) &&
    Nat.ble (tv r.NU i * r.n) (tv r.NU (i + 1) * (i + 1)))))) r.a

lemma tabs_spec (h : r.tabs = true) : ∀ i ≤ r.a, i.factorial ≤ tv r.FU i ∧ tv r.FL i ≤ i.factorial ∧
    0 < tm r.FL i ∧ r.n.choose i ≤ tv r.CN i ∧ r.n ^ i ≤ tv r.NU i * i.factorial := by
  rw [tabs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a1, a2, a3, a4⟩, h⟩ := h
  intro i
  induction i with
  | zero => exact fun _ => ⟨a1, a2.le, Nat.pos_of_mul_pos_right (a2 ▸ one_pos : 0 < tv r.FL 0),
      by simpa, by simpa⟩
  | succ i ih =>
    intro hi
    obtain ⟨b1, b2, -, b4, b5⟩ := ih (by omega)
    have := allN_spec h i hi
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨c1, c2, c3, c4, c5⟩ := this
    rw [Nat.factorial_succ]
    refine ⟨(mul_comm _ _).trans_le ((Nat.mul_le_mul_right _ b1).trans c1),
      (c2.trans (Nat.mul_le_mul_right _ b2)).trans_eq (mul_comm _ _), c3, Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos i), ?_⟩
    · rw [Nat.choose_succ_right_eq]; exact (Nat.mul_le_mul_right _ b4).trans c4
    · rw [pow_succ, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ b5).trans (by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ c5)

/-- upper bound of C(n,y')/C(y+z,y) * mx 2^p/2^q, x = y+z -/
def rt (y' x y z mx p q : ℕ) : ℕ := up (tm r.CN y' * tm r.FU y * tm r.FU z * mx) (tm r.FL x)
  (te r.CN y' + te r.FU y + te r.FU z + p) (te r.FL x + q)

lemma rt_spec (h : r.tabs = true) {y' x y : ℕ} (h1 : y' ≤ r.a) (h2 : y ≤ x) (h3 : x ≤ r.a) (mx p q : ℕ) :
    (r.n.choose y' : ℚ) / x.choose y * (mx * 2 ^ p / 2 ^ q) ≤ r.rt y' x y (x - y) mx p q := by
  have T := r.tabs_spec h
  have l := (T x h3).2.2.1
  refine le_trans ?_ (up_spec _ _ _ l)
  have e : ((tm r.CN y' * tm r.FU y * tm r.FU (x - y) * mx : ℕ) *
      2 ^ (te r.CN y' + te r.FU y + te r.FU (x - y) + p) : ℚ) / (tm r.FL x * 2 ^ (te r.FL x + q)) =
      tv r.CN y' * (tv r.FU y * tv r.FU (x - y)) / tv r.FL x * (mx * 2 ^ p / 2 ^ q) := by
    unfold tv; push_cast; field_simp; ring
  rw [e, Nat.cast_choose ℚ h2, div_div_eq_mul_div]
  have : 0 < tv r.FL x := by unfold tv; positivity
  gcongr
  exacts [(T _ h1).2.2.2.1, (T _ (by omega)).1, (T _ (by omega)).1, (T _ h3).2.1]

def mm (σ u : ℕ) : ℕ := min (2 * σ + 1) (r.a - r.κ - u)
def ee : ℚ := 1 + r.n / ((2 ^ r.L : ℕ) : ℚ) ^ r.η + (r.n / ((2 ^ r.L : ℕ) : ℚ) ^ r.η) ^ 2
def τ : ℚ := r.ee / 2 ^ r.lτ
def k0 : ℚ := r.ee * (2 ^ r.L / (2 ^ r.L - 1)) * 2 ^ r.S
def term (σ u : ℕ) : ℕ := fc (r.mm σ u) fun m => fc (r.κ + m) fun y => fc (r.a - u) fun x =>
  fc (x - y) fun z => fc (r.L * (2 * σ + 1 - m)) fun p =>
    min (r.rt y x y z 1 p (r.lτ + r.S))
      (r.rt y x y z (tm r.NU u) (p + te r.NU u) (r.L * r.η * (σ + u) + r.S))
def blk (b : ℕ) : Bool := Nat.ble
  (sumN (fun i => fc (r.g * b + i) fun σ => sumN (r.term σ) (r.t0 - σ)) r.g) (tv r.RH b)
def en (δ : ℕ) : ℕ := (δ * 2 ^ 20 + r.off) ^ r.p
def ed : ℚ := (r.p * 2 ^ 20) ^ r.p * 2 ^ r.lp
def sA : ℕ := sumN (fun b => tv r.RH b * sumN (fun b' => tv r.RH b' *
  r.en (r.κ + r.g * (b + b') + 2 * (r.g - 1))) r.nb) r.nb
def sB : ℕ := sumN (fun ρ => r.rt (r.κ + ρ) (r.a - ρ) r.κ (r.a - ρ - r.κ) 1 (r.L * (2 * ρ))
  (r.L * r.η * ρ) * r.en ρ) r.t0
def fin : Prop := (1 ≤ r.L ∧ 2 ≤ r.D ∧ 2 ≤ r.D' ∧ r.κ + r.t0 ≤ r.a ∧ r.n ≤ (2 ^ r.L) ^ r.η ∧
    r.lτ ≤ r.lmu ∧ r.lτ ≤ r.L * r.η * r.D ∧ r.t0 ≤ r.g * r.nb ∧ 0 < r.p) ∧
  r.k0 ^ 2 * r.sA / r.ed / (1 / 2 ^ r.lmu) ^ 2 +
    (r.n * (r.n - 1) / 2 : ℕ) * r.sB / r.ed / (1 / 2 ^ r.lal) ≤ 1 / 2 ^ r.l0 ∧
  (r.rt (r.κ + r.t0) (r.a - r.t0) r.κ (r.a - r.t0 - r.κ) 1 (r.l1 + 30) (r.L * r.η * r.t0) : ℚ) /
    2 ^ (r.l1 + 30) + (1 / 2 ^ r.lal + (1 / 2 ^ r.lmu +
      r.ee / (((2 ^ r.L : ℕ) : ℚ) ^ r.η) ^ min (r.s0 + 1) r.D')) ≤ 1 / 2 ^ r.l1
instance : Decidable r.fin := by unfold fin; infer_instance

lemma ee1 : 1 ≤ r.ee := by
  unfold ee; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)

lemma term_spec (h : r.tabs = true) (hL : 1 ≤ r.L) (ha : r.κ + r.t0 ≤ r.a) {σ u : ℕ} (e : σ + u < r.t0) :
    LaFitted (2 ^ r.L) r.n r.κ r.a σ u (r.mm σ u) * min r.τ (wt0 r.n ((2 ^ r.L : ℕ) ^ r.η) r.ee σ u) ≤
      r.k0 * r.term σ u := by
  have e1 := r.ee1
  have q1 : (0 : ℚ) < 2 ^ r.L - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) (by omega))
  have hm : r.mm σ u ≤ 2 * σ + 1 ∧ r.κ + r.mm σ u + u ≤ r.a := by unfold mm; omega
  simp only [term, fc_eq]
  generalize r.mm σ u = m at hm
  have s := fun mx p q => r.rt_spec h (y' := r.κ + m) (x := r.a - u) (y := r.κ + m) (by omega) (by omega)
    (by omega) mx p q
  have k : 0 ≤ r.k0 := by unfold k0; positivity
  have la : LaFitted (2 ^ r.L) r.n r.κ r.a σ u m ≤ (r.n.choose (r.κ + m) : ℚ) / (r.a - u).choose (r.κ + m) *
      (2 ^ (r.L * (2 * σ + 1 - m)) * (2 ^ r.L / (2 ^ r.L - 1))) := by
    unfold LaFitted
    push_cast
    rw [show 2 * σ + 2 - m = 2 * σ + 1 - m + 1 by omega, pow_succ, ← pow_mul, ← mul_div_assoc (2 ^ _)]
    gcongr
    linarith
  have w0 : 0 ≤ min r.τ (wt0 r.n ((2 ^ r.L : ℕ) ^ r.η) r.ee σ u) :=
    le_min (by unfold τ; positivity) (by unfold wt0; positivity)
  rw [Nat.cast_min, mul_min_of_nonneg _ _ k]
  refine le_min ((mul_le_mul la (min_le_left _ _) w0 (by positivity)).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (s _ _ _) k)))
    ((mul_le_mul la (min_le_right _ _) w0 (by positivity)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (s _ _ _) k)))
  · unfold τ k0; push_cast; field_simp; ring
  · have nu : (r.n : ℚ) ^ u / u.factorial ≤ tm r.NU u * 2 ^ te r.NU u := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (r.tabs_spec h u (by omega)).2.2.2.2
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left nu (by positivity)) (by positivity)) (by positivity)) (le_of_eq ?_)
    unfold k0; push_cast; rw [← pow_mul, ← pow_mul]; field_simp; ring

lemma sum_blocks (F : ℕ → ℚ) (g nb : ℕ) :
    ∑ s ∈ range (g * nb), F s = ∑ b ∈ range nb, ∑ i ∈ range g, F (g * b + i) := by
  induction nb with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- Σ over classes of term * h(σ), with h bounded on blocks -/
lemma cls_blocks (hb : ∀ b < r.nb, r.blk b = true) (ht : r.t0 ≤ r.g * r.nb) (h H : ℕ → ℚ)
    (h0 : ∀ b, 0 ≤ H b) (hH : ∀ b, ∀ i < r.g, h (r.g * b + i) ≤ H b) :
    ∑ c ∈ cls r.t0, (r.term c.1 c.2 : ℚ) * h c.1 ≤ ∑ b ∈ range r.nb, (tv r.RH b : ℚ) * H b := by
  have e : ∑ c ∈ cls r.t0, (r.term c.1 c.2 : ℚ) * h c.1 =
      ∑ σ ∈ range (r.g * r.nb), (∑ u ∈ range (r.t0 - σ), (r.term σ u : ℚ)) * h σ := by
    rw [cls, sum_filter, sum_product, ← sum_subset (range_subset_range.2 ht) fun σ _ e => by
      rw [show r.t0 - σ = 0 by simp at e; omega]; simp]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_filter, sum_mul]
    exact sum_congr (by ext u; simp; omega) fun _ _ => rfl
  rw [e, sum_blocks]
  refine sum_le_sum fun b hb' => ?_
  have := hb b (mem_range.1 hb')
  simp only [blk, Nat.ble_eq, sumN_eq, fc_eq] at this
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hH b i (mem_range.1 hi))
    (by positivity)) ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (h0 b)

/-- what a checked row means -/
structure OK : Prop where
  par : Par (2 ^ r.L) r.η r.n r.κ r.a r.t0 r.D r.D' r.s0 r.mm r.ee r.τ (1 / 2 ^ r.lmu) (1 / 2 ^ r.lal)
  pin : ∀ Em : ℕ → ℚ → ℚ, (∀ δ om, 0 ≤ om → om ≤ 2 ^ r.lτ / 2 ^ (r.L * r.η * r.D) →
      0 ≤ Em δ om ∧ Em δ om ≤ r.en δ / r.ed) →
    pinP (2 ^ r.L) r.η r.n r.κ r.a r.t0 r.D r.mm r.ee r.τ (1 / 2 ^ r.lmu) (1 / 2 ^ r.lal) 0 Em ≤ 1 / 2 ^ r.l0
  proj : projP (2 ^ r.L) r.η r.n r.κ r.a r.t0 r.D' r.s0 r.ee (1 / 2 ^ r.lmu) (1 / 2 ^ r.lal) ≤ 1 / 2 ^ r.l1

theorem ok (h : r.tabs = true) (hb : ∀ b < r.nb, r.blk b = true) (hf : r.fin) : r.OK := by
  obtain ⟨⟨a1, a2, a3, a4, a6, a7, a8, a9, a10⟩, f1, f2⟩ := hf
  have e1 := r.ee1
  have om : r.ee / r.τ / (((2 ^ r.L : ℕ) : ℚ) ^ r.η) ^ r.D = 2 ^ r.lτ / 2 ^ (r.L * r.η * r.D) := by
    unfold τ; push_cast; rw [← pow_mul, ← pow_mul, mul_assoc]; field_simp
  have ed : 0 < r.ed := by unfold Row.ed; positivity
  have q1 : (0 : ℚ) < 2 ^ r.L - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) (by omega))
  have k : 0 ≤ r.k0 := by unfold k0; positivity
  refine ⟨⟨a2, a3, a4, fun σ u e => by unfold mm; omega, expB_quad (by positivity) ?_,
    by positivity, by positivity, ?_, div_le_self (by positivity) (one_le_pow₀ (by norm_num)), ?_⟩,
    fun Em hE => le_trans ?_ f1, le_trans ?_ f2⟩
  · rw [div_le_one (by positivity)]; exact_mod_cast a6
  · unfold τ; gcongr; norm_num
  · rw [om, div_le_one (by positivity)]; gcongr; norm_num
  · unfold pinP epsPin
    rw [zero_add, om]
    gcongr
    · have E := fun δ => hE δ _ (by positivity) le_rfl
      have s1 : ∀ σ : ℕ, ∑ c ∈ cls r.t0, (r.term c.1 c.2 : ℚ) * r.en (r.κ + σ + c.1) ≤
          ∑ b ∈ range r.nb, (tv r.RH b : ℚ) * r.en (r.κ + σ + (r.g * b + (r.g - 1))) := fun σ =>
        r.cls_blocks hb a9 (fun s => r.en (r.κ + σ + s)) _ (fun _ => by positivity) fun b i hi => by
          unfold en; gcongr; omega
      have s2 := r.cls_blocks hb a9 (fun σ => ∑ c ∈ cls r.t0, (r.term c.1 c.2 : ℚ) * r.en (r.κ + σ + c.1))
        (fun b => ∑ b' ∈ range r.nb, (tv r.RH b' : ℚ) * r.en (r.κ + r.g * (b + b') + 2 * (r.g - 1)))
        (fun _ => by positivity) fun b i hi => (s1 _).trans (sum_le_sum fun b' _ => by
          unfold en; gcongr ?_ * ((?_ * _ + _) ^ _ : ℕ); rw [mul_add]; omega)
      simp only [sA, sumN_eq]
      push_cast
      refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s2 (by positivity)) ed.le)
      simp only [pairS, mul_sum, sum_div]
      refine sum_le_sum fun c hc => sum_le_sum fun c' hc' => ?_
      have t1 := r.term_spec h a1 a4 (mem_filter.1 hc).2
      have t2 := r.term_spec h a1 a4 (mem_filter.1 hc').2
      have p2 : 0 ≤ LaFitted (2 ^ r.L) r.n r.κ r.a c'.1 c'.2 (r.mm c'.1 c'.2) *
          min r.τ (wt0 r.n ((2 ^ r.L : ℕ) ^ r.η) r.ee c'.1 c'.2) := by
        refine mul_nonneg ?_ (le_min (by unfold τ; positivity) (by unfold wt0; positivity))
        unfold LaFitted; push_cast
        have : (0 : ℚ) ≤ (2 ^ r.L) ^ (2 * c'.1 + 2 - r.mm c'.1 c'.2) - 1 :=
          sub_nonneg.2 (one_le_pow₀ (by linarith))
        positivity
      have := mul_le_mul (mul_le_mul t1 t2 p2 (by positivity)) (E (r.κ + c.1 + c'.1)).2 (E _).1
        (by positivity)
      push_cast at this
      convert this using 1 <;> ring
    · simp only [splS, sB, sumN_eq]
      push_cast
      rw [mul_sum, sum_div]
      refine sum_le_sum fun ρ hρ => ?_
      have hρ := mem_range.1 hρ
      have E := hE ρ 0 le_rfl (by positivity)
      have := mul_le_mul_of_nonneg_left (mul_le_mul (r.rt_spec h (y' := r.κ + ρ) (x := r.a - ρ) (y := r.κ)
        (by omega) (by omega) (by omega) 1 (r.L * (2 * ρ)) (r.L * r.η * ρ)) E.2 E.1 (by positivity))
        (Nat.cast_nonneg (r.n.choose 2))
      rw [← Nat.choose_two_right]
      convert this using 1
      · rw [← pow_mul, ← pow_mul, ← pow_mul]; push_cast; ring
      · ring
  · unfold projP
    gcongr ?_ + _
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (r.rt_spec h (by omega) (by omega) (by omega) _ _ _)
    push_cast
    rw [← pow_mul, ← pow_mul]; ring

lemma ecal {J : Type} [Fintype J] {N : J → ℕ} (hp : Fintype.card J = r.p) (h0 : 0 < r.p)
    (hN : 2 ^ r.lp ≤ ∏ j, N j) {δ0 : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (ho : (δ0 + c * ∑ j, (N j : ℚ)) * 2 ^ 20 ≤ r.off) (δ : ℕ) : Ecal N (δ + δ0) c ≤ r.en δ / r.ed := by
  unfold Ecal en ed
  rw [hp, ← div_div]
  push_cast
  rw [← div_pow]
  gcongr ?_ ^ _ / ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℚ) < r.p := by positivity
    nlinarith
  · exact_mod_cast hN

variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K]

/-- a checked row gives the conclusion of the pin bound (PinOK) with errors 2^-l0, 2^-l1, for any generator with
seed bound E(δ + δ0, c0 + ω) (two coins: δ0 = 0, c0 = (w'-1)/|K|; one coin: δ0 = χ(w'-1), c0 = 0) -/
theorem OK.pinOK {r : Row} (H : r.OK) (hF : Fintype.card F = 2 ^ r.L) (hι : Fintype.card ι = r.n)
    (hp : Fintype.card J = r.p) (h0 : 0 < r.p) {N : J → ℕ} (hN : 2 ^ r.lp ≤ ∏ j, N j) {δ0 δm : ℕ}
    {c0 : ℚ} (hc : 0 ≤ c0)
    (ho : (δ0 + (c0 + 2 ^ r.lτ / 2 ^ (r.L * r.η * r.D)) * ∑ j, (N j : ℚ)) * 2 ^ 20 ≤ r.off)
    {Ω : Type} [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K}
    (G : SGen F ξ φ r.D δm 0 fun δ om => Ecal N (δ + δ0) (c0 + om)) (hδ : r.κ + 2 * r.t0 ≤ δm + 2)
    (x : ι → F) (v : ι → R → F) :
    PinOK (Fin r.η → F) ξ φ x v r.κ r.a r.D' r.s0 (1 / 2 ^ r.l0) (1 / 2 ^ r.l1) := by
  classical
  have := base_bound_gen (by rw [hF, hι]; exact H.par) G hδ x v
  rw [hF, hι] at this
  exact this.mono (H.pin _ fun δ om o1 o2 => ⟨G.pos δ om o1, (Ecal_mono N le_rfl (by positivity)
    (by gcongr)).trans (r.ecal hp h0 hN (by positivity) ho δ)⟩) H.proj
end Row
end SampledLists
#print axioms SampledLists.Row.ok
#print axioms SampledLists.Row.OK.pinOK

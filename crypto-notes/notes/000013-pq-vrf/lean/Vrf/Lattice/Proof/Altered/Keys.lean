import Vrf.Lattice.Proof.Altered.KeysCover
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Lattice.Proof.Bytes.Small
/-! # Uniform keys are rarely loose, and a fine state rarely clashes -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Lattice.Streams Unpred Vrf.Math Vrf.Math.Negacyclic
open scoped ENNReal
variable {P : Params} {e : ℕ}

/-- c·(a/b)^n ≤ 2^-N. -/
def Few (c a b n N : ℕ) : Prop := b ≠ 0 ∧ c * a ^ n * 2 ^ N ≤ b ^ n
instance (c a b n N : ℕ) : Decidable (Few c a b n N) := inferInstanceAs (Decidable (_ ∧ _))
theorem Few.le {c a b n N : ℕ} (h : Few c a b n N) : (c : ℝ≥0∞) * (a / b) ^ n ≤ 2⁻¹ ^ N := by
  have : (0 : ℝ) < b := by have := h.1; positivity
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simpa using h.1))))
    (ENNReal.pow_ne_top (by simp))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  rw [div_pow, inv_pow, ← one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h.2
/-- The share of layer 1 or 2, for inputs that differ by less than 2^s, against all bodies. -/
def FewMasked (P : Params) (M : Masked) (s n N : ℕ) : Prop :=
  Few (256 ^ P.body) ((M.q / M.B + 64 * M.step) ⌈/⌉ 2 ^ (s + 2)) (2 ^ (M.logq - (s + 2))) (256 * n * M.ℓ) N
/-- Sixteen terms are at most 2^-(e + 4) each. -/
def Shares (P : Params) (e : ℕ) : Prop := e + 4 ≤ 3000 ∧ Few (256 ^ P.body * 256 ^ P.body) 2 P.p (P.bind * 256) (e + 4) ∧
  FewMasked P P.L1 9 P.n1 (e + 4) ∧ FewMasked P P.L2 (P.L1.logB * P.L1.ℓ + 2) P.n2 (e + 4) ∧
  Few (256 ^ P.body) 2 P.p (4 * P.n2 * 16) (e + 4) ∧ Few (256 ^ P.body) 2 P.p (P.r6 * P.n6 * 64) (e + 4) ∧
  Few (256 ^ P.body) 2 P.p (P.bind * 64) (e + 4)
instance (P : Params) (e : ℕ) : Decidable (Shares P e) := by unfold Shares FewMasked; infer_instance
theorem card_body : Fintype.card (Body P) = 256 ^ P.body := by simp
theorem taken_64 (r : ℕ) : taken 64 r 64 = 64 := by
  rw [taken, Finset.filter_true_of_mem fun u hu => by rw [Nat.div_eq_of_lt (Finset.mem_range.1 hu), Nat.zero_mod], Finset.card_range]

variable [NeZero P.q] (floors : FloorStep) (hP : Shape P) (hS : Shares P e)
include floors hP hS
theorem loose_le : mean (keys P) (fun k => ind (Loose k.1 k.2)) ≤ 2⁻¹ ^ (e + 4) := keys_t7 fun K A => by
  refine (mean_ind_mono _ fun t _ h => loose_cover (K := K) (K7 := ⟨t, A⟩) h).trans
    ((union_le fun u : Body P × Body P => differ_le hP.sized floors hP.prime hP.norm.2.2 A (dc K u.1) (dc K u.2)
      (fan K (low (dc K u.1)) (ds K u.1)) (fan K (low (dc K u.2)) (ds K u.2))).trans ?_)
  exact le_of_eq_of_le (congrArg (· * _) (congrArg Nat.cast (by simp))) hS.2.1.le
theorem clash_le (mir : Mirror) (same : SameBody) (given : MaskedGiven) (small : Small) (range : CutRange) (fanStep : FanStep)
    (bindStep : BindStep) (drawn : Unpred.Drawn) (R : Redraw) {y : State P} (hy : Fine y) :
    mean (keys P) (fun k => ind (Clash k.1 k.2 y)) ≤ 2⁻¹ ^ e := by
  obtain ⟨he, s0, s1, s2, s3, s6, s7⟩ := hS
  set ε : ℝ≥0∞ := 2⁻¹ ^ (e + 4)
  have sz := hP.sized
  obtain ⟨-, -, p1, p2, -, -, q1, q2⟩ := hP.digits
  have out (u) (hu : u ∈ uses P) : runOut P.stream u.1 u.2.1 u.2.2 ≤ ε :=
    (Main.sets.2 P hP.long u hu).trans (pow_le_pow_of_le_one zero_le (by simp) he)
  have hc : ∃ u, ¬ 4 ∣ low y.1 u := by
    obtain ⟨j, hj⟩ := hy.2.2
    exact ⟨⟨j, j.2.trans_le sz.T_le⟩, by rwa [low_apply, dif_pos j.2]⟩
  have step {q r n n' : ℕ} [NeZero q] {g : Mat r n n' → ℝ≥0∞} (g1 : ∀ A, g A ≤ 1) (hu : (0, q, 256 * n' * n * r) ∈ uses P)
      {ρ : ℝ≥0∞} (h : mean (anyMat q r n n') g ≤ Fintype.card (Body P) * ρ) (few : (256 ^ P.body : ℕ) * ρ ≤ ε) :
      mean (matLaw P.stream q r n n') g ≤ ε + ε :=
    (drawn _ _ _ _ _ g g1).trans (add_le_add (h.trans (card_body (P := P) ▸ few)) (out _ hu))
  have t1 : taken 1 4 64 = 16 := by decide
  have t4 : taken 4 4 64 = 16 := by decide
  have t16 : taken 16 4 64 = 16 := by decide
  have b0 : mean (keys P) (fun k => ind (∃ b, Hit0 y b k.1 k.2)) ≤ ε + ε := keys_t7 fun K A =>
    (union_le fun b => differ_le sz floors hP.prime hP.norm.2.2 A (dc K b) y.1 (fan K (low (dc K b)) (ds K b)) (y.expand K)).trans (le_add_right (le_trans (by
      rw [card_body]; exact mul_le_mul_left (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num)))) _) s0.le))
  have b1 : mean (keys P) (fun k => ind (∃ b, Hit1 y b k.1)) ≤ ε + ε := keys1 R fun K _ =>
    step (fun _ => mean_ind_le_one ..) (by simp [uses]) (union_le₂ fun b => by
      simpa only [Hit1, fun L => dz_congr { K with K1 := L } K] using maskedHit_le given P.L1 y.2.1 (dz K b) y.2.2.1 sz.digits.1 sz.even.1 p1 q1 hc) s1.le
  have b2 : mean (keys P) (fun k => ind (∃ b, Hit2 y b k.1)) ≤ ε + ε := keys2 R fun K _ =>
    step (fun _ => mean_ind_le_one ..) (by simp [uses]) (union_le₂ fun b =>
      maskedHit_le given P.L2 (y.middle K) (dm K b) y.2.2.2 sz.digits.2.1 sz.even.2.1 p2 q2 hc) s2.le
  have b3 : mean (keys P) (fun k => ind (∃ b, Hit3 y b k.1)) ≤ ε + ε := keys3 R fun K _ =>
    step (fun _ => ind_le_one _) (by simp [uses]) (union_le fun b => fanHit_le fanStep P.Δ_pos (by decide) K.K3.t (low y.1)
      (fun _ => ds K b) fun _ => y.stretch K) (t1 ▸ s3.le)
  have b4 : mean (keys P) (fun k => ind (∃ b, Hit4 y b k.1)) ≤ ε + ε := keys4 R fun K _ =>
    step (fun _ => ind_le_one _) (by simp [uses]) (union_le fun b => fanHit_le fanStep P.Δ_pos (by decide) K.K4.t (low y.1)
      (fan3 K (low y.1) (ds K b)) (fan3 K (low y.1) (y.stretch K))) (t4 ▸ s3.le)
  have b5 : mean (keys P) (fun k => ind (∃ b, Hit5 y b k.1)) ≤ ε + ε := keys5 R fun K _ =>
    step (fun _ => ind_le_one _) (by simp [uses]) (union_le fun b => fanHit_le fanStep P.Δ_pos (by decide) K.K5.t (low y.1)
      (fan4 K (low y.1) (ds K b)) (fan4 K (low y.1) (y.stretch K))) (t16 ▸ s3.le)
  have b6 : mean (keys P) (fun k => ind (∃ b, Hit6 y b k.1)) ≤ ε + ε := keys6 R fun K _ =>
    step (fun _ => ind_le_one _) (by simp [uses]) (union_le fun b => fanHit_le fanStep P.Δ_pos sz.r6_dvd K.K6.t (low y.1)
      (fan5 K (low y.1) (ds K b)) (fan5 K (low y.1) (y.stretch K))) (by rw [taken_64]; exact s6.le)
  have b7 : mean (keys P) (fun k => ind (∃ b, Hit7 y b k.1 k.2)) ≤ ε + ε := keys7 fun K t =>
    step (fun _ => ind_le_one _) (by simp [uses]) (union_le fun b => bindHit_le sz bindStep t y.1
      (fan K (low y.1) (ds K b)) (fan K (low y.1) (y.stretch K))) s7.le
  have or {E E' : Head P × Binding P → Prop} {a a'} (h : mean (keys P) (fun k => ind (E k)) ≤ a) (h' : mean (keys P) (fun k => ind (E' k)) ≤ a') :=
    (mean_ind_or_le (keys P) E E').trans (add_le_add h h')
  refine (mean_ind_mono _ fun k _ h => ?_).trans ((or b0 (or b1 (or b2 (or b3 (or b4 (or b5 (or b6 b7))))))).trans (le_of_eq ?_))
  · simpa only [exists_or] using clash_cover mir same small range hP hy h
  · have : (2⁻¹ : ℝ≥0∞) ^ e = 2 ^ 4 * ε := by
      rw [mul_comm, show ε = 2⁻¹ ^ e * 2⁻¹ ^ 4 from pow_add .., mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, mul_one]
    rw [this]; ring
omit floors hP hS
theorem keyBound_of (mir : Mirror) (same : SameBody) (given : MaskedGiven) (small : Small) (range : CutRange) (floors : FloorStep)
    (fanStep : FanStep) (bindStep : BindStep) (drawn : Unpred.Drawn) (R : Redraw) (hP : Shape P) (hS : Shares P e) : KeyBound P e :=
  ⟨(loose_le floors hP hS).trans (pow_le_pow_of_le_one zero_le (by simp) (by omega)),
    fun _ hy => clash_le floors hP hS mir same given small range fanStep bindStep drawn R hy⟩
omit [NeZero P.q]
theorem shapes : Sets Shape :=
  ⟨⟨allSized.1, Main.sets.1 _ (by simp), Negacyclic.Main.primes.1, by decide, by decide +kernel⟩,
    ⟨allSized.2.1, Main.sets.1 _ (by simp), Negacyclic.Main.primes.2.1, by decide, by decide +kernel⟩,
    ⟨allSized.2.2.1, Main.sets.1 _ (by simp), Negacyclic.Main.primes.2.1, by decide, by decide +kernel⟩,
    ⟨allSized.2.2.2, Main.sets.1 _ (by simp), Negacyclic.Main.primes.1, by decide, by decide +kernel⟩⟩
theorem shares : Sets (Shares · 2000) := by unfold Sets; decide +kernel
theorem keyBounds_of (mir : Mirror) (same : SameBody) (given : MaskedGiven) (small : Small) (range : CutRange) (floors : FloorStep)
    (fanStep : FanStep) (bindStep : BindStep) (drawn : Unpred.Drawn) (R : Redraw) : KeyBounds :=
  have k {P : Params} [NeZero P.q] := keyBound_of (P := P) (e := 2000) mir same given small range floors fanStep bindStep drawn R
  ⟨k shapes.1 shares.1, k shapes.2.1 shares.2.1, k shapes.2.2.1 shares.2.2.1, k shapes.2.2.2 shares.2.2.2⟩
end Vrf.Lattice.Altered

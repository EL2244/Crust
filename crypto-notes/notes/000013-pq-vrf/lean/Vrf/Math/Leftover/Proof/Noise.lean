import Vrf.Math.Leftover.Statement
/-! # The noise after rescaling: given the subset and the coins, it is linear in the key and the noises -/
noncomputable section
namespace Vrf.Leftover.Proof
open Classical Common Subgaussian Digest Real Finset
open scoped ENNReal

/-- `Thin`, at the arguments up to `L`. -/
def ThinTo {M : ℕ} (ψ : PMF (Fin M → ℤ)) (V L : ℝ) : Prop := ∀ l : ℝ, |l| ≤ L →
  mean (ψ.bind fun e => (unif _).map (subsetSum e)) (fun b => .ofReal (exp (l * b))) ≤ .ofReal (exp (V * l ^ 2 / 2))
section Tail
variable {K ι : Type} [Fintype ι] {M : ℕ} {χ : PMF K} {φ : K → ι → ℝ} {ψ : PMF (Fin M → ℤ)} {v V L ρ : ℝ}
theorem mgf (hv : 0 ≤ v) (hχ : Proxy χ φ v) (hψ : ThinTo ψ V L) (α : (Fin M → Bool) → ι → ℝ) (hα : ∀ u i, |α u i| ≤ ρ) (l : ℝ) (hl : |l| ≤ L) :
    (mean χ fun k => mean ψ fun e => mean (unif (Fin M → Bool)) fun u =>
      .ofReal (exp (l * (∑ i, α u i * φ k i + (subsetSum e u : ℤ))))) ≤
    .ofReal (exp ((V + v * Fintype.card ι * ρ ^ 2) * l ^ 2 / 2)) := by
  have key (u) : mean χ (fun k => .ofReal (exp (l * ∑ i, α u i * φ k i))) ≤ .ofReal (exp (v * Fintype.card ι * ρ ^ 2 * l ^ 2 / 2)) := by
    simp only [mul_sum, ← mul_assoc]
    refine (hχ fun i => l * α u i).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    have : ∑ i, (l * α u i) ^ 2 ≤ Fintype.card ι * (ρ ^ 2 * l ^ 2) :=
      (sum_le_sum (g := fun _ => ρ ^ 2 * l ^ 2) fun i _ => by
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hα u i)).1 (abs_le.1 (hα u i)).2) (sq_nonneg _)).trans_eq (by simp)
    nlinarith [mul_le_mul_of_nonneg_left this hv]
  have h := hψ l hl
  simp only [mean_bind, mean_map] at h
  rw [mean_comm]
  refine (mean_mono _ fun e _ => (mean_comm ..).le.trans (mean_mono _ fun u _ => ?_)).trans
    (?_ : (mean ψ fun e => mean (unif (Fin M → Bool)) fun u => .ofReal (exp (v * Fintype.card ι * ρ ^ 2 * l ^ 2 / 2)) *
      .ofReal (exp (l * (subsetSum e u : ℤ)))) ≤ _)
  · simp only [mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul_const]
    exact mul_le_mul_left (key u) _
  · simp only [mean_mul]
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
theorem chernoff (hv : 0 ≤ v) (hV : 0 < V) (hχ : Proxy χ φ v) (hψ : ThinTo ψ V L) (α : (Fin M → Bool) → ι → ℝ) (hα : ∀ u i, |α u i| ≤ ρ)
    {T : ℝ} (hT : 0 ≤ T) (hL : T / V ≤ L) : (mean χ fun k => mean ψ fun e => mean (unif (Fin M → Bool)) fun u =>
      ind (T < |∑ i, α u i * φ k i + (subsetSum e u : ℤ)|)) ≤
    .ofReal (2 * exp (-T ^ 2 / (2 * (V + v * Fintype.card ι * ρ ^ 2)))) := by
  set W := V + v * Fintype.card ι * ρ ^ 2 with hW
  have W0 : 0 < W := by positivity
  have t0 : 0 ≤ T / W := by positivity
  have t1 : |T / W| ≤ L := (abs_of_nonneg t0).trans_le
    ((div_le_div_of_nonneg_left hT hV (le_add_of_nonneg_right (by positivity))).trans hL)
  have pt (x : ℝ) : ind (T < |x|) ≤ .ofReal (exp (-(T / W * T))) * (.ofReal (exp (T / W * x)) + .ofReal (exp (-(T / W) * x))) := by
    by_cases h : T < |x|
    · rw [ind_pos h, ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, mul_add,
        ← exp_add, ← exp_add, ENNReal.one_le_ofReal]
      rcases lt_abs.1 h with h | h
      · exact le_add_of_le_of_nonneg (one_le_exp (by nlinarith)) (exp_pos _).le
      · exact le_add_of_nonneg_of_le (exp_pos _).le (one_le_exp (by nlinarith))
    · rw [ind_neg h]; exact zero_le
  refine (mean_mono _ fun k _ => mean_mono _ fun e _ => mean_mono _ fun u _ => pt _).trans ?_
  simp only [mean_mul, mean_add]
  refine (mul_le_mul_right (add_le_add (mgf hv hχ hψ α hα _ t1) (mgf hv hχ hψ α hα _ ((abs_neg _).trans_le t1))) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, neg_sq, ← two_mul, mul_left_comm,
    ← exp_add, ← hW]
  congr 3; field_simp; ring
end Tail

variable {q g Q Q' n d m M : ℕ}
/-- The floor, on an integer. -/
def floor (q : ℕ) (j : Fin g) (s : ℤ) : ℤ := (s * g + j.val - (g / 2 : ℕ)) / q
theorem floor_close (hq : 0 < q) (j : Fin g) (s : ℤ) : |(s : ℝ) - floor q j s * q / g| ≤ 1 / 2 + q / g := by
  have hg : (0 : ℝ) < g := by exact_mod_cast j.pos
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have h1 := Int.mul_ediv_add_emod (s * g + j.val - (g / 2 : ℕ)) q
  have h2 := Int.emod_lt_of_pos (s * g + j.val - (g / 2 : ℕ)) hq'
  have h3 := Int.emod_nonneg (s * g + j.val - (g / 2 : ℕ)) hq'.ne'
  have hj := j.isLt
  have b : 2 * |s * g - floor q j s * q| ≤ g + 2 * q := by
    have : s * g - floor q j s * q = (s * g + j.val - (g / 2 : ℕ)) % q - j.val + (g / 2 : ℕ) := by
      unfold floor; linear_combination -h1
    rw [this]; generalize (s * g + j.val - (g / 2 : ℕ) : ℤ) % q = r at *
    rcases abs_cases (r - j.val + (g / 2 : ℕ)) with h | h <;> omega
  have b' : 2 * |(s : ℝ) * g - floor q j s * q| ≤ g + 2 * q := by exact_mod_cast b
  rw [show (s : ℝ) - floor q j s * q / g = (s * g - floor q j s * q) / g by field_simp, abs_div, abs_of_pos hg, div_le_iff₀ hg,
    show (1 / 2 + (q : ℝ) / g) * g = g / 2 + q by field_simp]
  linarith
theorem rescale_cast [NeZero Q'] (h : Q' * g = Q * q) (hq : 0 < q) (j : Fin g) (s : ℤ) :
    rescale q Q j (s : ZMod Q') = (floor q j s : ℤ) := by
  have hz : (Q' : ℤ) * g = Q * q := by exact_mod_cast h
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have e := Int.mul_ediv_add_emod s Q'
  rw [rescale, ZMod.val_intCast, floor, show (s * g + j.val - (g / 2 : ℕ) : ℤ) = s % Q' * g + j.val - (g / 2 : ℕ) + Q * (s / Q') * q by
    linear_combination -g * e + s / Q' * hz, Int.add_mul_ediv_right _ _ hq']
  simp
variable [NeZero d]
theorem scalars_apply {α : Type} [CommRing α] (pos : Fin m → Fin d) (k : Vec n d ℤ) (b : Vec n d α) (i : Fin m) :
    scalars pos k b i = ∑ x : Fin n × Fin d, ((Digest.Poly.sign (pos i) x.2 : ℤ) * b x.1 (pos i - x.2)) * k x.1 x.2 := by
  rw [scalars, Digest.Poly.sum_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => (Digest.Poly.mul_apply ..).trans (sum_congr rfl fun v _ => ?_)
  rw [mul_assoc]; congr 1; unfold Digest.Poly.sign; split_ifs <;> simp
omit [NeZero d] in
theorem abs_sign (u v : Fin d) : |((Digest.Poly.sign u v : ℤ) : ℝ)| = 1 := by unfold Digest.Poly.sign; split_ifs <;> simp
theorem subset_pair (pos : Fin m → Fin d) (k : Vec n d ℤ) (a : Fin M → Vec n d (ZMod Q')) (e : Fin M → Fin m → ℤ) (u : Fin M → Bool) :
    subsetSum (fun j => (a j, fun i => scalars pos k (a j) i + e j i)) u =
      (subsetSum a u, fun i => scalars pos k (subsetSum a u) i + (subsetSum (fun j => e j i) u : ℤ)) := by
  let f : Vec n d (ZMod Q') →+ Fin m → ZMod Q' := AddMonoidHom.mk' (scalars pos k) fun b b' => by
    funext i; simp [scalars_apply, mul_add, add_mul, sum_add_distrib]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [subsetSum, Prod.fst_sum]; exact sum_congr rfl fun j _ => by split_ifs <;> rfl
  · change _ = f _ i + _
    simp only [subsetSum, Prod.snd_sum, map_sum, Finset.sum_apply, Int.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [f, scalars_apply]
/-- What the floor and the coin move, with the sign of the product. -/
def slip (q : ℕ) (c : Coin n d m g) (b : Vec n d (ZMod Q')) (w : Fin d) (x : Fin n × Fin d) : ℝ :=
  (Digest.Poly.sign w x.2 : ℤ) * ((((b x.1 (w - x.2)).val : ℤ) : ℝ) - floor q (c.1 x.1 (w - x.2)) (b x.1 (w - x.2)).val * q / g)
theorem near_of_small [NeZero Q'] (h : Q' * g = Q * q) (hq : 0 < q) (hg : 0 < g) (pos : Fin m → Fin d) (k : Vec n d ℤ) (c : Coin n d m g)
    (b : Vec n d (ZMod Q')) (e : Fin m → ℤ) {ρ E : ℝ} (hρ : 1 / 2 + (q / g : ℝ) ≤ ρ)
    (small : ∀ i, |∑ x, slip q c b (pos i) x * k x.1 x.2 + e i| ≤ E - ρ) :
    Near (E * g / q) (scalars pos k (hash q Q c b)) (guess q Q c fun i => scalars pos k b i + (e i : ZMod Q')) := by
  let s (i) : ℤ := ∑ x : Fin n × Fin d, Digest.Poly.sign (pos i) x.2 * (b x.1 (pos i - x.2)).val * k x.1 x.2 + e i
  let t (i) : ℤ := ∑ x : Fin n × Fin d, Digest.Poly.sign (pos i) x.2 * floor q (c.1 x.1 (pos i - x.2)) (b x.1 (pos i - x.2)).val * k x.1 x.2
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨fun i => floor q (c.2 i) (s i) - t i, fun i => ?_, funext fun i => ?_⟩
  · have cl := (floor_close hq (c.2 i) (s i)).trans hρ
    have id : ((floor q (c.2 i) (s i) - t i : ℤ) : ℝ) * q / g =
        (∑ x, slip q c b (pos i) x * k x.1 x.2 + e i) - (s i - floor q (c.2 i) (s i) * q / g) := by
      have : ∑ x, slip q c b (pos i) x * k x.1 x.2 + e i = s i - t i * q / g := by
        simp only [s, t, slip, Int.cast_add, Int.cast_sum, Int.cast_mul, sum_mul, sum_div]
        rw [add_sub_right_comm, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun x _ => by ring
      rw [this]; push_cast; ring
    have := (abs_sub _ _).trans (add_le_add (small i) cl)
    rw [← id, abs_div, abs_mul, abs_of_pos hq', abs_of_pos hg', div_le_iff₀ hg'] at this
    rw [le_div_iff₀ hq']; linarith
  · have e1 : scalars pos k b i + e i = (s i : ℤ) := by simp [s, scalars_apply]
    have e2 : scalars pos k (hash q Q c b) i = (t i : ℤ) := by
      simp only [t, scalars_apply, Int.cast_sum, Int.cast_mul]; rfl
    rw [guess, e1, e2, rescale_cast h hq]; push_cast; ring

/-- `Noise`, from the generating function near 0. -/
theorem noiseTo [NeZero g] [NeZero Q'] (pos : Fin m → Fin d) (χ : PMF (Vec n d ℤ)) (ψ : PMF (Fin M → Fin m → ℤ)) (v V L ρ E : ℝ)
    (h : Q' * g = Q * q) (hρ : 1 / 2 + (q / g : ℝ) ≤ ρ) (hE : ρ ≤ E) (hv : 0 ≤ v) (hV : 0 < V) (hL : (E - ρ) / V ≤ L)
    (hχ : Proxy χ (fun k (i : Fin n × Fin d) => k i.1 i.2) v) (hψ : ∀ i, ThinTo (ψ.map fun e j => e j i) V L)
    (a : Fin M → Vec n d (ZMod Q')) (c : Coin n d m g) :
    (mean χ fun k => mean ψ fun e => mean (unif (Fin M → Bool)) fun u =>
      let p := subsetSum (fun j => (a j, fun i => scalars pos k (a j) i + e j i)) u
      ind (¬ Near (E * g / q) (scalars pos k (hash q Q c p.1)) (guess q Q c p.2))) ≤ .ofReal (tail m (n * d) v V ρ E) := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun hq => by simp [hq, NeZero.ne] at h
  have one (i : Fin m) := chernoff hv hV hχ (hψ i) (fun u => slip q c (subsetSum a u) (pos i)) (ρ := ρ)
    (fun u x => by rw [slip, abs_mul, abs_sign, one_mul]; exact (floor_close hq _ _).trans hρ) (sub_nonneg.2 hE) hL
  simp only [mean_map, Fintype.card_prod, Fintype.card_fin] at one
  refine (mean_mono _ fun k _ => mean_mono _ fun e _ => mean_mono _ fun u _ => (?_ : _ ≤ ∑ i, ind (E - ρ <
    |∑ x, slip q c (subsetSum a u) (pos i) x * k x.1 x.2 + (subsetSum (fun j => e j i) u : ℤ)|))).trans ?_
  · refine (ind_mono fun hn => ?_).trans (ind_exists_mem_le univ _)
    by_contra hc
    push Not at hc
    simp only [subset_pair] at hn
    exact hn (near_of_small h hq (NeZero.pos g) pos k c _ _ hρ fun i => hc i (mem_univ i))
  · simp only [mean_sum]
    refine (sum_le_sum fun i _ => one i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), tail]
    congr 1; ring
theorem noise : Noise := fun _ _ _ _ _ _ _ _ _ _ _ pos χ ψ v V ρ E h hρ hE hv hV hχ hψ =>
  noiseTo pos χ ψ v V _ ρ E h hρ hE hv hV le_rfl hχ fun i l _ => hψ i l
end Vrf.Leftover.Proof

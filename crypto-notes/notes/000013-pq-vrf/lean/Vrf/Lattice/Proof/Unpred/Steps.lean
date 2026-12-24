import Vrf.Lattice.Proof.Unpred.Plan
import Vrf.Lattice.Proof.Moves.Digits
import Vrf.Lattice.Proof.Bytes.Coef
import Vrf.Lattice.Proof.Bytes.Message
import Vrf.Math.Cosets.Main
import Vrf.Math.Negacyclic.Main
/-! # One layer over a uniform matrix -/
noncomputable section
namespace Vrf.Lattice.Unpred
open Classical Common Vrf.Lattice.Streams Vrf.Math Vrf.Math.Negacyclic Finset
open scoped ENNReal

theorem phases : Phases := fun q r n n' M e s z z' c c' => by
  refine ⟨fun A a i k => ?_, fun A a i k => ?_⟩
  · have : (Layer.make q A M e s).phase c z a i - (Layer.make q A M e s).phase c z' a i = A.app (z - z') a i := by
      simp only [Layer.phase, Layer.make, Mat.app, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring
    rw [← Digest.Poly.sub_apply, this]; simp
  · have m (f : R) : coef (· % (q : ℤ)) f = f - ((q : ℤ) : R) * coef (· / (q : ℤ)) f := Digest.Poly.ext fun k => by
      rw [Digest.Poly.sub_apply, intCast_mul_apply]; exact Int.emod_def ..
    have : A.app (fun l => z l - z' l - (c - c') * s l) a i + (c - c') * (M a i + e a i) -
        ((Layer.make q A M e s).phase c z a i - (Layer.make q A M e s).phase c' z' a i) =
        ((q : ℤ) : R) * ((c - c') * coef (· / (q : ℤ)) (M a i + e a i - A.app s a i)) := by
      simp only [Layer.phase, Layer.make, m, Mat.app, mul_sub (A a i _), sum_sub_distrib, mul_left_comm _ (c - c'), ← mul_sum]
      ring
    exact Int.modEq_of_dvd ⟨_, (congrFun this k).trans (intCast_mul_apply ..)⟩

/-! ## Residues -/
section
variable {q r n n' : ℕ} [NeZero q]
theorem cast_app (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) (x : Vec n') (a i k) :
    (((liftMat A).app x a i k : ℤ) : ZMod q) = (∑ l, A a i l * red q x l) k := by
  have e (l) : Ring.cast (ZMod q) (liftMat A a i l) = A a i l := Digest.Poly.ext fun u => by
    simp [liftMat, liftVec]
  rw [← Ring.cast_apply, Mat.app, map_sum]; simp only [map_mul, e]
theorem Apart.cast {x : Vec n'} {off : Blocks r n} {φ φ'} (h : Apart q x off φ φ')
    (A : Fin r → Fin n → Fin n' → Digest.Poly 256 (ZMod q)) (a i k) :
    ((φ (liftMat A) a i k - φ' (liftMat A) a i k : ℤ) : ZMod q) = (∑ l, A a i l * red q x l) k + off a i k := by
  rw [(ZMod.intCast_eq_intCast_iff ..).2 (h _ a i k), Int.cast_add, cast_app]
/-- The rows as one family. -/
theorem mean_anyMat (g : Mat r n n' → ℝ≥0∞) : mean (anyMat q r n n') g =
    mean (unif (Fin r × Fin n → Fin n' → Digest.Poly 256 (ZMod q))) fun A => g (liftMat fun a i => A (a, i)) := by
  rw [anyMat, mean_map, ← mean_unif_congr (Equiv.curry ..)]; rfl
end

/-! ## Layers 1 and 2 -/
theorem cut_eq (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ) : cut M m φ = Moves.result M m φ := by
  rw [cut, Moves.digits_masked]; rfl
theorem cutRange : CutRange := fun M n m φ i k => by
  rw [cut_eq, Moves.result]
  generalize List.foldl _ _ _ = y
  have W : (0 : ℤ) < M.B ^ M.ℓ := by simp [Masked.B]
  have := Int.emod_add_mul_ediv (y i k - m (Fin.last _) i k) (M.B ^ M.ℓ)
  have := Int.emod_nonneg (y i k - m (Fin.last _) i k) W.ne'
  have := Int.emod_lt_of_pos (y i k - m (Fin.last _) i k) W
  simp only [Digest.Poly.of_apply]
  constructor <;> linarith
/-- The result is congruent to the first digit modulo B. -/
theorem cut_first (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ) (h : 0 < M.ℓ) (i k) :
    cut M m φ i k ≡ (φ ⟨0, h⟩ i k % M.q - m 0 i k) / (M.q / M.B : ℕ) [ZMOD M.B] := by
  have := Moves.foldl_rel (fun d (y _ : Vec n) => if d = 0 then y = 0 else
      y i k ≡ (φ ⟨0, h⟩ i k % M.q - m 0 i k) / (M.q / M.B : ℕ) [ZMOD M.B]) M.ℓ (Moves.digit M m φ) (Moves.digit M m φ) 0 0
    (by simp) fun d y _ e => by
      rw [if_neg (by omega)]
      split_ifs at e with d0
      · obtain rfl : d = ⟨0, h⟩ := Fin.ext d0
        subst e; simpa [Moves.digit] using Int.mod_modEq ..
      · refine .trans (Int.modEq_iff_dvd.2 ?_) e
        simp only [Moves.digit, Digest.Poly.of_apply, sub_add_cancel_left, dvd_neg]
        exact (dvd_pow_self _ d0).mul_right _
  rw [if_neg h.ne'] at this
  rw [cut_eq, Moves.result]
  refine .trans (Int.modEq_iff_dvd.2 ?_) this
  simp only [Digest.Poly.of_apply, sub_sub_cancel]
  exact (dvd_pow_self _ h.ne').mul_right _
/-- Floors by W that agree modulo B come from numbers less than W apart modulo W·B. -/
theorem near_of_floor {a a' W B : ℤ} (hW : 0 < W) (h : a / W ≡ a' / W [ZMOD B]) :
    ∃ t, -W ≤ t ∧ t < W ∧ a - a' ≡ t [ZMOD W * B] := by
  obtain ⟨u, hu⟩ := h.dvd
  have := Int.emod_nonneg a hW.ne'; have := Int.emod_lt_of_pos a hW
  have := Int.emod_nonneg a' hW.ne'; have := Int.emod_lt_of_pos a' hW
  refine ⟨a % W - a' % W, by omega, by omega, Int.modEq_of_dvd ⟨u, ?_⟩⟩
  linear_combination Int.emod_add_mul_ediv a W - Int.emod_add_mul_ediv a' W + W * hu
theorem share_digit (M : Masked) [NeZero M.q] {s : ℕ} (h : s + M.logB ≤ M.logq) :
    Cosets.share (2 ^ s) (Cosets.interval M.q (-(M.q / M.B : ℕ)) (2 * (M.q / M.B))) ≤ 2 / M.B := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
  have e : M.q = 2 ^ s * (2 ^ t * M.B) := by rw [Masked.q, Masked.B, ht]; ring
  have e' : M.q / M.B = 2 ^ s * 2 ^ t := by rw [e, ← mul_assoc, Nat.mul_div_cancel _ (by simp [Masked.B])]
  rw [e']
  generalize M.q = q at *
  subst e
  refine (Cosets.share_interval_le (k := 2 ^ t * 2) _ (by ring_nf; rfl)).trans_eq ?_
  push_cast
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)
theorem maskedStep : MaskedStep := fun M _ n n' s x off φ φ' m m' hℓ hB hs hx h => by
  have : Pow2 M.q := ⟨_, rfl⟩
  have e : (M.q : ℤ) = (M.q / M.B : ℕ) * M.B := by
    exact_mod_cast (Nat.div_mul_cancel (pow_dvd_pow 2 (by omega))).symm
  have W : (0 : ℤ) < (M.q / M.B : ℕ) := by
    exact_mod_cast Nat.div_pos (Nat.pow_le_pow_right two_pos (by omega)) (Nat.two_pow_pos _)
  have := Cosets.box (d := 256) (q := M.q) (κ := Fin M.ℓ × Fin n) s x hx
    (fun j => Ring.cast _ (off j.1 j.2 - (m 0 j.2 - m' 0 j.2)))
    fun j _ => if j.1 = ⟨0, hℓ⟩ then Cosets.interval M.q (-(M.q / M.B : ℕ)) (2 * (M.q / M.B)) else Set.univ
  rw [mean_anyMat]
  refine (mean_ind_mono _ fun A _ hA => ?_).trans ((mean_ind ..).le.trans (this.trans ?_))
  · rintro ⟨a, i⟩ k
    split_ifs with ha
    swap; · trivial
    obtain rfl : a = _ := ha
    obtain ⟨t, t0, t1, ht⟩ := near_of_floor W ((cut_first M m _ hℓ i k).symm.trans ((hA i k).trans (cut_first M m' _ hℓ i k)))
    refine ⟨t, t0, by push_cast at *; omega, ?_⟩
    rw [← e, ← ZMod.intCast_eq_intCast_iff] at ht
    have := h.cast (fun a i => A (a, i)) ⟨0, hℓ⟩ i k
    simp only [Int.cast_sub, ZMod.intCast_mod] at ht this
    simp only [Digest.Poly.add_apply, Ring.cast_apply, Digest.Poly.sub_apply, Int.cast_sub, Cosets.app]
    linear_combination ht - this
  · rw [Fintype.prod_prod_type]
    refine (prod_le_prod' (g := fun a => if a = ⟨0, hℓ⟩ then (2 / M.B : ℝ≥0∞) ^ (256 * n) else 1) fun a _ => ?_).trans_eq (by simp)
    split_ifs
    · simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
      gcongr; exact share_digit M hs
    · exact prod_le_one' fun _ _ => prod_le_one' fun _ _ => Cosets.share_le_one _

/-! ## A prime modulus -/
theorem small : Small := fun q b κ w n x hq h hw hx hs => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
  have : ∑ j, x l j ^ 2 ≤ (256 * b ^ 2 : ℕ) :=
    (sum_le_card_nsmul _ _ _ fun j _ => (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hs l j) 2)).trans_eq (by simp)
  exact short 256 q κ w _ x l hq hl
    ((pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) this 256).trans_lt (by exact_mod_cast h)) hw
theorem floorStep : FloorStep := fun q Δ r n n' w s _ U x off φ φ' hΔ hU hx h => by
  intro f
  let pl (t : Fin r × Fin n × U) : (Fin r × Fin n) × Fin 256 := ((t.1, t.2.1), ⟨s + t.2.2, (hU _ t.2.2.2).2⟩)
  have win : Window w pl := by
    refine ⟨fun t t' e => ?_, fun _ => ⟨Fin.ofNat 256 s, fun t _ => ?_⟩⟩
    · simp only [pl, Prod.mk.injEq, Fin.mk.injEq] at e
      exact Prod.ext e.1.1 (Prod.ext e.1.2 (Subtype.ext (by omega)))
    · have := hU _ t.2.2.2
      rw [Digest.Poly.sub_val]; simp only [pl, Fin.le_def, Fin.val_ofNat]; split_ifs <;> omega
  let g (φ : Mat r n n' → Blocks r n) (A : Fin r × Fin n → Fin n' → Digest.Poly 256 (ZMod q)) (t : Fin r × Fin n × U) : ZMod q :=
    (φ (liftMat fun a i => A (a, i)) t.1 t.2.1 (pl t).2 : ℤ)
  have := agree 256 q Δ _ _ _ w _ pl (fun t => (off t.1 t.2.1 (pl t).2 : ℤ)) (g φ) (g φ') hΔ hx win fun A => funext fun t => by
    simpa [g, pick] using h.cast (fun a i => A (a, i)) t.1 t.2.1 (pl t).2
  have v (φ A t) : (((g φ A t).val / Δ : ℕ) : ℤ) = f (φ (liftMat fun a i => A (a, i))) t.1 t.2.1 t.2.2 := by
    rw [Int.natCast_div, ZMod.val_intCast]; simp only [f]; rw [at'_of_lt]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← mul_assoc, ← mean_ind] at this
  simp only [mean_anyMat]
  refine ⟨(mean_ind_mono _ fun A _ hA t => ?_).trans this.1, fun h1 h2 => (mean_ind_mono _ fun A _ hA t => ?_).trans (this.2 h1 h2)⟩
  · exact Int.natCast_inj.1 (by rw [v, v]; exact hA _ _ _ t.2.2.2)
  · exact Int.natCast_modEq_iff.1 (by rw [v, v]; exact hA _ _ _ t.2.2.2)
theorem fanStep : FanStep := fun q Δ τ r n n' w j _ K K' c c' z z' x off hΔ hr hj hw hx h => by
  intro f f'
  have hτ := stride_pos hr
  have lt {j u : ℕ} (hj : j < r * τ) (hu : u ∈ range w) (h0 : u / τ % r = 0) : u + j / τ * τ < 256 := by
    simpa [h0] using fan_place_lt hr hj ((mem_range.1 hu).trans_le hw)
  have := floorStep q Δ r n n' w (j / τ * τ) {u ∈ range w | u / τ % r = 0} x off _ _ hΔ (fun u hu => by
    rw [mem_filter] at hu; exact ⟨mem_range.1 hu.1, add_comm u _ ▸ lt hj hu.1 hu.2⟩) hx h
  have v (a : Fin r) (u) (hu : u ∈ ({u ∈ range w | u / τ % r = 0} : Finset ℕ)) : ∃ k, ∀ (K : Layer r n n') c z i,
      at' (K.phase (strided τ (j % τ) c) (z (j % τ)) a i) (j / τ * τ + u) % q / Δ = fanLayer q Δ τ K c z j i k := by
    rw [mem_filter] at hu
    have := lt (j := a * τ) (Nat.mul_lt_mul_of_pos_right a.2 hτ) hu.1 hu.2
    rw [Nat.mul_div_cancel _ hτ] at this
    refine ⟨⟨_, this⟩, fun K c z i => ?_⟩
    rw [fanLayer_apply K c z hr j i _ a (by
      rw [Nat.add_mul_div_right _ _ hτ, Nat.add_mod, hu.2, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.2]), fanPhase,
      at'_coef (f := (· % (q : ℤ))) (Int.zero_emod _), Nat.add_sub_cancel, add_comm]
  refine ⟨(mean_ind_mono _ fun A _ hA a i u hu => ?_).trans this.1,
    fun h1 h2 => (mean_ind_mono _ fun A _ hA a i u hu => ?_).trans (this.2 h1 h2)⟩ <;> obtain ⟨k, hk⟩ := v a u hu <;> beta_reduce <;> rw [hk, hk]
  exacts [congrFun (congrFun hA i) k, hA i k]
theorem bindStep : BindStep := fun P _ w K K' c c' z z' j x off hP hw hx h => by
  have := (floorStep P.q P.Δ 1 _ _ w 0 (range w) x off _ _ P.Δ_pos (fun u hu => by rw [mem_range] at hu; omega) hx h).1
  rw [one_mul, card_range] at this
  refine (mean_ind_mono _ fun A _ hA a i u hu => ?_).trans this
  have : 0 + u < 256 := by rw [mem_range] at hu; omega
  beta_reduce
  rw [Subsingleton.elim a 0, at'_of_lt _ this, at'_of_lt _ this]
  exact bindCells_inj hP hA j i _
end Vrf.Lattice.Unpred

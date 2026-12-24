import SharpSplitRowCertificate
import SharpPackedSkippedPins

/-! Sharper packed form: theorem and row checker. -/
open Finset Module
namespace SampledLists
open PinProtocolCounts
open UniformProbability (Pr)

section
variable {F ι R J K : Type} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype J]
  [Field K] [Algebra F K] [Fintype K]

theorem Row.OKSharp.pinOK' {r : Row} {θ e2n} (H : r.OKSharp θ e2n) (hF : Fintype.card F = 2 ^ r.L)
    (hι : Fintype.card ι = r.n) (hp : Fintype.card J = r.p) (h0 : 0 < r.p) {N : J → ℕ}
    (hN : 2 ^ r.lp ≤ ∏ j, N j) {δm : ℕ} {c0 : ℚ} (hc : 0 ≤ c0)
    (ho : (c0 + 2 ^ r.lτ / 2 ^ (r.L * r.η * r.D)) * (∑ j, (N j : ℚ)) * 2 ^ 20 ≤ r.off)
    {Ω : Type} [Fintype Ω] {ξ : Ω → J → K} {φ : Ω → J → R → K}
    (G : SGen F ξ φ r.D δm 0 fun δ om => Ecal N δ (c0 + om)) (hδ : r.κ + 2 * r.t0 ≤ δm + 2)
    (x : ι → F) (v : ι → R → F) {E2 : ℕ → ℚ} (hE2 : ∀ m, 0 ≤ E2 m ∧ E2 m ≤ e2n m / r.ed)
    (hS : ∀ m ρ (T : Finset ι), r.κ + m ≤ r.a → Tr x T → T.card = r.κ + m →
      Pr (fun ω => SpT x v r.κ T m ρ (ξ ω) (φ ω)) ≤ spB (Fintype.card F) r.p θ E2 m ρ) :
    PinOK (Fin r.η → F) ξ φ x v r.κ r.a r.D' r.s0 (1 / 2 ^ r.l0) (1 / 2 ^ r.l1) := by
  classical
  have q1 : (0 : ℚ) ≤ Fintype.card F - 1 := sub_nonneg.2 (by exact_mod_cast Fintype.card_pos)
  have := sharp_bound_gen (by rw [hF, hι]; exact H.par) G hδ x v (r.mq θ e2n)
    (sp := fun ρ => spB (Fintype.card F) r.p θ E2 (r.mq θ e2n ρ) ρ)
    (fun ρ => by have := (hE2 (r.mq θ e2n ρ)).1; unfold spB cS; positivity)
    fun ρ _ n T a b => hS _ ρ T n.2 a b
  rw [hF, hι] at this
  exact this.mono (H.pin _ (fun δ om o1 o2 => ⟨G.pos δ om o1, (Ecal_mono N le_rfl (by positivity)
    (by gcongr)).trans (r.ecal hp h0 hN (δ0 := 0) (c := c0 + 2 ^ r.lτ / 2 ^ (r.L * r.η * r.D))
      (by positivity) (by simpa using ho) δ)⟩) E2 hE2) H.proj
end

lemma cS_mono {q : ℕ} (hq : 1 < q) (p m : ℕ) : cS q 0 m ≤ cS q p m := by
  have q1 : (0 : ℚ) < q - 1 := sub_pos.2 (by exact_mod_cast hq)
  have : 1 ≤ (q : ℚ) / (q - 1) := by rw [one_le_div q1]; linarith
  unfold cS
  gcongr <;> omega

/-- one class of size ≥ 2^g: z = zn/2^20, t = tn/(2^20 2^k), t + ε ≤ un/(2^20 2^k) -/
def ClsOK (L k w M g zn tn un : ℕ) : Prop := g ≤ k ∧
  allN (fun δ => Nat.ble ((δ * 2 ^ (k - g) + w) * (2 ^ 20 * (2 ^ 20) ^ δ)) (tn * zn ^ δ)) (M + 1) = true ∧
  (tn : ℚ) / (2 ^ 20 * 2 ^ k) + ((1 + 1 / 2 ^ L) * (w / 2 ^ k) + 2 / 2 ^ L * (M / 2 ^ g)) ≤
    un / (2 ^ 20 * 2 ^ k)
instance (L k w M g zn tn un) : Decidable (ClsOK L k w M g zn tn un) := by unfold ClsOK; infer_instance

lemma ClsOK.spec {L k w M g zn tn un N : ℕ} (h : ClsOK L k w M g zn tn un) (hN : 2 ^ g ≤ N) {m : ℕ}
    (hm : m ≤ M) : (m : ℚ) / N + w / 2 ^ k ≤ tn / (2 ^ 20 * 2 ^ k) * (zn / 2 ^ 20) ^ m ∧
    (tn : ℚ) / (2 ^ 20 * 2 ^ k) + ((1 + 1 / 2 ^ L) * (w / 2 ^ k) + 2 / 2 ^ L * (m / N)) ≤
      un / (2 ^ 20 * 2 ^ k) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨(one_cls m w a hN).trans ?_, le_trans ?_ c⟩
  · have := allN_spec b m (by omega)
    rw [Nat.ble_eq] at this
    have : ((m * 2 ^ (k - g) + w) * (2 ^ 20 * (2 ^ 20) ^ m) : ℚ) ≤ tn * zn ^ m := by exact_mod_cast this
    clear b c
    rw [div_pow, div_mul_div_comm, mul_right_comm, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rwa [le_div_iff₀ (by positivity)]
  · clear b c
    gcongr
    exact_mod_cast hN

def e2Q (r : Row) (c1 zn u1 u2 m : ℕ) : ℕ :=
  zn ^ (m - 2) * (u1 ^ c1 * u2 ^ (r.p - c1)) * ((r.p * 2 ^ 20) ^ r.p * 2 ^ r.lp) /
    ((2 ^ 20) ^ (m - 2) * (2 ^ 20 * 2 ^ (r.L * r.D)) ^ r.p) + 1

lemma e2Q_spec (r : Row) (h0 : 0 < r.p) {c1 : ℕ} (hc : c1 ≤ r.p) (zn u1 u2 m : ℕ) :
    ((zn : ℚ) / 2 ^ 20) ^ (m - 2) * (((u1 : ℚ) / (2 ^ 20 * 2 ^ (r.L * r.D))) ^ c1 *
      ((u2 : ℚ) / (2 ^ 20 * 2 ^ (r.L * r.D))) ^ (r.p - c1)) ≤ e2Q r c1 zn u1 u2 m / r.ed := by
  rw [div_pow, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hc, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by unfold Row.ed; positivity)]
  refine le_trans (le_of_eq ?_) ((fin_div (zn ^ (m - 2)) (u1 ^ c1 * u2 ^ (r.p - c1))
    ((r.p * 2 ^ 20) ^ r.p * 2 ^ r.lp) ((2 ^ 20) ^ (m - 2) * (2 ^ 20 * 2 ^ (r.L * r.D)) ^ r.p)
    (by positivity)).trans (le_of_eq ?_))
  · simp only [Row.ed, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  · rw [e2Q]; simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

theorem certQ_of (r : Row) {θ n k a L D η w l0 l1 D' s0 p lp tot c1 g1 g2 zn u1 u2 : ℕ} (t1 t2 : ℕ)
    (H : r.OKSharp θ (e2Q r c1 zn u1 u2))
    (h : (r.n = n ∧ r.κ = k - 1 ∧ r.a = a ∧ r.L = L ∧ r.D = D ∧ r.η = η ∧ r.l0 = l0 ∧ r.l1 = l1 ∧
      r.D' = D' ∧ r.s0 = s0 ∧ r.p = p ∧ r.lp = lp) ∧ 0 < p ∧ 0 < w ∧ 2 * D * D ≤ θ + 2 * D ∧
      (1 : ℚ) ≤ zn / 2 ^ 20 ∧ ClsOK L (L * D) w (r.a - r.κ) g1 zn t1 u1 ∧
      ClsOK L (L * D) w (r.a - r.κ) g2 zn t2 u2 ∧
      (((w - 1 : ℕ) : ℚ) / 2 ^ (L * D) + 2 ^ r.lτ / 2 ^ (L * η * D)) * tot * 2 ^ 20 ≤ r.off) :
    CertP n k a L D η w l0 l1 D' s0 p lp tot c1 g1 g2 := by
  obtain ⟨⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h0, hw, hθ, hz, d1, d2, c2⟩ := h
  intro F ι R K _ _ _ _ _ _ _ _ e be A big hF hK hι he hb hA hS ht hl hc b1 b2 x v
  have hN : ∀ j, 0 < (A j).card := fun j => lt_of_lt_of_le (Nat.two_pow_pos _) (b2 j)
  have cK : (Fintype.card K : ℚ) = 2 ^ (r.L * r.D) := by
    rw [Module.card_eq_pow_finrank (K := F), hK, hF, pow_mul]; simp
  have cF : (Fintype.card F : ℚ) = 2 ^ r.L := by rw [hF]; simp
  have ht' : ∑ j, ((A j).card : ℚ) ≤ tot := by exact_mod_cast ht
  have hp : Fintype.card (Fin r.p) = r.p := Fintype.card_fin _
  have hc' : c1 ≤ r.p := by simpa [hc] using card_le_univ big
  have hD := H.par.hD
  rw [← hk]
  refine H.pinOK' hF hι hp h0 hl (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_trans ?_ c2)
    (gen_two' he hb (hp.symm ▸ h0) A hA hN hS (r.κ + 2 * r.t0)) (by omega) x v
    (fun m => ⟨by clear c2 hz ht'; positivity, e2Q_spec r h0 hc' zn u1 u2 m⟩) fun m ρ T hm b c => ?_
  · rw [cK]; clear c2 hz; gcongr
  clear c2 H ht'
  refine (split_bound_pk_sharp (X := max ρ (3 * ρ + θ + 1 - m)) b c he hb hK hD hθ hw A hN hS (by omega) (by omega) hz
    (t := fun j => if j ∈ big then t1 / (2 ^ 20 * 2 ^ (r.L * r.D)) else t2 / (2 ^ 20 * 2 ^ (r.L * r.D)))
    fun j δ hδ => ?_).trans ?_
  · rw [cK]
    split_ifs with hj
    exacts [(d1.spec (b1 j hj) (by omega)).1, (d2.spec (b2 j) (by omega)).1]
  clear hz
  have q1 : (0 : ℚ) ≤ Fintype.card F - 1 := sub_nonneg.2 (by exact_mod_cast Fintype.card_pos)
  have pos : ∀ j, (0 : ℚ) ≤ (if j ∈ big then t1 / (2 ^ 20 * 2 ^ (r.L * r.D)) else
      t2 / (2 ^ 20 * 2 ^ (r.L * r.D)) : ℚ) + ((1 + 1 / Fintype.card F : ℚ) * (w / Fintype.card K) +
      2 / Fintype.card F * (m / (A j).card)) := fun j => by split_ifs <;> positivity
  refine mul_le_mul (mul_le_mul_of_nonneg_right (cS_mono Fintype.one_lt_card _ _) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_nonneg (by positivity) (prod_nonneg fun j _ => pos j)) (by unfold cS; positivity)
  refine (prod_le_prod₀ (g := fun j => if j ∈ big then (u1 / (2 ^ 20 * 2 ^ (r.L * r.D)) : ℚ) else
    u2 / (2 ^ 20 * 2 ^ (r.L * r.D))) (fun j _ => pos j) fun j _ => ?_).trans (le_of_eq ?_)
  · rw [cK, cF]
    split_ifs with hj
    exacts [(d1.spec (b1 j hj) (by omega)).2, (d2.spec (b2 j) (by omega)).2]
  · rw [prod_ite, prod_const, prod_const, filter_not, filter_mem_eq_inter, univ_inter,
      card_univ_diff, hc, hp]
end SampledLists
#print axioms SampledLists.certQ_of

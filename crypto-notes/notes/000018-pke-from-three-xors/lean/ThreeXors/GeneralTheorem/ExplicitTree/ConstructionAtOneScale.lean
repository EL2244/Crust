import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.GeneralTheorem.Parameters.ConstantsAtOneScale

/-! # The construction at one scale

The numbers are chosen as in Definition 29.3, with other constants, so that the conditions of all earlier steps hold in
every setting (Lemma 29.4). This gives a form of Proposition 29.10. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Unif Time Pke.WeakPrfs Pke.WeakPrfs.Lin
open Pke.Schemes (code Hidden imp_ex circU uCircuits_hidden)

/-- The parameters at one scale, with the inequalities between them. The weak pseudorandom function has depth W, the
circuit pair H has 2^(G z) hidden bits, and the encoding has bias 2^(-P z) and saves 2^(Λ z). The test fails with
probability 2^-J. The level L, the key lengths `lam` and `lam'` of the pads and the gates of H serve only the proof: the
code omits them, so the algorithms cannot depend on them. -/
structure ScaleOfSetting (m c k₁ k' : ℕ) : Type where
  B : Base Sig.ka m
  (W G P Λ J L lam lam' : ℕ)
  H : Hidden (Sig.R + 2) (W * B.z) (G * B.z)
  hG : G = (k₁ + 1) * (W + 1)
  hP : P = 30 * (B.ω * (c * (2 * (W + 11) + 1))) + 30
  /-- The circuit pair has many more hidden bits than a key has bits. -/
  keys : W * B.z + (Sig.R + 2 + 6) ≤ G * B.z
  /-- It also has many more hidden bits than levels. -/
  levels : 4 * (W + 11) + 10 ≤ 2 ^ (G * B.z)
  /-- The condition (M + D + 2)^(c (D + 1)) ≤ 2^u for public data, where D = 2 (W + 11) and M + D + 2 = 4^(G z). -/
  hu : 2 * (G * B.z) * (c * (2 * (W + 11) + 1)) ≤ B.u
  /-- There are no more hidden bits than entries of a table. -/
  gn : G * B.z ≤ B.n
  /-- The condition c (D + 1) ≤ u for public data. -/
  planes : c * (2 * (W + 11) + 1) ≤ B.u
  /-- The exponent P z of the encoding's bias is large enough for that of the noise, which is c u (D + 1). -/
  big : 30 * (c * B.u * (2 * (W + 11) + 1) + 1) ≤ P * B.z
  /-- The compression exponent ω u of the noise system pays for both the bias and the saving. -/
  room : P * B.z + Λ * B.z ≤ B.ω * B.u
  /-- The chunks are long enough for the generator's signature. -/
  wide : 2 * k' + 2 ≤ B.u

/-- The code of a setting and a scale has size 2^O(n), which is polynomial in the length of a table. -/
theorem size_of_setting_code_le {W ω z J n : ℕ} (hW : W ≤ n) (hω : ω ≤ n) (hJ : J ≤ 2 ^ n) (hz : z ≤ n) (pos : 2 ≤ n) :
    (Unif.Tree.node (Coded.enc (W, ω)) (Coded.enc (z, J, 2 ^ n))).size + 1 ≤ 2 ^ (5 * n) := by
  have a : (Unif.Tree.node (Coded.enc (W, ω)) (Coded.enc (z, J, 2 ^ n))).size =
      ((Coded.enc W).size + (Coded.enc ω).size + 1) +
        ((Coded.enc z).size + ((Coded.enc J).size + (Coded.enc (2 ^ n)).size + 1) + 1) + 1 := rfl
  have c : n < 2 ^ n := Nat.lt_two_pow_self
  have d : 2 ^ (n + 5) ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right two_pos (by omega)
  rw [a]
  simp only [size_enc_nat]
  rw [pow_add] at d
  omega

/-- Every setting satisfies the hypothesis of Theorem 18.14 on ω (Lemma 29.4(c)). -/
theorem setting_fits_tree {κ c₀ W j : ℕ} (h : Generic.Large κ c₀) (s : Generic.Setting c₀ W j) :
    Generic.segments κ * (Generic.segments κ + Generic.E κ * j + 2) ≤ 2 ^ j := by
  obtain ⟨-, two, hR, hE⟩ := h
  refine le_trans (Nat.mul_le_mul hR (show _ ≤ c₀ * (j + 2) from ?_)) (le_of_eq_of_le (by ring) s.2.2.1)
  have := Nat.mul_le_mul_right j hE
  rw [mul_add]
  omega

/-- In a setting, ω exceeds c₀ (W + 12)². The exponent of the bias is O(ω W) z, whereas that of the noise system's
saving is ω² z, and for large c₀ this leaves room for any ratio between the two. -/
theorem scaleSt (fit : TreeFitsCoordinates) (tabs : HardDataGiveEncoding) (gens : HardDataGiveGenerator)
    (laws : HypothesisGivesHardData) : OneScaleForAllSettings := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The absolute constants of the earlier steps.
  obtain ⟨k, c, kpos, tabs⟩ := tabs
  obtain ⟨k', hk'⟩ : ∃ k', Sig.ka * 5 + Sig.c₀ (2 * Sig.ka + 1) + Sig.frameLen (2 * Sig.ka + 1) 24 < k' :=
    ⟨_, Nat.lt_succ_self _⟩
  have : NeZero k' := ⟨(Nat.zero_lt_of_lt hk').ne'⟩
  have ka42 : 42 ≤ Sig.ka := by have := Sig.le_nB; unfold Sig.ka; omega
  obtain ⟨K, k₀, y₀, laws⟩ := laws
  obtain ⟨k₁, y₁, -, circ⟩ := circU (Sig.R + 2)
  -- The code of an index, from which all its numbers are computed.
  let par (a : ScaleOfSetting (k + k') c k₁ k') : Unif.Tree := Coded.enc (a.W, a.B.ω)
  let e := code par (fun a => a.B.z) ScaleOfSetting.J fun a => a.B.n
  have first : PTime e fun a => (a.W, a.B.ω) := PTree.self.fst
  have second : PTime e fun a => (a.B.z, a.J, 2 ^ a.B.n) := PTree.self.snd
  have hB : UBase e ScaleOfSetting.B := ⟨first.snd, second.fst, second.snd.snd⟩
  have hJ : PTime e ScaleOfSetting.J := second.snd.fst
  have hW : PTime e ScaleOfSetting.W := first.fst
  have hD : PTime e fun a => a.W + 11 := hW.addNat (.const 11)
  have hG : PTime e ScaleOfSetting.G := ((PTime.const (k₁ + 1)).mulNat hW.succ).congr ScaleOfSetting.hG
  have hP : PTime e ScaleOfSetting.P :=
    (((PTime.const 30).mulNat (hB.ω.mulNat ((PTime.const c).mulNat ((PTime.const 2).mulNat hD).succ))).addNat
      (.const 30)).congr ScaleOfSetting.hP
  have two {f : ScaleOfSetting (k + k') c k₁ k' → ℕ} (hf : PTime e f) (le : ∀ a, f a ≤ a.B.n) :
      PTime e fun a => 2 ^ f a :=
    .powNat (.const 2) hf (hB.points.pbound.two_pow_of_le le)
  -- One family of encodings and one of generators, over all parameters that satisfy the inequalities.
  obtain ⟨Y, ⟨i, hY⟩, encodings⟩ := tabs (e := e) (B := ScaleOfSetting.B) (D := fun a => 2 * (a.W + 11))
    (M := fun a => (2 ^ (a.G * a.B.z)) ^ 2 - (2 * (a.W + 11) + 2)) (p := fun a => a.P * a.B.z)
    (ℓ := fun a => a.Λ * a.B.z) (L := ScaleOfSetting.L) (L' := fun a => 2 * a.L) (lam := ScaleOfSetting.lam)
    (Nat.le_add_right ..) hB ((PTime.const 2).mulNat hD) hJ
    (two (hP.mulNat hB.z) fun a => by
      have := a.room
      have := a.B.fit.short
      unfold Base.u at *
      omega)
    (uCircuits_hidden ScaleOfSetting.H (two (hW.mulNat hB.z) fun a => by have := a.keys; have := a.gn; omega)
      (two (hG.mulNat hB.z) ScaleOfSetting.gn) hD)
    fun a => ⟨a.planes, (a.H.fits a.keys a.levels a.hu).1, (a.H.fits a.keys a.levels a.hu).2, a.big,
      (Nat.add_le_add_right a.big _).trans a.room⟩
  have generators := gens (k := k') (m := k + k') ka42 (by omega) (by omega) (by omega) (Nat.le_add_left ..)
    (L := ScaleOfSetting.L) (L' := fun a => 3 * (2 * a.L)) (lam := ScaleOfSetting.lam') hB hJ ScaleOfSetting.wide
    fun a => by omega
  obtain ⟨F, hF⟩ : ∃ F, F = K + c + 5 * i + 54 := ⟨_, rfl⟩
  refine ⟨_, par, _, _, _, _, _, _, fun a => _ ∧ _, F,
    encodings.mono fun _ => And.left, generators.mono fun _ => And.right, fun kk => ?_⟩
  clear encodings generators tabs gens hG hP two
  -- It remains to find such parameters in every setting. Take c₀ above all the constants.
  obtain ⟨c₀, hc⟩ : ∃ c₀, 256 + Generic.segments Sig.ka + Generic.E Sig.ka + k₀ + k₁ + 4 * (k₁ + 1) * c +
      (kk + 1) * (60 * c + 31) + 2 * (k + k') + y₀ + y₁ + Sig.R ≤ c₀ := ⟨_, le_rfl⟩
  have large : Generic.Large Sig.ka c₀ := ⟨by omega, by omega, by omega, by omega⟩
  refine ⟨c₀, large, fun W j set => ?_⟩
  have ωp := Nat.two_pow_pos j
  replace fit (z) (hz : 0 < z) : Fit Sig.ka ωp hz (Generic.U Sig.ka j * z) :=
    fit Sig.ka j z _ hz large.1 (setting_fits_tree large set) le_rfl
  -- Lemma 29.4: the separate lower bounds on ω = 2^j, where Q is c (D + 1).
  have lim {x : ℕ} (hx : x ≤ c₀) : x * ((W + 12) * (W + 12)) ≤ 2 ^ j := by
    refine le_trans ?_ set.2.2.2
    rw [sq (W + 12)]
    exact Nat.mul_le_mul_right _ (hx.trans ((Nat.le_self_pow two_ne_zero c₀).trans (Nat.le_mul_of_pos_left _ four_pos)))
  have lim' {x y : ℕ} (hx : x ≤ c₀) (hy : y ≤ W + 12) : x * y ≤ 2 ^ j :=
    le_trans (Nat.mul_le_mul_left _ (hy.trans (Nat.le_mul_self _))) (lim hx)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = c * (2 * (W + 11) + 1) := ⟨_, rfl⟩
  have QW : Q ≤ 2 * c * (W + 12) := by rw [hQ, mul_comm 2 c, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have labels_fit : k₀ * (W + 1) ≤ 2 ^ j := lim' (by omega) (by omega)
  have hidden_fit : (k₁ + 1) * (W + 1) ≤ 2 ^ j := lim' (by omega) (by omega)
  have gates_fit : 22 * (W + 6) ≤ 2 ^ j := lim' (by omega) (by omega)
  have pair_fits : 2 * ((k₁ + 1) * (W + 1)) * Q ≤ 2 ^ j :=
    le_trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
      (show W + 1 ≤ W + 12 by omega))) QW).trans_eq (by ring)) (lim (x := 4 * (k₁ + 1) * c) (by omega))
  have ratio_fits : (kk + 1) * (30 * Q + 31) ≤ 2 ^ j := by
    refine le_trans ?_ (lim' (x := (kk + 1) * (60 * c + 31)) (by omega) le_rfl)
    rw [mul_assoc] at QW ⊢
    refine Nat.mul_le_mul_left _ ?_
    rw [add_mul, mul_assoc]
    omega
  have signature_fits : 2 * (k + k') + 2 ≤ 2 ^ j := by
    simpa using lim' (x := 2 * (k + k') + 2) (y := 1) (by omega) (by omega)
  unfold HypI GeneralProof.U
  clear lim lim' QW set
  generalize Generic.U Sig.ka j = U at *
  generalize 2 ^ j = ω at *
  have depth_fits : Q ≤ ω := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) pair_fits
  -- The exponents of the bias and of the saving add up to at most ω² z.
  obtain ⟨P, hP⟩ : ∃ P, P = 30 * (ω * Q) + 30 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (k₁ + 1) * (W + 1) := ⟨_, rfl⟩
  have saving_fits : P + kk * (P + 1) ≤ ω * ω :=
    calc _ ≤ (kk + 1) * (P + 1) := by rw [add_mul, one_mul]; omega
      _ ≤ (kk + 1) * (ω * (30 * Q + 31)) := Nat.mul_le_mul_left _ (by rw [hP, mul_add ω, mul_left_comm ω]; omega)
      _ = ω * ((kk + 1) * (30 * Q + 31)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ratio_fits
  refine ⟨P, kk * (P + 1), le_rfl, fun z hz J L => ?_⟩
  -- Fix a scale z and a level L.
  have zpos : 0 < z := by omega
  have mul {a b : ℕ} (h : a ≤ b) : a * z ≤ b * z := Nat.mul_le_mul_right z h
  let B : Base Sig.ka (k + k') := ⟨ω, z, U * z, ωp, zpos, by omega, fit z zpos⟩
  have un : ω * z ≤ U * z := by
    have := (fit z zpos).short
    have := Nat.le_mul_of_pos_left (ω * z) ωp
    omega
  have zu : ω ≤ ω * z := Nat.le_mul_of_pos_right _ zpos
  have zn : z ≤ ω * z := Nat.le_mul_of_pos_left _ ωp
  have eL : F * (U * z) = K * (U * z) + c * (U * z) + 5 * (U * z) * i + 54 * (U * z) := by rw [hF]; ring
  have FL : 54 * L ≤ F * L := Nat.mul_le_mul_right _ (by omega)
  have ey : (W + 1) * z = W * z + z := by ring
  have Wz : W * 256 ≤ W * z := Nat.mul_le_mul_left _ (by omega)
  have eg : G * z = k₁ * ((W + 1) * z) + (W + 1) * z := by rw [hG]; ring
  have gu : G * z ≤ ω * z := mul (hG ▸ hidden_fit)
  -- Choose the key lengths and the circuit pair H so that the data are hard at level 6 L if the hypothesis holds.
  have law {k'' : ℕ} (pos : 0 < k'') (le : k'' ≤ k + k') := imp_ex 0 (p := F * (U * z) ≤ L ∧
      PadsI Sig.ka ω z (U * z) (2 ^ (F * L)) (lv (F * L)) ∧ HasWeakPrf (U * z) (W * z) W (F * L) ∧
      HintHardAt ((W + 1) * z) (F * L)) fun h =>
    laws (L := 3 * (2 * L)) (y := (W + 1) * z) B pos le (by omega) (by omega)
      ((mul_assoc ..).ge.trans (mul labels_fit)) (le_trans (by rw [mul_assoc, add_mul]; omega) (mul gates_fit))
      (show K * (U * z) ≤ _ by have := h.1; omega)
      (h.2.1.mono (pow (by omega)) (lv_le (by omega))) (h.2.2.1.mono (by omega)) (h.2.2.2.mono (by omega))
  obtain ⟨lam, hlam⟩ := law kpos (Nat.le_add_right ..)
  obtain ⟨lam', hlam'⟩ := law (Nat.zero_lt_of_lt hk') (Nat.le_add_left ..)
  obtain ⟨H, hard⟩ := imp_ex (Hidden.zero (Sig.R + 2) (W * z) (G * z)) (p := F * (U * z) ≤ L ∧
      HasWeakPrf (U * z) (W * z) W (F * L) ∧ HintHardAt ((W + 1) * z) (F * L)) fun h =>
    circ (n := U * z) (D := W) (y := (W + 1) * z) (L := 3 * (2 * L)) (by omega) (by omega) (by omega) (by omega)
      (by have := h.1; omega) (h.2.1.mono (by omega)) (h.2.2.mono (by omega))
  -- These are the parameters.
  let a : ScaleOfSetting (k + k') c k₁ k' :=
    ⟨B, W, G, P, kk * (P + 1), J, L, lam, lam', H, hG, hQ ▸ hP,
      show W * z + _ ≤ G * z by omega,
      le_trans (show _ ≤ G * z by omega) Nat.lt_two_pow_self.le,
      show 2 * (G * z) * _ ≤ ω * z by rw [← hQ, hG]; exact (le_of_eq (by ring)).trans (mul pair_fits),
      gu.trans un,
      hQ ▸ depth_fits.trans zu,
      show 30 * (c * (ω * z) * _ + 1) ≤ P * z by
        rw [show c * (ω * z) * (2 * (W + 11) + 1) = ω * Q * z by rw [hQ]; ring, hP, add_mul, mul_assoc 30]; omega,
      show P * z + _ * z ≤ ω * (ω * z) by rw [← add_mul, ← mul_assoc]; exact mul saving_fits,
      show _ ≤ ω * z by omega⟩
  refine ⟨a, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hJ hL hyp =>
    ⟨⟨⟨show c * (U * z) ≤ 2 * L by omega, hlam ⟨hL, hyp⟩, hard ⟨hL, hyp.2⟩⟩, ?_⟩, hlam' ⟨hL, hyp⟩⟩⟩
  -- The loss Y of the encoding is 2^O(n), which the step from level 2 L to level L absorbs.
  have size : (e a).size + 1 ≤ 2 ^ (5 * (U * z)) :=
    size_of_setting_code_le (W := W) (ω := ω) (z := z) (J := J) (n := U * z)
      (by omega) (by omega) hJ (by omega) (by omega)
  have small : Y a ≤ 2 ^ (5 * (U * z) * i) := (hY a).trans ((Nat.pow_le_pow_left size i).trans_eq (pow_mul ..).symm)
  show (2 ^ L + 1) * Y a ≤ 2 ^ (2 * L)
  have one := Nat.two_pow_pos L
  refine (Nat.mul_le_mul (show _ ≤ 2 ^ (L + 1) by rw [pow_succ]; omega) small).trans ?_
  rw [← pow_add]
  exact pow (by omega)

end Pke.GeneralProof

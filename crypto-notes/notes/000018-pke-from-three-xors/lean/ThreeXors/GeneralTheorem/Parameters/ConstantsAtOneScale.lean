import ThreeXors.GeneralTheorem.Parameters.EncodingAtOneScale
import ThreeXors.GeneralTheorem.Parameters.GeneratorAtOneScale
import ThreeXors.GeneralTheorem.Parameters.RowsAndQuadraticGenerator
import ThreeXors.GeneralTheorem.Parameters.TreeFitsCoordinates
import ThreeXors.GeneralTheorem.Parameters.WeakeningDepthAndSecurity
import ThreeXors.IndependentFactors.ShallowCircuit.CircuitsWithHiddenGates

/-! # Choosing the constants at one scale

The numbers are chosen as in Definition 29.3, with other constants, so that the conditions of all earlier steps hold
together (compare Lemma 29.4). This proves `AtOneScale`. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Unif Time Pke.WeakPrfs Pke.WeakPrfs.Lin
  Pke.LookupMatrices

/-- A witness can be chosen before knowing whether the hypothesis p holds. This lets the construction be defined without
assuming that anything is hard. -/
theorem imp_ex {β : Type} (b : β) {p : Prop} {q : β → Prop} (h : p → ∃ x, q x) : ∃ x, p → q x :=
  (Classical.em p).elim (fun a => (h a).imp fun _ c _ => c) fun a => ⟨b, fun c => (a c).elim⟩

/-- The parameters at one scale, with the inequalities between them. The weak pseudorandom function has depth W, the
circuit pair H has 2^(G z) hidden bits, and the encoding has bias 2^(-P z) and saves 2^(Λ z). The test fails with
probability 2^-J. The level L, the key lengths `lam` and `lam'` of the pads and the gates of H serve only the proof: the
code omits them, so the algorithms cannot depend on them. -/
structure ScaleParameters (m c k' : ℕ) : Type where
  B : Base Sig.ka m
  (W G P Λ J L lam lam' : ℕ)
  H : Hidden (Sig.R + 2) (W * B.z) (G * B.z)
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

/-- The code of an index has size 2^O(n), which is polynomial in the length of a table. -/
theorem code_le {π : Unif.Tree} {z J n : ℕ} (hπ : π.size ≤ z) (hJ : J ≤ 2 ^ z) (hz : z ≤ n) (pos : 0 < n) :
    (Unif.Tree.node π (Coded.enc (z, J, 2 ^ n))).size + 1 ≤ 2 ^ (5 * n) := by
  have a : (Unif.Tree.node π (Coded.enc (z, J, 2 ^ n))).size =
    π.size + ((Coded.enc z).size + ((Coded.enc J).size + (Coded.enc (2 ^ n)).size + 1) + 1) + 1 := rfl
  have b : 2 ^ z ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hz
  have c : z < 2 ^ z := Nat.lt_two_pow_self
  have d : 2 ^ (n + 4) ≤ 2 ^ (5 * n) := Nat.pow_le_pow_right two_pos (by omega)
  rw [a, size_enc_nat, size_enc_nat, size_enc_nat]
  rw [pow_add] at d
  omega

/-- The three objects at level 8 L give `Base.Laws` at level L, for some length of the pads' keys. -/
theorem hard_data_of_three_objects : ∃ K k₀ y₀ : ℕ, ∀ {ka m k w D y L : ℕ} (B : Base ka m),
    0 < k → k ≤ m → y₀ ≤ y → w ≤ y → k₀ * y ≤ B.u → 22 * (w + 6) ≤ B.u → K * B.n ≤ L →
    HasPads B.n B.g B.u (8 * L) → HasWeakPrf B.n w D (8 * L) → HintHardAt y (8 * L) → ∃ lam, B.Laws k lam L := by
  obtain ⟨K, k₀, y₀, laws⟩ := rows_and_generators_are_secure
  refine ⟨K, k₀, y₀, fun {ka m k w D y L} B kp km a b c d f pads prf hint => ?_⟩
  have fit := B.fit.mono (km.trans B.le)
  obtain ⟨lam, pad⟩ := pads _ _ _ _ _ fit rfl kp
  exact ⟨lam, fun label col => laws fit kp (B.fit.chunk.trans B.u_le) a b c d f prf hint label col (pad label col)⟩

/-- The depth W is linear in j, so ω = 2^j eventually exceeds every fixed polynomial in W. The exponent of the bias is
O(ω W) z, whereas the noise system saves ω² z, and this leaves room for any ratio between the two. -/
theorem scaleU : AtOneScale := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- The absolute constants of the earlier steps.
  obtain ⟨k, c, kpos, tabs⟩ := tabs
  obtain ⟨k', hk'⟩ : ∃ k', Sig.ka * 5 + Sig.c₀ (2 * Sig.ka + 1) + Sig.frameLen (2 * Sig.ka + 1) 24 < k' :=
    ⟨_, Nat.lt_succ_self _⟩
  have : NeZero k' := ⟨(Nat.zero_lt_of_lt hk').ne'⟩
  obtain ⟨K, k₀, y₀, laws⟩ := hard_data_of_three_objects
  obtain ⟨k₁, y₁, -, circ⟩ := circU (Sig.R + 2)
  obtain ⟨E, j₀, Epos, fit⟩ := fits_gen Sig.ka (k + k') 3
  -- The code of an index, from which all its numbers are computed.
  let par (a : ScaleParameters (k + k') c k') : Unif.Tree := Coded.enc (a.B.ω, a.B.g, a.W, a.G, a.P)
  let e := code par (fun a => a.B.z) ScaleParameters.J fun a => a.B.n
  have first : PTime e fun a => (a.B.ω, a.B.g, a.W, a.G, a.P) := PTree.self.fst
  have second : PTime e fun a => (a.B.z, a.J, 2 ^ a.B.n) := PTree.self.snd
  have hB : UBase e ScaleParameters.B := ⟨first.fst, first.snd.fst, second.fst, second.snd.snd⟩
  have hJ : PTime e ScaleParameters.J := second.snd.fst
  have hW : PTime e ScaleParameters.W := first.snd.snd.fst
  have hD : PTime e fun a => a.W + 11 := hW.addNat (.const 11)
  -- One family of encodings and one of generators, over all parameters that satisfy the inequalities.
  obtain ⟨Y, ⟨i, hY⟩, encodings⟩ := tabs (e := e) (B := ScaleParameters.B) (D := fun a => 2 * (a.W + 11))
    (M := fun a => (2 ^ (a.G * a.B.z)) ^ 2 - (2 * (a.W + 11) + 2)) (p := fun a => a.P * a.B.z)
    (ℓ := fun a => a.Λ * a.B.z) (L := ScaleParameters.L) (L' := fun a => 2 * a.L) (lam := ScaleParameters.lam)
    (Nat.le_add_right ..) hB ((PTime.const 2).mulNat hD) hJ
    (hB.two_pow (first.snd.snd.snd.snd.mulNat hB.z) fun a => by
      have := a.room
      have := a.B.fit.short
      unfold Base.u at *
      omega)
    (uCircuits_hidden ScaleParameters.H (hB.two_pow (hW.mulNat hB.z) fun a => by have := a.keys; have := a.gn; omega)
      (hB.two_pow (first.snd.snd.snd.fst.mulNat hB.z) ScaleParameters.gn) hD)
    fun a => ⟨a.planes, (a.H.fits a.keys a.levels a.hu).1, (a.H.fits a.keys a.levels a.hu).2, a.big,
      (Nat.add_le_add_right a.big _).trans a.room⟩
  have generators := hasGenerator_of_hard_data (k := k') (L := ScaleParameters.L) (L' := fun a => 3 * (2 * a.L))
    (lam := ScaleParameters.lam') (by have := Sig.le_nB; unfold Sig.ka; omega) (by omega) (by omega) (by omega)
    (Nat.le_add_left ..) hB hJ ScaleParameters.wide fun a => by omega
  refine ⟨E, Epos, _, par, _, _, _, _, _, _, fun a => _ ∧ _,
    encodings.mono fun _ => And.left, generators.mono fun _ => And.right, fun kk x => ?_⟩
  clear encodings generators tabs
  -- It remains to find such parameters. Take j so large that ω = 2^j exceeds a polynomial in the depth W.
  have ev : ∀ᶠ j : ℕ in atTop, (k₀ + k₁ + 23 + 2 * (k₁ + 1) * (c * (2 * (x * (j + 1) + 11) + 1))) * (x * (j + 1) + 6) +
      (kk + 1) * (30 * (c * (2 * (x * (j + 1) + 11) + 1)) + 31) + 2 * (k + k') + 2 ≤ 2 ^ j := by growth
  obtain ⟨j₁, ev⟩ := eventually_atTop.1 ev
  refine ⟨j₀ + j₁, fun j hj g g2 gg => ?_⟩
  have gp : 0 < g := by omega
  have big := ev j (by omega)
  obtain ⟨t₀, fit⟩ := fit j (by omega) g gp gg
  obtain ⟨W, hW⟩ : ∃ W, W = x * (j + 1) := ⟨_, rfl⟩
  rw [← hW] at big ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = c * (2 * (W + 11) + 1) := ⟨_, rfl⟩
  rw [← hQ] at big
  obtain ⟨ω, hω⟩ : ∃ ω, ω = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 2 ^ (E * j) := ⟨_, rfl⟩
  have Upos : 0 < U := hU ▸ Nat.two_pow_pos _
  rw [← hω, ← hU] at fit ⊢
  rw [← hω] at big
  -- The separate lower bounds on ω, where Q is c (D + 1).
  have e₀ : (k₀ + k₁ + 23 + 2 * (k₁ + 1) * Q) * (W + 6) =
    k₀ * (W + 6) + (k₁ + 1) * (W + 6) + 22 * (W + 6) + 2 * (k₁ + 1) * Q * (W + 6) := by ring
  have labels_fit : k₀ * (W + 1) ≤ ω := le_trans (Nat.mul_le_mul_left _ (by omega)) (show k₀ * (W + 6) ≤ ω by omega)
  have hidden_fit : (k₁ + 1) * (W + 1) ≤ ω :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (show (k₁ + 1) * (W + 6) ≤ ω by omega)
  have gates_fit : 22 * (W + 6) ≤ ω := by omega
  have pair_fits : 2 * ((k₁ + 1) * (W + 1)) * Q ≤ ω := le_trans ((le_of_eq (by ring)).trans
    (Nat.mul_le_mul_left (2 * (k₁ + 1) * Q) (show W + 1 ≤ W + 6 by omega))) (by omega)
  have ratio_fits : (kk + 1) * (30 * Q + 31) ≤ ω := by omega
  have signature_fits : 2 * (k + k') + 2 ≤ ω := by omega
  have depth_fits : Q ≤ ω := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) pair_fits
  clear big e₀
  -- The exponents of the bias and of the saving add up to at most ω² z.
  obtain ⟨P, hP⟩ : ∃ P, P = 30 * (ω * Q) + 30 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (k₁ + 1) * (W + 1) := ⟨_, rfl⟩
  have saving_fits : P + kk * (P + 1) ≤ ω * ω :=
    calc _ ≤ (kk + 1) * (P + 1) := by rw [add_mul, one_mul]; omega
      _ ≤ (kk + 1) * (ω * (30 * Q + 31)) := Nat.mul_le_mul_left _ (by rw [hP, mul_add ω, mul_left_comm ω]; omega)
      _ = ω * ((kk + 1) * (30 * Q + 31)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ratio_fits
  obtain ⟨π, hπ⟩ : ∃ π : Unif.Tree, π = Coded.enc (ω, g, W, G, P) := ⟨_, rfl⟩
  refine ⟨π, P, kk * (P + 1), W + 1, (K + c + 5 * i + 1) * U, 48, t₀ + y₀ + y₁ + Sig.R + 4 * (W + 11) + 16 + π.size,
    by omega, le_rfl, fun z hz J L => ?_⟩
  -- Fix a scale z and a level L.
  have zpos : 0 < z := by omega
  have mul {a b : ℕ} (h : a ≤ b) : a * z ≤ b * z := Nat.mul_le_mul_right z h
  let B : Base Sig.ka (k + k') := ⟨ω, g, z, U * z, gp, zpos, g2, by omega, fit z (by omega) zpos⟩
  have un : ω * z ≤ U * z := B.u_le
  have zu : ω ≤ ω * z := Nat.le_mul_of_pos_right _ zpos
  have zn : z ≤ U * z := Nat.le_mul_of_pos_left _ Upos
  have eL : (K + c + 5 * i + 1) * U * z = K * (U * z) + c * (U * z) + 5 * (U * z) * i + U * z := by ring
  have ey : (W + 1) * z = W * z + z := by ring
  have eg : G * z = k₁ * ((W + 1) * z) + (W + 1) * z := by rw [hG]; ring
  have gu : G * z ≤ ω * z := mul (hG ▸ hidden_fit)
  -- Choose the key lengths and the circuit pair H so that the data are hard at level 6 L if the three objects exist.
  have law {k'' : ℕ} (pos : 0 < k'') (le : k'' ≤ k + k') := imp_ex 0 (p := (K + c + 5 * i + 1) * U * z ≤ L ∧
      HasPads (U * z) g (ω * z) (48 * L) ∧ HasWeakPrf (U * z) (W * z) W (48 * L) ∧
      HintHardAt ((W + 1) * z) (48 * L)) fun h =>
    laws (L := 3 * (2 * L)) (y := (W + 1) * z) B pos le (by omega) (by omega) ((mul_assoc ..).ge.trans (mul labels_fit))
      (le_trans (by rw [mul_assoc, add_mul]; omega) (mul gates_fit)) (show K * (U * z) ≤ _ by have := h.1; omega)
      (hasPads_mono h.2.1 (by omega)) (h.2.2.1.mono (by omega)) (h.2.2.2.mono (by omega))
  obtain ⟨lam, hlam⟩ := law kpos (Nat.le_add_right ..)
  obtain ⟨lam', hlam'⟩ := law (Nat.zero_lt_of_lt hk') (Nat.le_add_left ..)
  obtain ⟨H, hard⟩ := imp_ex (Hidden.zero (Sig.R + 2) (W * z) (G * z)) (p := (K + c + 5 * i + 1) * U * z ≤ L ∧
      HasWeakPrf (U * z) (W * z) W (48 * L) ∧ HintHardAt ((W + 1) * z) (48 * L)) fun h =>
    circ (n := U * z) (D := W) (y := (W + 1) * z) (L := 3 * (2 * L)) (by omega) (by omega) (by omega) (by omega)
      (by have := h.1; omega) (h.2.1.mono (by omega)) (h.2.2.mono (by omega))
  -- These are the parameters.
  let a : ScaleParameters (k + k') c k' :=
    ⟨B, W, G, P, kk * (P + 1), J, L, lam, lam', H,
      show W * z + _ ≤ G * z by omega,
      le_trans (show _ ≤ G * z by omega) Nat.lt_two_pow_self.le,
      show 2 * (G * z) * _ ≤ ω * z by rw [← hQ, hG]; exact (le_of_eq (by ring)).trans (mul pair_fits),
      gu.trans un,
      hQ ▸ depth_fits.trans zu,
      show 30 * (c * (ω * z) * _ + 1) ≤ P * z by
        rw [show c * (ω * z) * (2 * (W + 11) + 1) = ω * Q * z by rw [hQ]; ring, hP, add_mul, mul_assoc 30]; omega,
      show P * z + _ * z ≤ ω * (ω * z) by rw [← add_mul, ← mul_assoc]; exact mul saving_fits,
      show _ ≤ ω * z by omega⟩
  refine ⟨a, hπ.symm, rfl, rfl, rfl, rfl, rfl, rfl, fun hJ hL pads prf hint =>
    ⟨⟨⟨show c * (U * z) ≤ 2 * L by omega, hlam ⟨hL, pads, prf, hint⟩, hard ⟨hL, prf, hint⟩⟩, ?_⟩,
      hlam' ⟨hL, pads, prf, hint⟩⟩⟩
  -- The loss Y of the encoding is 2^O(n), which the step from level 2 L to level L absorbs.
  have size : (e a).size + 1 ≤ 2 ^ (5 * (U * z)) :=
    code_le (π := Coded.enc (ω, g, W, G, P)) (z := z) (J := J) (n := U * z) (by rw [← hπ]; omega) hJ zn (by omega)
  have small : Y a ≤ 2 ^ (5 * (U * z) * i) := (hY a).trans ((Nat.pow_le_pow_left size i).trans_eq (pow_mul ..).symm)
  show (2 ^ L + 1) * Y a ≤ 2 ^ (2 * L)
  have one := Nat.two_pow_pos L
  refine (Nat.mul_le_mul (show _ ≤ 2 ^ (L + 1) by rw [pow_succ]; omega) small).trans ?_
  rw [← pow_add]
  exact pow (by omega)

end Pke.Schemes

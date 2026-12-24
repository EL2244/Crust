import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.Pads.Tree.LookupsGivePads
import ThreeXors.Pads.TwoPartDecomposition.LowDegreeModuloProducts

/-! A sum of products that is hard to predict and a hard hint problem meet the hypotheses of the scheme, at one
length. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Pke.Keys Pke.WeakPrfs.Lin Pke.LookupMatrices Filter

theorem co_g {a : ℕ} (ha : 3 ≤ a) : ∃ g, 2 ≤ g ∧ 2 ^ a ≤ g ^ g ∧ g ^ g ≤ 2 ^ (4 * a) ∧ a ≤ g ^ 2 := by
  have ex : ∃ h, 2 ^ a ≤ (h + 3) ^ (h + 3) := ⟨a, (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  have up := Nat.find_spec ex
  have low : (Nat.find ex + 2) ^ (Nat.find ex + 2) ≤ 2 ^ a := by
    cases e : Nat.find ex with
    | zero => exact pw (i := 2) (by omega)
    | succ h => exact (not_le.1 (Nat.find_min ex (show h < Nat.find ex by omega))).le
  generalize Nat.find ex = h at *
  refine ⟨h + 3, by omega, up, ?_, ?_⟩
  · calc (h + 3) ^ (h + 3) ≤ ((h + 2) ^ 2) ^ (h + 3) := Nat.pow_le_pow_left (by nlinarith) _
      _ ≤ ((h + 2) ^ (h + 2)) ^ 4 := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (2 ^ a) ^ 4 := Nat.pow_le_pow_left low 4
      _ = _ := by rw [← pow_mul, mul_comm]
  · have := up.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := h + 3)).le _)
    rw [← pow_mul, ← sq] at this
    exact (Nat.pow_le_pow_iff_right (by omega)).1 this

theorem co_nums {v s c D κ Ej T τ : ℕ} (c1 : c * D ≤ 2 ^ v) (c2 : 96 * v ≤ 2 ^ v) (c3 : 3 ≤ v) (lo : 2 ^ (45 * v) ≤ s) (hi : s ≤ D * 2 ^ (45 * v))
    (hc : Ej + 2 * κ + 5 ≤ c * s) (hT : T ≤ 2 ^ 2 ^ (6 * (2 * v) + 1)) (hτ : τ ≤ 2 ^ (23 * (2 * v) * 2 ^ (22 * (2 * v)))) :
    κ ≤ 2 ^ (23 * (2 * v)) ∧ (κ + 1 + 1) * T + 1 < 2 ^ 2 ^ (6 * (2 * v) + 2) ∧ 256 * (2 ^ (6 * (2 * v) + 2) + 1) ^ 3 ≤ s ∧
      (κ + 2) * τ + 1 + 1 ≤ 2 ^ s ∧ 4 * 2 ^ Ej * ((κ + 3) * 2 ^ κ) ≤ 2 ^ 2 ^ (23 * (2 * v)) := by
  have two {p a : ℕ} (h : p ≤ 2 ^ a) : p + 1 + 1 ≤ 2 ^ (a + 2) := by
    have := Nat.two_pow_pos a
    rw [pow_add]; omega
  have main : Ej + 2 * κ + 5 ≤ 2 ^ (23 * (2 * v)) :=
    hc.trans ((Nat.mul_le_mul_left c hi).trans ((mul_assoc ..).ge.trans ((Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (pw (by omega))))))
  have k2 : κ + 2 ≤ 2 ^ (23 * (2 * v)) := by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · refine lt_of_lt_of_le (Nat.lt_succ_self _) ((two ((Nat.mul_le_mul k2 hT).trans (pow_add ..).ge)).trans (pw ?_))
    have a := pw (show v ≤ 6 * (2 * v) + 1 by omega)
    rw [pow_succ 2 (6 * (2 * v) + 1)]
    omega
  · have a : 2 ^ (6 * (2 * v) + 2) + 1 ≤ 2 ^ (6 * (2 * v) + 3) := by
      have := Nat.two_pow_pos (6 * (2 * v) + 2)
      rw [pow_succ 2 (6 * (2 * v) + 2)]; omega
    calc _ ≤ 2 ^ 8 * (2 ^ (6 * (2 * v) + 3)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 3)
      _ = 2 ^ (8 + (6 * (2 * v) + 3) * 3) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := (pw (by omega)).trans lo
  · refine (two ((Nat.mul_le_mul k2 hτ).trans (pow_add ..).ge)).trans (pw (le_trans ?_ lo))
    have y0 := Nat.two_pow_pos (22 * (2 * v))
    rw [show 45 * v = v + 22 * (2 * v) by omega, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ c2)
    generalize 2 ^ (22 * (2 * v)) = y at *
    have a : v ≤ v * y := Nat.le_mul_of_pos_right _ y0
    rw [mul_assoc 23, mul_assoc 2, mul_assoc 96]
    omega
  · calc _ ≤ 2 ^ 2 * 2 ^ Ej * (2 ^ (κ + 3) * 2 ^ κ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 + Ej + (κ + 3 + κ)) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ _ := pw (by omega)

/-- Lookup tables give pads at every large s. -/
theorem co_loop (Me : Halving.OneLookup) (Ga : Halving.ManyLookups) (Py : Halving.FewerFactors) (Pa : Halving.DecompositionGivesPads) (E i : ℕ) : ∃ s₀, ∀ s ≥ s₀, ∀ j X, j = 16384 * s → X = 2 ^ (E * j) →
    ∃ g z₀, 2 ≤ g ∧ g ^ g ≤ 2 ^ j ∧ ∀ z ≥ z₀, ∀ K ≤ 2 ^ (s * i), ∀ L, HasLookupMatrix (X * z) K z z z (X * z + L) → HasPads (X * z) g (2 ^ j * z) L := by
  obtain ⟨c, hc⟩ : ∃ c, c = 16384 * E + 2 * i + 5 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ v, 2 ^ (45 + 45 * v) = D * 2 ^ (45 * v) := ⟨_, fun v => pow_add 2 45 _⟩
  obtain ⟨w₀, Me⟩ := eventually_atTop.1 Me
  have e2 : ∀ᶠ v : ℕ in atTop, 96 * v ≤ 2 ^ v := by growth
  obtain ⟨v₀, e2⟩ := eventually_atTop.1 e2
  obtain ⟨N, hN⟩ : ∃ N, N = w₀ + v₀ + c * D + 3 := ⟨_, rfl⟩
  refine ⟨2 ^ (45 * N), fun s hs j X hj hX => ?_⟩
  have s0 : s ≠ 0 := ((Nat.two_pow_pos _).trans_le hs).ne'
  have lN : 45 * N ≤ s.log2 := (Nat.le_log2 s0).2 hs
  obtain ⟨v, hv⟩ : ∃ v, v = s.log2 / 45 := ⟨_, rfl⟩
  have lo : 2 ^ (45 * v) ≤ s := (pw (by omega)).trans (Nat.log2_self_le s0)
  have hi : s ≤ D * 2 ^ (45 * v) := Nat.lt_log2_self.le.trans ((pw (by omega)).trans (hD v).le)
  have vN : w₀ + v₀ + c * D + 3 ≤ v := by omega
  clear hs lN hv hD hN
  obtain ⟨T, τ, f₀, T0, hT, hτ, Me⟩ := Me (2 * v) (by omega)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = s * i := ⟨_, rfl⟩
  have cs : E * j + 2 * κ + 5 ≤ c * s := by
    have : c * s = E * j + 2 * κ + 5 * s := by rw [hc, hj, hκ]; ring
    omega
  obtain ⟨n1, n2, n3, n5, n6⟩ := co_nums (le_trans (by omega) (Nat.lt_two_pow_self (n := v)).le) (e2 v (by omega)) (by omega) lo hi cs hT hτ
  clear lo hi hT hτ cs hc
  obtain ⟨g, g0, gg, gu, g2⟩ := co_g (a := 4096 * s) (by omega)
  replace gg := (pw (show s ≤ 4096 * s by omega)).trans gg
  replace gu := gu.trans (pw (show 4 * (4096 * s) ≤ j by omega))
  have cL : Fintype.card (Option (Fin (κ + 1 + 1) × Fin T)) = (κ + 1 + 1) * T + 1 := by simp
  obtain ⟨Pl, _, _, terms, cP, pl⟩ := Py (Option (Fin (κ + 1 + 1) × Fin T)) _ (cL ▸ n2)
  have j4 : 4 ≤ 2 ^ j := pw (i := 2) (by omega)
  have X0 : 0 < X := hX ▸ Nat.two_pow_pos _
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = 2 ^ κ := ⟨_, rfl⟩
  rw [← hKm, ← hX] at n6
  refine ⟨g, f₀ + (κ + 1 + 2 * ((κ + 2) * Km * (κ + 2)) + Km * (T + 3)) + terms + ((κ + 1 + 1) * T + 1), g0, gu, fun z hz K hK L look => ?_⟩
  rw [← hκ, ← hKm] at hK
  have zu : 4 * z ≤ 2 ^ j * z := Nat.mul_le_mul_right _ j4
  exact Pa _ Pl _ g _ _ terms ((κ + 2) * τ + 1) K z z z (κ + 1 + (κ + 2) * Km * (κ + 2) + Km * (T + 3) + z) L _ pl g0 (by omega)
    ((pw n3).trans gg) (n5.trans gg) (by omega) (by omega) (by omega) (by omega)
    (fun f a b => Halving.loop_scales Ga T0 hK hKm X0 n6 a b (by omega) (Me K (hK.trans (hKm ▸ pw n1)) f (by omega))) look le_rfl

theorem co_src (Ta : PseudorandomSumStep) (Ce : ExactCellsStep) (Lo : LookupFormStep) (De : NoisyParity.DecSt) : ∃ x, ∀ κ X c, 0 < X → ∃ F, ∀ K z L L' M, 0 < K → K ≤ 2 ^ κ → 4 * κ + 4 ≤ z →
    F * (L + z) ≤ L' → L' ≤ 2 ^ (z / 4) → 2 ^ (4 * (X * z) + 3) ≤ M → UnpredictableSumAt K (z / 4) M (2 ^ L') (2 ^ (c * (z / 4))) →
    HasLookupMatrix (X * z) K z z z (X * z + L) ∧ HasWeakPrf (X * z) (x * (κ + 1) * z) (x * (κ + 1)) L := by
  obtain ⟨cT, Ta⟩ := Ta
  obtain ⟨cD, De⟩ := De
  refine ⟨cD, fun κ X c X0 => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H, H = c + 8 * cT + 2 * cD + 7 := ⟨_, rfl⟩
  refine ⟨(cT + 1) * ((H + 17) * X), fun K z L L' M K0 hK hz lv room hM wk => ?_⟩
  have zn : z ≤ X * z := Nat.le_mul_of_pos_left _ X0
  have r1 : L + H * (X * z) + 17 * (X * z) ≤ (H + 17) * X * (L + z) := by
    have a : L ≤ (H + 17) * X * L := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) X0)
    have e : (H + 17) * X * (L + z) = (H + 17) * X * L + 17 * (X * z) + H * (X * z) := by ring
    omega
  rw [mul_assoc] at lv
  have r2 := (Nat.mul_le_mul_left (cT + 1) r1).trans lv
  rw [Nat.add_mul cT, one_mul] at r2
  clear r1 lv
  have v1 : 4 * (z / 4) ≤ z := Nat.mul_div_le _ _
  have v2 : κ ≤ z / 4 := by omega
  generalize z / 4 = v at *
  generalize X * z = n at *
  have j1 : cT * (L + H * n + (4 * n + 3) + 1) ≤ cT * (L + H * n + 17 * n) := Nat.mul_le_mul_left _ (by omega)
  have j2 : cT * (4 * n + 3 + 1) ≤ cT * (8 * n) := Nat.mul_le_mul_left _ (by omega)
  have j3 : cD * (n + z) ≤ cD * (2 * n) := Nat.mul_le_mul_left _ (by omega)
  have j4 : c * v ≤ c * n := Nat.mul_le_mul_left _ (by omega)
  have eH : H * n = c * n + cT * (8 * n) + cD * (2 * n) + 7 * n := by rw [hH]; ring
  have vz := pw (show v ≤ z by omega)
  have tab := Ta K v (4 * n + 3) M _ (L + H * n) (L + H * n) L' K0 (hK.trans (pw v2)) (by omega) hM (by omega) (by omega) wk
  exact ⟨Lo n _ v K κ _ _ z _ _ (by omega) hK (by omega) (by omega) (by omega) tab,
    De n v K κ 0 (3 * v) (4 * n + 5) 0 z _ L _ hK (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Ce _ _ _ _ _ _ _ _ tab)⟩

def SchemeAtOneLength {κ : Type} (Concl : κ → ℕ → ℕ → Prop) : Prop := ∀ d, 0 < d → ∃ C, ∀ K ρ c, 0 < K → C * K ≤ ρ ^ d → ∃ (Y : ℕ) (c' : κ) (f m₀ : ℕ), 0 < Y ∧
  ∀ m ≥ m₀, ∀ β, f * (β + m) ≤ 2 ^ (m / 4) → (∀ v, m / 4 ≤ v → UnpredictableSumAt K v (2 ^ (ρ * v)) (2 ^ (f * (β + m))) (2 ^ (c * v))) →
  (∀ u, m ≤ u → HintHardAt (Y * u) (f * (β + m))) → Concl c' m β

theorem schemeAtOneLength {κ : Type} {Concl : κ → ℕ → ℕ → Prop} (Me : Halving.OneLookup) (Ga : Halving.ManyLookups) (Py : Halving.FewerFactors) (Pa : Halving.DecompositionGivesPads) (Ta : PseudorandomSumStep) (Ce : ExactCellsStep) (Lo : LookupFormStep) (De : NoisyParity.DecSt)
    (En : Pke.Schemes.ThreeObjectsGive Concl) : SchemeAtOneLength Concl := by
  intro d hd
  obtain ⟨x, src⟩ := co_src Ta Ce Lo De
  obtain ⟨E, hE, En⟩ := En
  obtain ⟨j₀, En⟩ := En (x * (d * E + 1))
  obtain ⟨i, hi⟩ : ∃ i, i = 16384 * (d * E) := ⟨_, rfl⟩
  have i0 : 0 < i := by rw [hi]; positivity
  obtain ⟨s₀, loop⟩ := co_loop Me Ga Py Pa E i
  refine ⟨32 ^ d * 2 ^ ((s₀ + j₀ + 1) * i), fun K ρ c K0 hρ => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ + j₀ + 1 + K.log2 / i := ⟨_, rfl⟩
  have es : s * i = (s₀ + j₀ + 1) * i + K.log2 / i * i := by rw [hs, Nat.add_mul]
  have hK : K ≤ 2 ^ (s * i) := by
    have a : K.log2 < i * (K.log2 / i + 1) := Nat.lt_mul_div_succ _ i0
    have b : i * (K.log2 / i + 1) ≤ i * s := Nat.mul_le_mul_left _ (by rw [hs, add_comm]; exact Nat.add_le_add_right (Nat.le_add_left _ _) _)
    exact Nat.lt_log2_self.le.trans (pw (by rw [mul_comm s]; omega))
  have s0 : s₀ + j₀ ≤ s := hs ▸ (Nat.le_succ _).trans (Nat.le_add_right _ _)
  obtain ⟨j, hj⟩ : ∃ j, j = 16384 * s := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (E * j) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Nat.two_pow_pos _
  have si : s * i = E * j * d := by rw [hi, hj]; ring
  have Xρ : 32 * X ≤ ρ := by
    refine (Nat.pow_le_pow_iff_left (n := d) (by omega)).1 (le_trans ?_ hρ)
    rw [mul_pow, hX, ← pow_mul, ← si, es, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((pw (Nat.div_mul_le_self _ _)).trans (Nat.log2_self_le (by omega))))
  have deep : x * (s * i + 1) ≤ x * (d * E + 1) * (j + 1) := by
    rw [mul_assoc x]
    refine Nat.mul_le_mul_left _ ?_
    have e : (d * E + 1) * (j + 1) = E * j * d + 1 + (d * E + j) := by ring
    omega
  obtain ⟨g, z₀, g2, gg, pads⟩ := loop s (by omega) j X hj hX
  obtain ⟨C, Y, c', f, m₀, C0, Y0, En⟩ := En j (by omega) g g2 gg
  unfold Pke.Schemes.ThreeObjectsAt at En
  rw [← hX] at En
  obtain ⟨F, src⟩ := src (s * i) X c X0
  clear hX hs es hρ si
  refine ⟨Y, c', (F + 1) * (f + C), m₀ + z₀ + 4 * (s * i) + 12, Y0, fun m hm β room wk H => ?_⟩
  have me : 2 ^ (m / 4) ≤ 2 ^ m := pw (Nat.div_le_self _ _)
  refine En m (by omega) β (((Nat.le_add_right β m).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))).trans (room.trans me)) fun z lo hi => ?_
  have nb : z ≤ C * (β + m) := hi.trans (Nat.mul_le_mul_left _ (by omega))
  rw [mul_assoc (F + 1), Nat.add_mul f] at room wk H
  generalize f * (β + m) = L at *
  generalize C * (β + m) = w at *
  have r0 : L + w ≤ (F + 1) * (L + w) := Nat.le_mul_of_pos_left _ (by omega)
  have r1 : F * (L + z) ≤ (F + 1) * (L + w) := Nat.mul_le_mul (by omega) (by omega)
  have dv : m / 4 ≤ z / 4 := Nat.div_le_div_right lo
  have many : 4 * (X * z) + 3 ≤ ρ * (z / 4) := by
    have a : X * z ≤ X * (5 * (z / 4)) := Nat.mul_le_mul_left _ (by omega)
    have b := Nat.mul_le_mul_right (z / 4) Xρ
    have p : 0 < X * (z / 4) := Nat.mul_pos X0 (by omega)
    rw [mul_left_comm] at a
    rw [mul_assoc] at b
    omega
  obtain ⟨look, dec⟩ := src K z L _ _ K0 hK (by omega) r1 (room.trans (pw dv)) (pw many) (wk _ dv)
  exact ⟨pads z (by omega) K hK L look, ⟨_, deep, dec.wide (Nat.mul_le_mul_right _ deep)⟩, (H z lo).mono (by omega)⟩

end BlockCiphers.LargeSBoxes

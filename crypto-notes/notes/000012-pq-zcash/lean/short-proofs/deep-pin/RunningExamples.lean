import RowStateRestoration
import DeepPinRows
import CertifiedRow
import WholeIop
import Mathlib.FieldTheory.Finite.Extension

/-! The running examples of the deep pin and of the polynomial test, with concrete fields, for any descent:
sound and complete for the same public data. -/
open Polynomial Finset Module
namespace RunningExamples
open StateRestoration Fold DeepPin DeepPinKnowledge

/-- J pairwise non-conjugate elements of full degree exist as soon as J·D ≤ xiB -/
theorem zetas {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {D J : ℕ}
    (hK : finrank F K = D) (hD : 0 < D) (hJ : D * J ≤ xiB (Fintype.card F) D) :
    ∃ ζ : Fin J → K, (∀ j, (minpoly F (ζ j)).natDegree = D) ∧
      Function.Injective fun j => minpoly F (ζ j) := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  have deg : ∀ ξ : K, (minpoly F ξ).natDegree ≤ D := fun ξ => hK ▸ minpoly.natDegree_le ξ
  have k := card_le_mul_card_image (f := minpoly F) (Xi F K D) D fun p hp => by
    obtain ⟨ξ0, h0, rfl⟩ := mem_image.1 hp
    refine (card_le_card (t := ((minpoly F ξ0).aroots K).toFinset) fun ξ h => ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (deg ξ0))))
    have e := (mem_filter.1 h).2
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by rw [← e]; exact minpoly.aeval _ _⟩
  have h1 : J ≤ ((Xi F K D).image (minpoly F)).card :=
    Nat.le_of_mul_le_mul_left (hJ.trans ((xi_card hK).trans k)) hD
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq h1
  have e := (A.equivFinOfCardEq hc).symm
  have : ∀ j : Fin J, ∃ ξ ∈ Xi F K D, minpoly F ξ = (e j).1 := fun j => mem_image.1 (hA (e j).2)
  choose ζ h2 h3 using this
  refine ⟨ζ, fun j => le_antisymm (deg _) (mem_filter.1 (h2 j)).2, fun a b h => ?_⟩
  simp only [h3] at h
  exact e.injective (Subtype.ext h)

abbrev GF (L : ℕ) := GaloisField 2 L
abbrev Ex (L D : ℕ) := FiniteField.Extension (GF L) 2 D
noncomputable instance (L : ℕ) : Fintype (GF L) := Fintype.ofFinite _
noncomputable instance (L D : ℕ) [NeZero D] : Fintype (Ex L D) := Fintype.ofFinite _
lemma cardF (L : ℕ) (h : L ≠ 0) : Fintype.card (GF L) = 2 ^ L := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 L h]
lemma rk (L D : ℕ) [NeZero D] : finrank (GF L) (Ex L D) = D := FiniteField.finrank_extension _ _ _

open Classical in
/-- The deep pin's running example (r_128_32_20: n = 2^25, k = 30·7, a = 336, t = 302, q = 6, r = 200), no grinding on
the pin and the projection, 8/5/4 bits in the middle, 10 in the fold and 29 in the last round: knowledge error
t·2^-128.5, and completeness of the same tree. -/
theorem dp_running : ∃ pp : FPar (GF 25) (Ex 25 5) (Ex 25 5) (Fin 6 → Ex 25 5) (Fin 200)
      (powersetCard 6 (univ : Finset (GF 25))) 7 29,
    pp.T = X ^ 7 ∧ (∀ s, pp.tr s = ∑ j, s j) ∧ pp.Zs = Xi (GF 25) (Ex 25 5) 5 ∧ (∀ Q, pp.pos Q = Q.1) ∧
    ((∀ j, (minpoly (GF 25) (pp.t0 j)).natDegree = 5) ∧ Function.Injective fun j => minpoly (GF 25) (pp.t0 j)) ∧
    ∀ (St : Type) (De : Desc (Ex 25 5) (Fin 200 → Fin 7 → Fin 6 → Ex 25 5) (ZMod 2))
      (A B C : (Fin 200 → Fin 7 → Fin 6 → Ex 25 5) →ₗ[ZMod 2] ((Fin 20 → Bool) → Ex 25 5))
      (a0 b0 c0 : St → (Fin 20 → Bool) → Ex 25 5),
      (∀ tt (Ad : Adv [dp (GF 25 × GF 25) (GF 25) pp
          (fun ω : Xi (GF 25) (Ex 25 302) 302 × (Fin 200 → Ex 25 302) => ω.1.1) (fun ω => ω.2)
          209 336 (zero A B C a0 b0 c0 8 5 4) De 0 4 10 0 29
          fun st good => ¬ good fun π => R1CS A B C a0 b0 c0 st (sstar pp.hT pp.t0 π)] tt),
        win Ad ≤ tt * (7071 / 10000 / 2 ^ 128)) ∧
      ∀ st0 w, R1CS A B C a0 b0 c0 st0 w → Wins (dp (GF 25 × GF 25) (GF 25) pp
          (fun ω : Xi (GF 25) (Ex 25 302) 302 × (Fin 200 → Ex 25 302) => ω.1.1) (fun ω => ω.2)
          209 336 (zero A B C a0 b0 c0 8 5 4) De 0 4 10 0 29 fun st _ => st = st0) := by
  have hF := cardF 25 (by norm_num)
  have hK := rk 25 5
  have : Module.Finite (GF 25) (Ex 25 5) := Module.Finite.of_finite
  obtain ⟨ζ, hD, hi⟩ := zetas (J := 6) hK (by norm_num) (by rw [hF]; decide +kernel)
  obtain ⟨i1, i2, i3⟩ := inst_dp (m := 29) ζ (by simpa [hK] using hD) hi (by simp [hK])
  obtain ⟨pp, e1, e2, e3, e4, e5⟩ := fpar_exists (K' := Ex 25 5) (R := Fin 200)
    (blk_pow (F := GF 25) (b := 7) (by norm_num)) ζ _ i2 i3 (Xi (GF 25) (Ex 25 5) 5)
    fun Q : powersetCard 6 (univ : Finset (GF 25)) => Q.1
  have cK : (Fintype.card (Ex 25 5) : ℚ) = 2 ^ 125 := by
    rw [Module.card_eq_pow_finrank (K := GF 25), hK, hF]; norm_num
  refine ⟨pp, e1, fun s => by rw [e3]; simp, e4, fun Q => by rw [e5], by rw [e2]; exact ⟨hD, hi⟩, fun St De A B C a0 b0 c0 =>
    ⟨fun tt Ad => ?_, fun st0 w hw => ?_⟩⟩
  · refine DeepPinKnowledge.row_sr (κ := 209) r_128_32_20 univ pp (fun Q => by rw [e5]) e4 hF (by simp [hF]) (by simp [hF])
      (rk 25 302) hK le_rfl (by norm_num) (e2 ▸ i1) (by rw [hK]; norm_num) _ De _
      (zero_sound A B C a0 b0 c0 (by rw [cK]; norm_num) (by rw [cK]; norm_num) (by rw [cK]; norm_num))
      0 4 10 0 29 (by decide +kernel) (by norm_num) (by rw [cK]; norm_num) (by decide +kernel) (by norm_num) ?_ tt Ad
    rw [card_univ, hF, Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine dp_wins pp _ _ 209 336 _ De _ (zero_complete A B C a0 b0 c0 8 5 4) 0 4 10 0 29 (by norm_num) (by norm_num)
      (fun ω : Xi (GF 25) (Ex 25 302) 302 × (Fin 200 → Ex 25 302) =>
        DeepPin.gen_of_minpoly (le_trans (by norm_num) (mem_filter.1 ω.1.2).2))
      (fun z h => DeepPin.gen_of_minpoly (by rw [e4] at h; exact le_trans (by norm_num) (mem_filter.1 h).2))
      (e2 ▸ i2) id (fun _ u _ => ⟨u, rfl⟩) st0 w hw

/-- The challenge sets of dp_running are not empty. -/
theorem challenges_exist : (Xi (GF 25) (Ex 25 302) 302).Nonempty ∧ (Xi (GF 25) (Ex 25 5) 5).Nonempty :=
  ⟨card_pos.1 (lt_of_lt_of_le (by rw [cardF 25 (by norm_num)]; decide +kernel) (xi_card (rk 25 302))),
   card_pos.1 (lt_of_lt_of_le (by rw [cardF 25 (by norm_num)]; decide +kernel) (xi_card (rk 25 5)))⟩

open Classical in
/-- All hypotheses of deep_pin_sound at the running example: the uniform pin is a pin generator on a nonempty set of
challenges, its two bounds meet the numeric hypotheses, and the conclusion holds at 2^-129 for every word. -/
theorem pin_running :
    let ξ := fun ω : Xi (GF 25) (Ex 25 302) 302 × (Fin 200 → Ex 25 302) => ω.1.1
    let pc : ℚ := (451 : ℕ) / xiB (2 ^ 25) 302 + 1 / 2 ^ (25 * 302)
    PinGen (GF 25) ξ Prod.snd 302 (209 + 2 * (122 - 1)) pc (1 / 2 ^ (25 * 302)) ∧
    Nonempty (Xi (GF 25) (Ex 25 302) 302 × (Fin 200 → Ex 25 302)) ∧
    DPRow 129 129 (2 ^ 25) 25 2 209 336 122 302 5 2 pc (1 / 2 ^ (25 * 302)) ∧
    ∀ v : GF 25 → Fin 200 → GF 25, PinOK (GF 25 × GF 25) ξ Prod.snd id v 209 336 5 2 (1 / 2 ^ 129) (1 / 2 ^ 129) := by
  have hF := cardF 25 (by norm_num)
  have c : (Fintype.card (Ex 25 302) : ℚ) = 2 ^ (25 * 302) := by
    rw [Module.card_eq_pow_finrank (K := GF 25), rk, hF, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have p : (0 : ℚ) < xiB (2 ^ 25) 302 := Nat.cast_pos.2 r_128_32_20.2.2.2.2.1
  have e := xi_card (rk 25 302)
  have H := pin_uniform (R := Fin 200) (Xi (GF 25) (Ex 25 302) 302) (fun ξ h => (mem_filter.1 h).2) 451
  rw [hF] at e
  rw [c] at H
  have le : ((451 : ℕ) : ℚ) / (Xi (GF 25) (Ex 25 302) 302).card ≤ (451 : ℕ) / xiB (2 ^ 25) 302 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) p (Nat.cast_le.2 e)
  obtain ⟨ξ, hξ⟩ := challenges_exist.1
  exact ⟨⟨H.gen, H.pc0.trans (add_le_add le le_rfl), fun b h d => (H.hpc b h d).trans (add_le_add le le_rfl), H.hps⟩,
    ⟨⟨ξ, hξ⟩, 0⟩, r_128_32_20, fun v => RowU.pinOK (κ := 209) r_128_32_20 le_rfl hF (by simp [hF]) (by simp [hF])
      (rk 25 302) id v⟩

/-- A descent along the tower F_2 ≤ F ≤ K. -/
noncomputable def towerDescent : Desc (Ex 25 5) (Fin 200 → Fin 7 → Fin 6 → Ex 25 5) (ZMod 2) :=
  have : Module.Finite (ZMod 2) (Ex 25 5) := Module.Finite.of_finite
  have : Module.Finite (GF 25) (Ex 25 5) := Module.Finite.of_finite
  have : IsScalarTower (ZMod 2) (GF 25) (Fin 200 → Fin 7 → Fin 6 → Ex 25 5) := ⟨fun a b c => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_assoc]⟩
  Desc.step (F' := GF 25) (Module.finBasis (ZMod 2) (Ex 25 5))
    (Desc.step (F' := Ex 25 5) (Module.finBasis (GF 25) (Ex 25 5)) (Desc.top _ _))

set_option maxRecDepth 100000 in
open Classical in
/-- The polynomial test's running example (r_128_32_20: n = 2^24, k = 245, e = 93, s = 179, q = 7, r = 179), with
13/10/9 bits of grinding in the algebraic rounds and 27 in the last: knowledge error t·0.7072·2^-128, and completeness. -/
theorem rot_running : ∃ pp : Par (GF 24) (Ex 24 5) (Fin 179) (Fin 49) (Fin 179 → Ex 24 5)
      (powersetCard 7 (univ : Finset (GF 24))) 244,
    (∀ u i j, pp.ψ0 u i j = u i) ∧ (∀ Q, pp.pos Q = Q.1) ∧
    ((∀ j, (minpoly (GF 24) (pp.ζ j)).natDegree = 5) ∧ Function.Injective fun j => minpoly (GF 24) (pp.ζ j)) ∧
    ∀ (St : Type) (De : Desc (Ex 24 5) (Fin 179 → Fin 49 → Ex 24 5) (ZMod 2))
      (A B C : (Fin 179 → Fin 49 → Ex 24 5) →ₗ[ZMod 2] ((Fin 20 → Bool) → Ex 24 5))
      (a0 b0 c0 : St → (Fin 20 → Bool) → Ex 24 5),
      (∀ Ext : (GF 24 → GF 24) → (GF 24 → Fin 179 → GF 24) → (Fin 179 → Fin 93 → GF 24 × GF 24) →
          (Fin (244 + 93) → GF 24 × GF 24) → Fin 179 → Fin 49 → Ex 24 5, (∀ x v c z, ComposedSoundness.IsExt 244 179 x v pp.ζ (LigeroProximity.agree x v c z) (Ext x v c z)) →
        ∀ t (Ad : Adv [rot (G := GF 24 × GF 24) (ι := GF 24) pp 93 (zero A B C a0 b0 c0 13 10 9) De 0 9 27
          fun st x v c z => ¬ R1CS A B C a0 b0 c0 st (Ext x v c z)] t), win Ad ≤ t * (7072 / 10000 / 2 ^ 128)) ∧
      ∀ st0 w, R1CS A B C a0 b0 c0 st0 w → Wins (rot (G := GF 24 × GF 24) (ι := GF 24) pp 93
        (zero A B C a0 b0 c0 13 10 9) De 0 9 27 fun st _ _ _ _ => st = st0) := by
  have hF := cardF 24 (by norm_num)
  have hK := rk 24 5
  have : Module.Finite (GF 24) (Ex 24 5) := Module.Finite.of_finite
  obtain ⟨ζ, hD, hi⟩ := zetas (J := 49) hK (by norm_num) (by rw [hF]; decide +kernel)
  obtain ⟨hat, h1, h2⟩ := RationalOpening.hat_exists (R := Fin 179) (κ := 244) ζ (by simpa [hK] using hD) hi (by simp [hK])
  have cK : Fintype.card (Ex 24 5) = 2 ^ (5 * 24) := by
    rw [Module.card_eq_pow_finrank (K := GF 24), hK, hF]; norm_num
  refine ⟨⟨ζ, hat, h1, h2, fun u i _ => u i, fun Q => Q.1⟩, fun _ _ _ => rfl, fun _ => rfl, ⟨hD, hi⟩,
    fun St De A B C a0 b0 c0 => ⟨fun Ext hE t Ad => ?_, fun st0 w hw => ?_⟩⟩
  · exact StateRestoration.row_sr (κ := 244) LigeroProximity.r_128_32_20 (by norm_num) univ (by simp [hF]) hF (by simp)
      (by simp [hF]) cK _ (fun _ => rfl) (by convert RationalOpening.killer_row (R := Fin 179) (J := Fin 49) (K := Ex 24 5))
      De (7072 / 10000 / 2 ^ 128) (by positivity) (by decide +kernel) Ext hE A B C a0 b0 c0 t Ad
  · exact rot_wins _ 93 _ De _ (zero_complete A B C a0 b0 c0 13 10 9) 0 9 27 id (fun _ u _ => ⟨u, rfl⟩) st0 w hw

open Classical in
/-- The public data of the interactive form exist at the same example, for any constraint system: the pole check
kills, every position is a committed point, and the descent has one step. -/
theorem iop_running (A B C : (Fin 179 → Fin 49 → Ex 24 5) →ₗ[ZMod 2] ((Fin 20 → Bool) → Ex 24 5))
    (a0 b0 c0 : (Fin 20 → Bool) → Ex 24 5) :
    ∃ pp : AffineOracleProof.Params (ZMod 2) (GF 24) (Ex 24 5) (Fin 179) (Fin 49) (Fin 179 → Ex 24 5)
      (powersetCard 7 (univ : Finset (GF 24))) 244 20 1,
      (∀ w, pp.Wit w ↔ (A w + a0) * (B w + b0) = C w + c0) ∧ RationalOpening.Killer pp.ψ0 ∧ (∀ Q, pp.pos Q = Q.1) ∧
      ∀ w, pp.Wit w → ∃ P : AffineOracleProof.Prover pp (GF 24 × GF 24) 93,
        ∀ t, pp.Accept id (fun s i => (pp.hat w i).eval s) P t := by
  have hF := cardF 24 (by norm_num)
  have hK := rk 24 5
  have : Module.Finite (GF 24) (Ex 24 5) := Module.Finite.of_finite
  have : Module.Finite (ZMod 2) (Ex 24 5) := Module.Finite.of_finite
  obtain ⟨ζ, hD, hi⟩ := zetas (J := 49) hK (by norm_num) (by rw [hF]; decide +kernel)
  obtain ⟨hat, h1, h2⟩ := RationalOpening.hat_exists (R := Fin 179) (κ := 244) ζ (by simpa [hK] using hD) hi (by simp [hK])
  exact ⟨⟨A, B, C, a0, b0, c0, ZerocheckDescent.Proto.step (F' := Ex 24 5) (Module.finBasis (ZMod 2) (Ex 24 5))
    (ZerocheckDescent.Proto.top _ _), ζ, hat, h1, h2, fun u i _ => u i, fun Q => Q.1⟩, fun _ => .rfl,
    by convert RationalOpening.killer_row (R := Fin 179) (J := Fin 49) (K := Ex 24 5), fun _ => rfl,
    fun w hw => AffineOracleProof.complete _ id (fun _ u _ => ⟨u, rfl⟩) 93 w hw⟩
end RunningExamples
#print axioms RunningExamples.dp_running
#print axioms RunningExamples.pin_running
#print axioms RunningExamples.rot_running
#print axioms RunningExamples.iop_running

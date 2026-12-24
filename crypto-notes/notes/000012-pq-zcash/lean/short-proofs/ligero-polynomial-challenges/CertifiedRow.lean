import StateRestoration
import GrindingRows

/-! A parameter set that meets `RowGround` has state-restoration knowledge error t * ε for every ε ≥ 2^-(lam+1/2);
t counts all moves, including those of the final transcript. -/
open Polynomial Finset
namespace StateRestoration

/-- A bound on the tenth power, with g10 tenths of a bit of grinding, carries over to g whole bits. -/
lemma tenths {y ε : ℚ} {g10 g lam : ℕ} (hy : 0 ≤ y) (hg : g10 ≤ 10 * g) (hε0 : 0 ≤ ε)
    (hε : 1 / 2 ^ (2 * lam + 1) ≤ ε ^ 2) (r2 : y ^ 10 / 2 ^ g10 ≤ 1 / 2 ^ (10 * lam + 5)) : y / 2 ^ g ≤ ε := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hε0 ?_
  calc (y / 2 ^ g) ^ 10 = y ^ 10 / 2 ^ (10 * g) := by rw [div_pow, ← pow_mul, mul_comm g]
    _ ≤ y ^ 10 / 2 ^ g10 := by gcongr; norm_num
    _ ≤ 1 / 2 ^ (10 * lam + 5) := r2
    _ = (1 / 2 ^ (2 * lam + 1)) ^ 5 := by rw [div_pow, one_pow, ← pow_mul]; congr 2; ring
    _ ≤ (ε ^ 2) ^ 5 := by gcongr
    _ = ε ^ 10 := by ring

/-- q distinct queries in Dom, no grinding on the word round, g2, g3, g4 bits on the algebraic rounds as certified,
and the last round's grinding rounded up to g whole bits. -/
theorem row_sr {F0 F K G R J X ι Ω : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F0 K] [Algebra F K] [AddCommGroup G] [Module F G] [Fintype G]
    [Fintype R] [DecidableEq R] [Fintype J] [Fintype ι] [Fintype Ω] [Nonempty Ω]
    {lam g10 g2 g3 g4 w h L eta D κ e s r q g : ℕ}
    (row : LigeroProximity.RowGround lam g10 g2 g3 g4 w h L eta D (κ + 1) e s r q) (hg : g10 ≤ 10 * g)
    (Dom : Finset F) (hDom : Dom.card = 2 ^ h) (hι : Fintype.card ι = 2 ^ h) (hR : Fintype.card R = r)
    (hG : Fintype.card G = 2 ^ (eta * L)) (hKc : Fintype.card K = 2 ^ (D * L))
    (pp : Par F K R J Ω (powersetCard q Dom) κ) (hpos : ∀ Q, pp.pos Q = Q.1)
    (hK : RationalOpening.Killer pp.ψ0) (De : Desc K (R → J → K) F0) (ε : ℚ) (hε0 : 0 ≤ ε)
    (hε : 1 / 2 ^ (2 * lam + 1) ≤ ε ^ 2)
    (Ext : (ι → F) → (ι → R → F) → (R → Fin e → G) → (Fin (κ + e) → G) → (R → J → K))
    (hExt : ∀ x v c z, ComposedSoundness.IsExt κ s x v pp.ζ (LigeroProximity.agree x v c z) (Ext x v c z))
    (A B C : (R → J → K) →ₗ[F0] ((Fin w → Bool) → K)) (a0 b0 c0 : X → (Fin w → Bool) → K) (t : ℕ)
    (Ad : Adv [rot pp e (zero A B C a0 b0 c0 g2 g3 g4) De 0 g4 g
      fun st x v c z => ¬ R1CS A B C a0 b0 c0 st (Ext x v c z)] t) : win Ad ≤ t * ε := by
  obtain ⟨⟨-, -, -, hek, -, -⟩, ⟨b2, b3, b4⟩, he, r1, r2⟩ := row
  have sq : ∀ a gg : ℕ, a ^ 2 * 2 ^ (2 * lam + 1) ≤ 2 ^ (2 * (D * L + gg)) →
      (a : ℚ) / (Fintype.card K : ℚ) / 2 ^ gg ≤ ε := fun a gg H => by
    refine le_of_pow_le_pow_left₀ two_ne_zero hε0 (le_trans ?_ hε)
    rw [hKc, div_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    push_cast
    rw [← pow_add, ← pow_mul, mul_comm (D * L + gg)]
    exact_mod_cast H
  refine rot_r1cs_sr pp e De s 0 g2 g3 g4 g Ext A B C a0 b0 c0 he (by omega) hK
    (εQ := ((2 * κ + s).choose q : ℚ) / (2 ^ h).choose q) (fun S hS => ?_) hExt ?_
    (sq _ _ b2) (by exact_mod_cast sq 2 _ (by simpa using b3)) (by exact_mod_cast sq 1 _ (by simpa using b4)) ?_ t Ad
  · simp only [hpos, ← hDom]
    exact ComposedSoundness.hQ_distinct Dom q _ S hS
  · rw [hι, hR, hG, pow_zero, div_one]
    push_cast
    refine r1.trans (le_of_pow_le_pow_left₀ two_ne_zero hε0 (le_trans ?_ hε))
    rw [div_pow, ← pow_mul, mul_comm lam, pow_succ (2 : ℚ) (2 * lam), div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℚ) < 2 ^ (2 * lam) := by positivity
    nlinarith
  · rw [show 2 * (κ + 1) - 2 + s = 2 * κ + s by omega] at r2
    exact tenths (by positivity) hg hε0 hε r2

/-- Binary R1CS is a case of the relation: arrays are bit strings through any F_2-linear unpacking. -/
theorem r1cs_bits {K M W St : Type} [Field K] [Algebra (ZMod 2) K] [AddCommGroup M] [Module (ZMod 2) M] {ν : ℕ}
    (unpack : M →ₗ[ZMod 2] (W → ZMod 2)) (A B C : (W → ZMod 2) →ₗ[ZMod 2] ((Fin ν → Bool) → ZMod 2))
    (a0 b0 c0 : St → (Fin ν → Bool) → ZMod 2) (st : St) (s : M) :
    let up := (Algebra.linearMap (ZMod 2) K).compLeft (Fin ν → Bool)
    R1CS (up ∘ₗ A ∘ₗ unpack) (up ∘ₗ B ∘ₗ unpack) (up ∘ₗ C ∘ₗ unpack)
      (fun st => up (a0 st)) (fun st => up (b0 st)) (fun st => up (c0 st)) st s ↔
    (A (unpack s) + a0 st) * (B (unpack s) + b0 st) = C (unpack s) + c0 st := by
  intro up
  simp only [R1CS, funext_iff, Pi.mul_apply, Pi.add_apply, LinearMap.comp_apply, up, LinearMap.compLeft_apply,
    Function.comp_apply, Algebra.linearMap_apply, ← map_add, ← map_mul, (algebraMap (ZMod 2) K).injective.eq_iff]
end StateRestoration
#print axioms StateRestoration.row_sr
#print axioms StateRestoration.r1cs_bits

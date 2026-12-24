import ComposedSoundness
import ZerocheckDescent

/-! The whole interactive oracle proof for an affine R1CS over F0: one explicit verifier,
knowledge soundness against an adaptive prover, and completeness of the same verifier. -/
open Polynomial Finset
namespace AffineOracleProof
open ComposedSoundness (Pr)
open ZerocheckDescent (Proto Strat run finalForm mle top_inner)

variable {F0 F K G R J : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K]
  [Algebra F0 K] [Algebra F K] [AddCommGroup G] [Module F G] [Fintype G]
  [Fintype R] [DecidableEq R] [Fintype J]

/-- public parameters and statement; k = κ+1, 2^ν constraints, m descent steps -/
structure Params (F0 F K R J Ω Qs : Type) [Field F0] [Field F] [Field K] [Fintype K]
    [Algebra F0 K] [Algebra F K] (κ ν m : ℕ) where
  A : (R → J → K) →ₗ[F0] ((Fin ν → Bool) → K)
  B : (R → J → K) →ₗ[F0] ((Fin ν → Bool) → K)
  C : (R → J → K) →ₗ[F0] ((Fin ν → Bool) → K)
  a0 : (Fin ν → Bool) → K
  b0 : (Fin ν → Bool) → K
  c0 : (Fin ν → Bool) → K
  D : Proto K (R → J → K) F0 m
  ζ : J → K
  hat : (R → J → K) → R → F[X]
  hdeg : ∀ ψ i, (hat ψ i).natDegree ≤ κ
  hval : ∀ ψ i j, aeval (ζ j) (hat ψ i) = ψ i j
  ψ0 : Ω → R → J → K
  pos : Qs → Finset F

variable {Ω Qs : Type} [Fintype Ω] [Fintype Qs] {κ ν m : ℕ} (pp : Params F0 F K R J Ω Qs κ ν m)

def Params.Wit (s : R → J → K) : Prop := (pp.A s + pp.a0) * (pp.B s + pp.b0) = pp.C s + pp.c0

/-- challenges of the PIOP step (τ, r, β) -/
abbrev Θ3 (K : Type) (ν : ℕ) := (Fin ν → K) × (Fin ν → K) × (Fin 3 → K)

/-- every message is a function of the earlier challenges only (Strat and D.St are game trees) -/
structure Prover (G : Type) (e : ℕ) where
  z1 : (R → Fin e → G) → Fin (κ + e) → G
  sumcheckStrat : (R → Fin e → G) → (Fin ν → K) → Strat K ν
  descentStrat : (R → Fin e → G) → Θ3 K ν → pp.D.St
  y0 : (R → Fin e → G) → Θ3 K ν × pp.D.Θ → Ω → K
  z2 : (R → Fin e → G) → Θ3 K ν × pp.D.Θ → Ω → K → F[X]

/-- ψ', computed from the challenges alone -/
noncomputable def Params.psi (θ : Θ3 K ν × pp.D.Θ) : R → J → K :=
  (top_inner (pp.D.form (finalForm pp.A pp.B pp.C θ.1.2.1 θ.1.2.2) θ.2)).choose

/-- y' (none = a descent check failed) -/
def Params.yval {e : ℕ} (P : Prover pp G e) (c : R → Fin e → G) (θ : Θ3 K ν × pp.D.Θ) : Option K :=
  pp.D.val (∑ u, θ.1.2.2 u * run (P.sumcheckStrat c θ.1.1) θ.1.1 θ.1.2.1 0 u -
    ∑ u, θ.1.2.2 u * ![mle pp.a0 θ.1.2.1, mle pp.b0 θ.1.2.1, mle pp.c0 θ.1.2.1] u) (P.descentStrat c θ.1) θ.2

/-- the verifier; (x,v) are the committed points -/
def Params.Accept {ι : Type} (x : ι → F) (v : ι → R → F) {e : ℕ} (P : Prover pp G e) :
    (R → Fin e → G) × (Θ3 K ν × pp.D.Θ) × Ω × K × Qs → Prop
  | ⟨c, θ, ω, γ, q⟩ => ∃ y', pp.yval P c θ = some y' ∧
      (P.z2 c θ ω γ).natDegree ≤ 2 * κ ∧
      ∑ j, aeval (pp.ζ j) (P.z2 c θ ω γ) = y' + γ * P.y0 c θ ω ∧
      ∀ a ∈ pp.pos q, ∃ s, x s = a ∧
        ∑ t : Fin (κ + e), x s ^ (t : ℕ) • P.z1 c t =
          ∑ i, v s i • ∑ t : Fin e, x s ^ (t : ℕ) • c i t ∧
        (P.z2 c θ ω γ).eval (x s) =
          ∑ i, (pp.hat (fun i j => pp.psi θ i j + γ * pp.ψ0 ω i j) i).eval (x s) * v s i

/-- **Knowledge soundness of the interactive oracle proof.** -/
theorem knowledge_sound [Nonempty Ω] {ι : Type} [Fintype ι] (x : ι → F) (v : ι → R → F)
    (e s0 : ℕ) (he : 1 ≤ e) (hek : e ≤ κ) (hK : RationalOpening.Killer pp.ψ0) (εQ : ℚ)
    (hQ : ∀ A : Finset F, A.card ≤ 2 * κ + s0 → Pr (fun q => pp.pos q ⊆ A) ≤ εQ)
    (Ext : (R → Fin e → G) → (Fin (κ + e) → G) → (R → J → K))
    (hExt : ∀ c z, ComposedSoundness.IsExt κ s0 x v pp.ζ (LigeroProximity.agree x v c z) (Ext c z)) (P : Prover pp G e) :
      Pr (fun t => pp.Accept x v P t ∧ ¬ pp.Wit (Ext t.1 (P.z1 t.1))) ≤
        LigeroProximity.pinError (Fintype.card ι) (Fintype.card R) (κ + 1) e s0 (Fintype.card G) +
          (3 * ν + 3 + m : ℚ) / Fintype.card K + εQ := by
  have H := ComposedSoundness.rot_sound (G := G) (Θ := Θ3 K ν × pp.D.Θ) x v κ e s0 he hek pp.ζ pp.ψ0 hK
    pp.hat pp.hdeg pp.hval pp.pos εQ hQ Ext hExt
  have := H pp.Wit ((3 * ν + 1 + m : ℚ) / Fintype.card K) P.z1 (fun _ => pp.psi)
    (fun c θ => (pp.yval P c θ).getD 0) (fun c θ => (pp.yval P c θ).isSome) P.y0 P.z2
    (by positivity) (fun c s hs => le_trans (ComposedSoundness.Pr_mono ?_)
      (ZerocheckDescent.stepsZerocheck_sound_affine pp.D pp.A pp.B pp.C pp.a0 pp.b0 pp.c0 s hs (P.sumcheckStrat c) (P.descentStrat c)))
  · refine le_trans (ComposedSoundness.Pr_mono ?_) (this.trans (le_of_eq (by ring)))
    rintro ⟨c, θ, ω, γ, q⟩ ⟨⟨y', h1, h2, h3, h4⟩, hw⟩
    exact ⟨hw, by simp [h1], h2, by simpa [h1] using h3, h4⟩
  · rintro ⟨⟨τ, r, β⟩, θ⟩ ⟨h1, h2⟩
    obtain ⟨y', hy⟩ := Option.isSome_iff_exists.1 h1
    rw [hy, Option.getD_some] at h2
    refine hy.trans (congrArg some ?_)
    rw [← h2]
    exact ((top_inner _).choose_spec s).symm

omit [Fintype F] [Fintype G] [DecidableEq R] [Fintype Ω] [Fintype Qs] in
/-- **Completeness** of the same verifier: the honest commitment is v(x) = (f_i(x))_i, f = hat w. -/
theorem complete {ι : Type} (x : ι → F) (hpos : ∀ q, ∀ a ∈ pp.pos q, ∃ s, x s = a) (e : ℕ)
    (w : R → J → K) (hw : pp.Wit w) :
    ∃ P : Prover pp G e, ∀ t, pp.Accept x (fun s i => (pp.hat w i).eval (x s)) P t := by
  obtain ⟨sumcheckStrat, h3⟩ := ZerocheckDescent.zerocheck_complete _ _ _ hw
  choose descentStrat h4 using fun θ : Θ3 K ν => pp.D.complete (finalForm pp.A pp.B pp.C θ.2.1 θ.2.2) w
  refine ⟨⟨fun c n => ∑ i, ∑ t : Fin e, (X ^ (t : ℕ) * pp.hat w i).coeff n • c i t,
    fun _ => sumcheckStrat, fun _ => descentStrat, fun _ _ ω => RationalOpening.pair (pp.ψ0 ω) w,
    fun _ θ ω γ => ∑ i, pp.hat (fun i j => pp.psi θ i j + γ * pp.ψ0 ω i j) i * pp.hat w i⟩, ?_⟩
  rintro ⟨c, ⟨⟨τ, r, β⟩, θ⟩, ω, γ, q⟩
  obtain ⟨c1, c2, c3⟩ := RationalOpening.complete_sum
    (pp.hdeg fun i j => pp.psi ((τ, r, β), θ) i j + γ * pp.ψ0 ω i j) (pp.hdeg w)
    (pp.hval _) (pp.hval w)
  refine ⟨RationalOpening.pair (pp.psi ((τ, r, β), θ)) w, ?_, c1, by rw [← RationalOpening.pair_add]; exact c2,
    fun a ha => ?_⟩
  · have e1 : ∑ u, β u * run (sumcheckStrat τ) τ r 0 u -
        ∑ u, β u * ![mle pp.a0 r, mle pp.b0 r, mle pp.c0 r] u = finalForm pp.A pp.B pp.C r β w := by
      change _ = ∑ u, β u * ![mle (pp.A w) r, mle (pp.B w) r, mle (pp.C w) r] u
      rw [← h3 τ r]
      have ad := fun a b => (ZerocheckDescent.mle_linear r).map_add a b
      simp only [Fin.sum_univ_three, ad, Matrix.cons_val]
      ring
    unfold Params.yval
    dsimp only
    rw [e1, h4 (τ, r, β) θ]
    exact congrArg some ((top_inner _).choose_spec w)
  · obtain ⟨s, hs⟩ := hpos q a ha
    refine ⟨s, hs, ?_, c3 _⟩
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_smul]
    congr 1
    have hd : (X ^ (t : ℕ) * pp.hat w i).natDegree < κ + e := by
      have h1 := natDegree_mul_le (p := X ^ (t : ℕ)) (q := pp.hat w i)
      have h2 := pp.hdeg w i
      have h3 := t.2
      rw [natDegree_X_pow] at h1; omega
    have := eval_eq_sum_range' hd (x s)
    rw [Finset.sum_range, eval_mul, eval_pow, eval_X] at this
    rw [mul_comm (eval _ _), this]
    exact sum_congr rfl fun n _ => mul_comm _ _

/-- descent protocols exist: the one-step instance F0 ≤ K (longer towers: iterate Proto.step) -/
noncomputable example [Fintype F0] : Proto K (R → J → K) F0 1 :=
  have : Module.Finite F0 K := Module.Finite.of_finite
  Proto.step (F' := K) (Module.finBasis F0 K) (Proto.top K _)
end AffineOracleProof
#print axioms AffineOracleProof.knowledge_sound
#print axioms AffineOracleProof.complete

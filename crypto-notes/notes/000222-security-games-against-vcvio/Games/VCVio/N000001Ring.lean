import Games.N000006.Rom
import Games.VCVio.N000001Solvers
import LatticeCrypto.MLDSA.Concrete.NTT
import LatticeCrypto.MLDSA.Concrete.Rounding
import LatticeCrypto.MLDSA.SecurityNMA
/-! The ring, the norm, the rounding and the MLWE problem of note 000001 are those of VCVio's ML-DSA-65. -/
open Common hiding laws
open OracleComp Sylvanite References.Oracle LatticeCrypto LatticeCrypto.TransformOps MLDSA Classical
namespace Games.VCVio.N000001
variable {n : ℕ}

/-- Coefficients as a ring element, and a flat vector as a vector of ring elements. -/
def poly (f : Fin 256 → Fq) : Rq := Poly.ofPi (n := 256) f
def polys (v : Vec n Fq) : RqVec n := Vector.ofFn fun j => poly fun k => v (finProdFinEquiv (j, k))

def coef (a : Rq) (k : Fin 256) : Fq := Vector.get a k

theorem coef_poly (f) : coef (poly f) = f := funext fun k => Poly.get_ofPi (n := 256) f k
theorem poly_ext {a b : Rq} (h : coef a = coef b) : a = b := Poly.ext_get_eq (congrFun h)
theorem poly_coef (a) : poly (coef a) = a := poly_ext (coef_poly _)
theorem coef_add (a b) : coef (a + b) = coef a + coef b := funext (Concrete.Rq.get_add a b)
theorem coef_mul (a b) : coef (a * b) = negacyclicConvCoeff (coef a) (coef b) := funext (vectorKernel_mul_get (n := 256) a b)
theorem polys_get (v : Vec n Fq) (j : Fin n) : (polys v).get j = poly fun k => v (finProdFinEquiv (j, k)) := Vector.getElem_ofFn ..
theorem vector_ext {α} {a b : Vector α n} (h : ∀ j : Fin n, a.get j = b.get j) : a = b := Vector.ext fun i hi => h ⟨i, hi⟩
theorem place (j : Fin n) (k : Fin 256) : (finProdFinEquiv (j, k)).divNat = j ∧ (finProdFinEquiv (j, k)).modNat = k :=
  Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (j, k))

theorem polys_bijective : Function.Bijective (polys (n := n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun a i => coef (a.get i.divNat) i.modNat, fun v => funext fun i => ?_, fun a => vector_ext fun j => ?_⟩
  · simp only [polys_get, coef_poly]; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  · simp only [polys_get, place]; exact poly_coef _

theorem polys_add (v w : Vec n Fq) : polys (v + w) = polys v + polys w := vector_ext fun j => by
  rw [show (polys v + polys w).get j = (polys v).get j + (polys w).get j from Vector.getElem_add ..]
  exact poly_ext (by simp only [polys_get, coef_add, coef_poly]; rfl)

/-- The product in `R_q`. -/
theorem ringMul_eq (a : Fin 256 → Fq) (v : Vec n Fq) (j) : poly (ringMul a v j) = poly a * (polys v).get j := poly_ext <| funext fun k => by
  rw [coef_mul, polys_get, coef_poly, coef_poly, coef_poly, negacyclicConvCoeff, Fintype.sum_prod_type_right, ringMul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have s : (k - e).val = (256 - e + k) % 256 := congrArg Fin.val (Fin.sub_def k e)
  rw [Finset.sum_eq_single (k - e) (fun i _ h => if_neg fun c => h (Fin.ext (by dsimp only at c; omega))) (by simp)]
  by_cases h : e ≤ k <;> simp only [h, if_true, if_false] <;> rw [Fin.le_def] at h
  · rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_pos (by omega), if_neg (by omega), neg_mul]

/-- The infinity norm. -/
theorem size_eq (v : Vec n Fq) : polyVecNorm (polys v) = size (centred v) := eq_of_forall_ge_iff fun b => by
  have one (a : Rq) : normOps.cInfNorm a ≤ b ↔ ∀ k, (coef a k).valMinAbs.natAbs ≤ b := by
    unfold normOps zmodPolyNormOps normOpsOfCenteredView cInfNormOf
    dsimp only; rw [Finset.sup_le_iff]
    exact ⟨fun h k => h k (Finset.mem_univ _), fun h k _ => h k⟩
  simp only [polyVecNorm, PolyVec.cInfNorm_le_iff, size, Finset.sup_le_iff, one]
  refine .trans (forall_congr' fun j => by rw [polys_get, coef_poly]) ⟨fun h i _ => ?_, fun h j k => h _ (Finset.mem_univ _)⟩
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact h j k

/-- Power2Round, Decompose, MakeHint and UseHint on each coefficient. -/
theorem rounding_eq (t z : Vec 6 Fq) (i) (h : Bool) : Concrete.power2RoundCoeff (t i) = ((high t i).val, low t i) ∧
    Concrete.decomposeCoeff (t i) mldsa65.gamma2 = ((decompose (t i)).1.toNat, (decompose (t i)).2) ∧
    Concrete.makeHintCoeff (z i) (t i) mldsa65.gamma2 = Common.makeHint z t i ∧
    Concrete.useHintCoeff h (t i) mldsa65.gamma2 = (Common.useHint h (t i)).val := by
  have g : mldsa65.gamma2 = 261888 := by decide
  have val (r : Fq) : ∃ x < 8380417, r.val = x ∧ ZMod.val (n := modulus) r = x := ⟨_, r.val_lt, rfl, rfl⟩
  have d (r : Fq) : Concrete.decomposeCoeff r 261888 = ((decompose r).1.toNat, (decompose r).2) ∧ 0 ≤ (decompose r).1 ∧ (decompose r).1 < 16 := by
    have key (x : ℕ) (lt : x < 8380417) : let y : ℤ × ℤ := if x - modpm x 523776 = 8380416 then (0, modpm x 523776 - 1)
          else ((x - modpm x 523776) / 523776, modpm x 523776)
        (if x % 523776 ≤ 261888 then if 523776 * (x / 523776) = 8380416 then (0, (x % 523776 : ℕ) - 1) else (x / 523776, (x % 523776 : ℕ))
          else if 523776 * (x / 523776 + 1) = 8380416 then (0, (x % 523776 : ℕ) - 523776 - 1)
          else (x / 523776 + 1, (x % 523776 : ℕ) - 523776) : ℕ × ℤ) = (y.1.toNat, y.2) ∧ 0 ≤ y.1 ∧ y.1 < 16 := by
      unfold modpm
      split_ifs <;> refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
    rw [decompose_form]; exact key r.val r.val_lt
  have v {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 16) : (x : ZMod 16).val = x.toNat := by
    have := ZMod.val_intCast (n := 16) x; omega
  have u (h : Bool) (r : Fq) : Concrete.useHintCoeff h r 261888 = (Common.useHint h r).val := by
    obtain ⟨e, a, b⟩ := d r
    simp only [Concrete.useHintCoeff, e, useHint_form, modulus]
    generalize decompose r = x at *
    have p := ZMod.val_intCast (n := 16) (x.1 + 1); have m := ZMod.val_intCast (n := 16) (x.1 - 1)
    push_cast at p m
    split_ifs
    · omega
    · omega
    · exact (v a b).symm
  rw [g]
  refine ⟨?_, (d _).1, ?_, u ..⟩
  · obtain ⟨x, lt, e, e'⟩ := val (t i)
    simp only [Concrete.power2RoundCoeff, Concrete.power2Scale, droppedBits, high_form, low_form, modpm, Fin.val_ofNat, e, e']
    split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · rw [makeHint_form, highBits_form, highBits_form]
    exact decide_eq_decide.2 (not_congr ((iff_of_eq (congrArg₂ _ (u false _) (u false _))).trans (ZMod.val_injective 16).eq_iff))

variable [ops : NTTRingOps] (laws : NTTRingLaws ops)

/-- The matrix in the transform domain. -/
def hat (A : Mat) : TqMatrix 6 5 := Vector.ofFn fun i => Vector.ofFn fun j => ops.toHat (poly (A i j))
include laws

omit laws in
theorem hat_get (A i j) : ((hat A).get i).get j = ops.toHat (poly (A i j)) :=
  (congrArg (Vector.get · j) (Vector.getElem_ofFn ..)).trans (Vector.getElem_ofFn ..)

theorem hat_bijective : Function.Bijective hat :=
  Function.bijective_iff_has_inverse.2 ⟨fun B i j => coef (ops.fromHat ((B.get i).get j)),
    fun A => by simp only [hat_get, laws.fromHat_toHat, coef_poly],
    fun B => vector_ext fun i => vector_ext fun j => by rw [hat_get, poly_coef, laws.toHat_fromHat]⟩

/-- The product of the matrix with a vector. -/
theorem app_eq (A : Mat) (v : Vec 5 Fq) : hat A * polys v = polys (A.app v) := vector_ext fun i => by
  have dot (u w : TqVec 5) : ops.dot u w = ∑ j, ops.mulHat (u.get j) (w.get j) := by
    rw [TransformOps.dot, show Vector.zipWith ops.mulHat u w = .ofFn fun j => ops.mulHat (u.get j) (w.get j) from Vector.ext fun _ _ => by simp; rfl,
      ← List.sum_ofFn, List.sum_eq_foldl, ← Vector.toList_ofFn, Vector.foldl_toList]
  change (ops.unhatVec (ops.matVecMul (hat A) (ops.hatVec (polys v)))).get i = _
  rw [unhatVec_get, matVecMul, Vector.get_map, dot]
  simp only [hat_get, hatVec_get, ← laws.toHat_mul, ← ringMul_eq, Fin.sum_univ_five, ← laws.toHat_add, laws.fromHat_toHat]
  refine poly_ext (funext fun k => ?_)
  simp only [polys_get, coef_add, coef_poly, Mat.app, Fin.sum_univ_five, place, Pi.add_apply]

/-- The product of a challenge with a vector. -/
theorem scale_eq (c : Fin 256 → ℤ) (v : Vec n Fq) : ops.coeffScalarVecMul (poly fun k => c k) (polys v) = polys (scale c v) := vector_ext fun j => by
  rw [coeffScalarVecMul_get, ← ringMul_eq, polys_get]
  simp only [scale, place]

/-- The vector that Verify rounds (line 9 of Algorithm 8), for primitives that shift `t₁` as the note does. -/
theorem approx_eq (prims : Primitives mldsa65) (A : Mat) (c : Fin 256 → ℤ) (z : Vec 5 Fq) (t t₁) (h : prims.power2RoundShiftVec t₁ = polys (scaleUp t)) :
    computeWApprox mldsa65 prims (hat A) (poly fun k => c k) (polys z) t₁ = polys (A.app z - scale c (scaleUp t)) := by
  have sub (v w : Vec 6 Fq) : polys v - polys w = polys (v - w) := vector_ext fun j => by
    rw [show (polys v - polys w).get j = (polys v).get j - (polys w).get j from Vector.getElem_sub ..]
    have one (a b : Rq) : coef (a - b) = coef a - coef b := funext (Concrete.Rq.get_sub a b)
    exact poly_ext (by simp only [polys_get, one, coef_poly]; rfl)
  refine (NMA.computeWApprox_eq_mul_sub_smul mldsa65 prims laws ..).trans ?_
  rw [← sub, ← app_eq laws, ← scale_eq laws, ← h]; rfl

omit ops laws in
/-- VCVio's own shift is that one. -/
theorem shift_eq (t : Fin 256 → Fin 1024) : Concrete.power2RoundShift (poly fun k => (t k).val) = poly fun k => (t k).val * 2 ^ 13 :=
  have one (a : Rq) : coef (Concrete.power2RoundShift a) = fun k => (8192 : ℕ) * coef a k := funext fun k => Poly.get_map (n := 256) _ a k
  poly_ext (by simp only [one, coef_poly]; exact funext fun k => (mul_comm ..).trans (by norm_num))

omit ops laws in
theorem law_along {A B : Type} [Fintype A] [Nonempty A] [SampleableType B] {f : A → B} (h : f.Bijective) :
    lawOf (uniformSample B) = (PMF.uniformOfFintype A).map f := by
  letI := Fintype.ofBijective f h
  haveI : Nonempty B := ⟨f (Classical.arbitrary A)⟩
  rw [Games.N000006.uniform_map f h]
  ext x; rw [← pr_law]; simp

omit ops laws in
theorem law_shortVec (n) : lawOf (NMA.sampleShortVec n 4) = (lawOf (short n)).map fun s => polys (modq s) := by
  have val (x : Fin 9) : ((-4 + (x.val : ℤ) : ℤ) : Fq).valMinAbs = -4 + x.val := by revert x; decide
  let f (v : Vec n (Fin 9)) : {v : RqVec n // polyVecBounded v 4} := ⟨polys (modq fun i => -4 + (v i).val), by
    rw [polyVecBounded, size_eq]; exact Finset.sup_le fun i _ => by simp only [centred, modq, val]; omega⟩
  have h : f.Bijective := ⟨fun v w e => funext fun i => Fin.ext (by
    have := congrArg ZMod.valMinAbs (congrFun (polys_bijective.1 (congrArg Subtype.val e)) i)
    simp only [modq, val] at this; omega), fun ⟨a, ha⟩ => by
      obtain ⟨v, rfl⟩ := polys_bijective.2 a
      rw [polyVecBounded, size_eq] at ha
      have le (i) : (v i).valMinAbs.natAbs ≤ 4 := (Finset.le_sup (f := fun i => (centred v i).natAbs) (Finset.mem_univ i)).trans ha
      refine ⟨fun i => ⟨((v i).valMinAbs + 4).toNat, by have := le i; omega⟩, Subtype.ext (congrArg polys (funext fun i => ?_))⟩
      have := le i
      rw [modq, show -4 + ((((v i).valMinAbs + 4).toNat : ℕ) : ℤ) = (v i).valMinAbs by omega, ZMod.coe_valMinAbs]⟩
  rw [NMA.sampleShortVec, law_map, @law_along _ _ _ _ (_) _ h, short, law_map, law_uniform, PMF.map_comp, PMF.map_comp]; rfl

/-- MLWE under ML-DSA-65 is VCVio's own problem, for a distinguisher that draws the seed itself. -/
theorem mlwe65_eq (D : NoisyLearning.Adversary mlwe65) (B : NoisyLearning.Adversary (NMA.mldsaMatrixMLWE mldsa65))
    (h : ∀ A (t : Vec 6 Fq), lawOf (B (hat A, polys t)) = (PMF.uniformOfFintype Rho).bind fun ρ => lawOf (D ((ρ, A), t))) :
    NoisyLearning.advantage mlwe65 D = NoisyLearning.advantage (NMA.mldsaMatrixMLWE mldsa65) B := by
  have moved {A S T A' S' T' R : Type} [Add T] [Add T'] {pR : PMF R} {pA : PMF A} {pS : PMF S} {pE pU : PMF T} {f : S → A → T} {f' : S' → A' → T'}
      {a : A → A'} {s : S → S'} {t : T → T'} {D : (R × A) × T → PMF Bool} {B} (hf : ∀ x y e, f' (s y) (a x) + t e = t (f y x + e))
      (h : ∀ x y, B (a x, t y) = pR.bind fun ρ => D ((ρ, x), y)) {pRA} (p : ∀ g : _ → PMF Bool, PMF.bind pRA g = pR.bind fun ρ => pA.bind fun x => g (ρ, x)) :
      lweReal pRA pS pE (fun y x => f y x.2) D = lweReal (pA.map a) (pS.map s) (pE.map t) f' B ∧
        lweIdeal pRA pU D = lweIdeal (pA.map a) (pU.map t) B := by
    simp only [lweReal, lweIdeal, PMF.bind_map, Function.comp_def, hf, h, p]
    constructor <;> rw [PMF.bind_comm] <;> simp only [PMF.bind_comm pR]
  have a : lawOf (NMA.mldsaMatrixMLWE mldsa65).sampleChallenge = _ := law_along (B := TqMatrix 6 5) (hat_bijective laws)
  have u : lawOf (NMA.mldsaMatrixMLWE mldsa65).sampleUniform = _ := law_along (B := RqVec 6) polys_bijective
  have s : lawOf (NMA.mldsaMatrixMLWE mldsa65).sampleSecret = _ := law_shortVec 5
  have e : lawOf (NMA.mldsaMatrixMLWE mldsa65).sampleError = (lawOf (modq <$> short 6)).map polys :=
    (law_shortVec 6).trans (by rw [law_map, PMF.map_comp]; rfl)
  have := moved (pS := lawOf (short 5)) (pE := lawOf (modq <$> short 6)) (pU := PMF.uniformOfFintype (Vec 6 Fq)) (f := fun y x => Mat.app x (modq y))
    (f' := fun y x => x * y) (a := hat) (s := fun y => polys (modq y)) (t := polys) (D := fun x => lawOf (D x)) (B := fun x => lawOf (B x))
    (fun x y e => by rw [app_eq laws, polys_add]) h unif_prod
  rw [lwe_eq, lwe_eq, a, u, s, e]
  simp only [mlwe65, law_uniform]
  rw [this.1, this.2]; rfl

/-- Each distinguisher has such a counterpart, and each of VCVio's is one. -/
theorem mlwe65_onto : (∀ D : NoisyLearning.Adversary mlwe65, ∃ B : NoisyLearning.Adversary (NMA.mldsaMatrixMLWE mldsa65),
      ∀ A (t : Vec 6 Fq), lawOf (B (hat A, polys t)) = (PMF.uniformOfFintype Rho).bind fun ρ => lawOf (D ((ρ, A), t))) ∧
    ∀ B : NoisyLearning.Adversary (NMA.mldsaMatrixMLWE mldsa65), ∃ D : NoisyLearning.Adversary mlwe65,
      ∀ A (t : Vec 6 Fq), lawOf (B (hat A, polys t)) = (PMF.uniformOfFintype Rho).bind fun ρ => lawOf (D ((ρ, A), t)) := by
  obtain ⟨f, hf⟩ := (hat_bijective laws).1.hasLeftInverse
  obtain ⟨g, hg⟩ := (polys_bijective (n := 6)).1.hasLeftInverse
  refine ⟨fun D => ⟨fun x => anyOf Rho >>= fun ρ => D ((ρ, f x.1), g x.2), fun A t => ?_⟩,
    fun B => ⟨fun x => B (hat x.1.2, polys x.2), fun _ _ => (PMF.bind_const ..).symm⟩⟩
  refine (liftM_bind ..).trans (congrArg₂ PMF.bind (law_uniform _) (funext fun ρ => ?_))
  exact congrArg₂ (fun a b => lawOf (D ((ρ, a), b))) (hf A) (hg t)

omit ops laws in
/-- VCVio's own transform meets the laws. -/
theorem laws_hold : NTTRingLaws Concrete.concreteNTTRingOps := Concrete.concreteNTTRingLaws

end Games.VCVio.N000001

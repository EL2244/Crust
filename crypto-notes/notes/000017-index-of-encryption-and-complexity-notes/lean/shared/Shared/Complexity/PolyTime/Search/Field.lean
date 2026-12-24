import Shared.Complexity.PolyTime.Search.Elimination
import Shared.Algebra.Fields.Existence

/-! Extension fields with computed operations. An element is written by its coordinates in the basis `1, θ, θ², …`.
A field of polynomial size is found by trying all polynomials. A larger one needs a given irreducible polynomial. -/

noncomputable section

namespace Complexity

universe u v

open Polynomial

section Coordinates
variable {K L : Type} [Field K] [CommRing L] [Algebra K L] {n : ℕ}

/-- The monic polynomial of degree `n` with the lower coefficients `c`. -/
def monicWith (c : Fin n → K) : K[X] := X ^ n + ∑ i, C (c i) * X ^ i.1

theorem monic_monicWith (c : Fin n → K) : (monicWith c).Monic := monic_X_pow_add (degree_sum_fin_lt c)

theorem degree_monicWith (c : Fin n → K) : (monicWith c).degree = n := by
  rw [monicWith, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c), degree_X_pow]

theorem monicWith_coeff {f : K[X]} (monic : f.Monic) (h : f.natDegree = n) : monicWith (fun i : Fin n => f.coeff i) = f := by
  subst h
  rw [monicWith, Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i), ← monic.as_sum]

/-- The element with the coordinates `u`. -/
def ofCoordinates (θ : L) : (Fin n → K) →ₗ[K] L := Fintype.linearCombination K fun i => θ ^ i.1

theorem ofCoordinates_apply (θ : L) (u : Fin n → K) : ofCoordinates θ u = ∑ i, u i • θ ^ i.1 := rfl

/-- Multiplication by a root of `monicWith c`, in coordinates. -/
def timesRoot (c v : Fin n → K) : Fin n → K :=
  ∑ i, v i • if h : i.1 + 1 < n then Pi.single ⟨i.1 + 1, h⟩ 1 else -c

/-- Multiplication, in coordinates. -/
def mulCoordinates (c u v : Fin n → K) : Fin n → K := ∑ i, u i • (fun w => timesRoot c w)^[i.1] v

theorem ofCoordinates_mul {c : Fin n → K} {θ : L} (root : aeval θ (monicWith c) = 0) (u v : Fin n → K) :
    ofCoordinates θ (mulCoordinates c u v) = ofCoordinates θ u * ofCoordinates θ v := by
  have top : θ ^ n = -ofCoordinates θ c :=
    eq_neg_of_add_eq_zero_left (by simpa [monicWith, ofCoordinates_apply, Algebra.smul_def] using root)
  have step (v : Fin n → K) : ofCoordinates θ (timesRoot c v) = θ * ofCoordinates θ v := by
    rw [timesRoot, map_sum, ofCoordinates_apply θ v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul_comm, ← pow_succ']
    split_ifs with h
    · simp [ofCoordinates_apply, Pi.single_apply]
    · rw [map_neg, ← top, show i.1 + 1 = n by omega]
  have power (k) : ofCoordinates θ ((fun w => timesRoot c w)^[k] v) = θ ^ k * ofCoordinates θ v := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', step, ih, pow_succ', mul_assoc]
  rw [mulCoordinates, map_sum, ofCoordinates_apply θ u, Finset.sum_mul]
  simp only [map_smul, power, smul_mul_assoc]

theorem ofCoordinates_bijective [Finite K] (c : Fin n → K) :
    Function.Bijective (ofCoordinates (K := K) (n := n) (AdjoinRoot.root (monicWith c))) := by
  have card : Nat.card (AdjoinRoot (monicWith c)) = Nat.card (Fin n → K) := by
    rw [AdjoinRoot.natCard_eq (monic_monicWith c).ne_zero, natDegree_eq_of_degree_eq_some (degree_monicWith c), Nat.card_fun]
    simp
  have : Finite (AdjoinRoot (monicWith c)) := Nat.finite_of_card_ne_zero (card ▸ Nat.card_pos.ne')
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨(injective_iff_map_eq_zero _).2 fun u h => funext fun j => ?_, card.symm⟩
  have zero : ∑ i, C (u i) * X ^ i.1 = 0 := eq_zero_of_dvd_of_degree_lt (p := monicWith c)
    (AdjoinRoot.mk_eq_zero.1 (by simpa [ofCoordinates_apply, Algebra.smul_def] using h))
    (degree_monicWith c ▸ degree_sum_fin_lt u)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using congrArg (coeff · j.1) zero

theorem irreducible_monicWith_iff [Finite K] (pos : 0 < n) (c : Fin n → K) :
    Irreducible (monicWith c) ↔ ∀ u v, mulCoordinates c u v = 0 → u = 0 ∨ v = 0 := by
  have bij := ofCoordinates_bijective c
  have mul := ofCoordinates_mul (c := c) (θ := AdjoinRoot.root (monicWith c)) (by simp)
  simp only [← map_eq_zero_iff _ bij.1, mul]
  refine ⟨fun h u v => have := Fact.mk h; mul_eq_zero.1, fun h => Prime.irreducible ⟨(monic_monicWith c).ne_zero, fun unit => ?_,
    fun f g dvd => ?_⟩⟩
  · exact pos.ne' (by simpa [degree_monicWith] using degree_eq_zero_of_isUnit unit)
  · obtain ⟨u, hu⟩ := bij.2 (AdjoinRoot.mk _ f)
    obtain ⟨v, hv⟩ := bij.2 (AdjoinRoot.mk _ g)
    simp only [← AdjoinRoot.mk_eq_zero, map_mul, ← hu, ← hv] at dvd ⊢
    exact h u v dvd

end Coordinates

variable {α : Type u} {e : α → Tree} {K : α → Type} [∀ a, Coded (K a)] [∀ a, Field (K a)] [∀ a, Fintype (K a)] {n : α → ℕ}

/-- A family of extensions of `K a` of degree `n a`, whose elements are written by their coordinates and whose operations
take polynomial time. -/
structure ComputedExtension (e : α → Tree) (K : α → Type) [∀ a, Coded (K a)] [∀ a, Field (K a)] (n : α → ℕ) where
  L : α → Type
  [field : ∀ a, Field (L a)]
  [fintype : ∀ a, Fintype (L a)]
  [algebra : ∀ a, Algebra (K a) (L a)]
  [coded : ∀ a, Coded (L a)]
  coordinates : ∀ a, L a ≃ₗ[K a] (Fin (n a) → K a)
  enc_eq : ∀ a x, enc x = enc (coordinates a x)
  pfield : PField e L

attribute [instance] ComputedExtension.field ComputedExtension.fintype ComputedExtension.algebra ComputedExtension.coded

namespace ComputedExtension

/-- The extension by a root of a computed irreducible polynomial. Inverses are found by solving a linear system. -/
theorem of_irreducible {c : ∀ a, Fin (n a) → K a} (hK : PField e K) (hc : PTime e c)
    (irreducible : ∀ a, Irreducible (monicWith (c a))) : Nonempty (ComputedExtension e K n) := by
  have ⟨_, _, _, _⟩ := hK
  have hn := PTime.of_listed_fin hc.listed
  have : ∀ a, Fact (Irreducible (monicWith (c a))) := fun a => ⟨irreducible a⟩
  obtain ⟨L, _, _, φ, mul, one⟩ : ∃ (L : α → Type) (_ : ∀ a, Field (L a)) (_ : ∀ a, Algebra (K a) (L a))
      (φ : ∀ a, (Fin (n a) → K a) ≃ₗ[K a] L a), (∀ a u v, φ a (mulCoordinates (c a) u v) = φ a u * φ a v) ∧
        ∀ a, φ a (fun i => if i.1 = 0 then 1 else 0) = 1 := by
    refine ⟨fun a => AdjoinRoot (monicWith (c a)), inferInstance, inferInstance,
      fun a => .ofBijective _ (ofCoordinates_bijective (c a)), fun a => ofCoordinates_mul (by simp), fun a => ?_⟩
    have pos : 0 < n a := by simpa [degree_monicWith] using degree_pos_of_irreducible (irreducible a)
    refine (ofCoordinates_apply _ _).trans ((Finset.sum_eq_single ⟨0, pos⟩ (fun i _ hi => ?_) (by simp)).trans (by simp))
    rw [ite_eq_right fun h => hi (Fin.ext h), zero_smul]
  let _ (a) : Coded (L a) := .comap (φ a).symm (φ a).symm.injective
  let _ (a) : Fintype (L a) := .ofEquiv _ (φ a).toEquiv
  have mul' (a) (x y : L a) : (φ a).symm (x * y) = mulCoordinates (c a) ((φ a).symm x) ((φ a).symm y) :=
    (φ a).injective (by simp [mul])
  have vectors : PAdd e fun a => Fin (n a) → K a := by polytime
  have := vectors.bounded
  have bounded : Bounded e L := vectors.bounded.of_codes (fun a => (φ a).symm) fun _ _ => rfl
  have hmul : PTime (ext e fun a => (Fin (n a) → K a) × (Fin (n a) → K a)) fun p => mulCoordinates (c p.1) p.2.1 p.2.2 := by
    polytime [PTime.neg']
  have hone : PTime e fun a => (φ a).symm 1 :=
    PTime.congr (f := fun a (i : Fin (n a)) => if i.1 = 0 then (1 : K a) else 0) (by polytime) fun a =>
      (φ a).symm_apply_eq.2 (one a).symm
  let both (p : Σ a, L a × L a) : Σ a, (Fin (n a) → K a) × (Fin (n a) → K a) := ⟨p.1, (φ p.1).symm p.2.1, (φ p.1).symm p.2.2⟩
  have hx : PTime (ext e L) fun p => (φ p.1).symm p.2 := PTree.self.snd
  refine ⟨⟨L, fun a => (φ a).symm, fun _ _ => rfl,
    ⟨bounded, PTime.congr (g := fun a => (φ a).symm 0) vectors.zero fun _ => map_zero _,
      PTime.congr (g := fun p : Σ a, L a × L a => (φ p.1).symm (p.2.1 + p.2.2))
        (vectors.add.pull both .self) fun _ => map_add ..⟩,
    ⟨bounded, hone, PTime.congr (g := fun p : Σ a, L a × L a => (φ p.1).symm (p.2.1 * p.2.2))
      (hmul.pull both .self) fun _ => mul' ..⟩,
    ⟨PTime.congr (g := fun p : Σ a, L a => (φ p.1).symm (-p.2)) (.neg' (by polytime) hx) fun _ => map_neg ..⟩, ?_⟩⟩
  obtain ⟨w, hw, solves⟩ := PTime.exists_mulVec_eq (e := ext e L)
    (A := fun p => Matrix.of fun j (i : Fin (n p.1)) => (fun w => timesRoot (c p.1) w)^[i.1] ((φ p.1).symm p.2) j)
    (hK.pull _ ptree_ext) (by polytime) (by polytime [PTime.neg']) hone.weaken
  have system (a) (v u : Fin (n a) → K a) :
      (Matrix.of fun j (i : Fin (n a)) => (fun w => timesRoot (c a) w)^[i.1] v j).mulVec u = mulCoordinates (c a) u v :=
    funext fun j => by simp [Matrix.mulVec, dotProduct, mulCoordinates, mul_comm]
  classical
  refine PTime.congr (g := fun p : Σ a, L a => (φ p.1).symm p.2⁻¹) (.ite (.eq hx vectors.zero.weaken) hx hw) fun p => ?_
  obtain zero | ne := eq_or_ne p.2 0
  · simp [zero]
  · have := solves p ⟨(φ p.1).symm p.2⁻¹, by rw [system, ← mul', inv_mul_cancel₀ ne]⟩
    rw [system] at this
    rw [ite_eq_right (by simpa using ne), LinearEquiv.symm_apply_eq]
    exact inv_eq_of_mul_eq_one_left (by simpa [mul] using congrArg (φ p.1) this)

/-- **A field of polynomial size is constructed in polynomial time.** -/
theorem of_small (hK : PField e K) (listed : Listed e K) (hn : PTime e n) (pos : ∀ a, 0 < n a)
    (small : PBound e fun a => Fintype.card (K a) ^ n a) : Nonempty (ComputedExtension e K n) := by
  have ⟨_, _, _, _⟩ := hK
  have all : Listed e fun a => Fin (n a) → K a := .pi (.fin hn) (listed.pull _ ptree_ext) (small.of_le fun a => by simp)
  have := all.bounded
  obtain ⟨c, hc, h⟩ := PDec.exists_ptime (p := fun a c => Irreducible (monicWith c)) all
    (by simp only [irreducible_monicWith_iff (pos _)]; polytime [PTime.neg']) fun a => by
      obtain ⟨f, monic, irreducible, degree⟩ := FiniteField.exists_irreducible (K a) (pos a).ne'
      exact ⟨_, (monicWith_coeff monic degree).symm ▸ irreducible⟩
  exact of_irreducible hK hc h

variable (F : ComputedExtension e K n)

theorem card_eq (a : α) : Fintype.card (F.L a) = Fintype.card (K a) ^ n a := by
  simp [Fintype.card_congr (F.coordinates a).toEquiv]

omit [∀ a, Fintype (K a)] in
/-- An element is computed exactly when its coordinates are. -/
theorem ptime_iff {α' : Type v} {e' : α' → Tree} {φ : α' → α} {x : ∀ a, F.L (φ a)} :
    PTime e' x ↔ PTime e' fun a => F.coordinates (φ a) (x a) := by
  simp only [PTime, F.enc_eq]

theorem listed (listed : Listed e K) (hn : PTime e n) (small : PBound e fun a => Fintype.card (K a) ^ n a) :
    Listed e F.L :=
  .of_surjective (f := fun a => (F.coordinates a).symm)
    (.pi (.fin hn) (listed.pull _ ptree_ext) (small.of_le fun a => by simp))
    (F.ptime_iff.2 (PTime.var.congr fun _ => by simp)) fun a => (F.coordinates a).symm.surjective

end ComputedExtension

end Complexity

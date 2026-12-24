import WorstCaseEquivalence.Background.PrimeField
import Shared.Complexity.PolyTime.Search.Field
import Shared.Cryptography.Spaces

/-!
# Arithmetic in a given finite field takes polynomial time

An element is a vector of coefficients over the prime field. Products are reduced by the given polynomial, and inverses are found
by solving a linear system.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography

instance (K : GivenField) : Coded (Idx K) := inferInstanceAs (Coded (Idx (Fin K.modulus.natDegree → ZMod K.q)))

/-! ## Coordinates -/

namespace GivenField
open Polynomial
variable (K : GivenField)

theorem card : Nat.card K = K.q ^ K.modulus.natDegree :=
  (AdjoinRoot.natCard_eq K.monic.ne_zero).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])

theorem natDegree_pos : 0 < K.modulus.natDegree := K.irreducible.out.natDegree_pos

/-- The root of the modulus, whose powers are the basis. -/
def root : K := AdjoinRoot.root K.modulus

/-- The coefficients of the modulus, without the leading one. -/
def lowerCoefficients (i : Fin K.modulus.natDegree) : 𝔽 K.q := K.modulus.coeff i

/-- The field is a vector space over its prime field, and the coefficients are the coordinates. -/
def ofVector : (Fin K.modulus.natDegree → 𝔽 K.q) ≃ₗ[𝔽 K.q] K := (AdjoinRoot.powerBasis' K.monic).basis.equivFun.symm

theorem ofVector_apply (u) : K.ofVector u = ofCoordinates K.root u :=
  ((AdjoinRoot.powerBasis' K.monic).basis.equivFun_symm_apply u).trans (by rw [PowerBasis.coe_basis]; rfl)

theorem enc_eq (x : K) : enc x = enc (K.ofVector.symm x) := by
  show Tree.ofList (List.map _ (List.map _ _)) = Tree.ofList (List.map _ (List.map _ _))
  rw [List.map_map, List.map_map]
  rfl

theorem ofVector_mul (u v) : K.ofVector (mulCoordinates K.lowerCoefficients u v) = K.ofVector u * K.ofVector v := by
  have root := AdjoinRoot.eval₂_root K.modulus
  conv at root => enter [1, 3]; rw [← monicWith_coeff K.monic rfl]
  simp only [ofVector_apply]
  exact ofCoordinates_mul (θ := K.root) (c := K.lowerCoefficients) root u v

theorem ofVector_algebraMap (c : 𝔽 K.q) : (K.ofVector fun i => if i.1 = 0 then c else 0) = algebraMap _ K c := by
  rw [ofVector_apply, ofCoordinates_apply, Fintype.sum_eq_single ⟨0, K.natDegree_pos⟩]
  · simp [Algebra.smul_def]
  · exact fun i hi => by rw [ite_eq_right fun h => hi (Fin.ext h), zero_smul]

end GivenField

/-! ## The operations -/

variable {α : Type} {e : α → Tree} {K : α → GivenField}

private theorem ptime_description (hK : PTime e K) : PTime e fun a =>
    (Binary.mk (K a).q, (List.range ((K a).modulus.natDegree + 1)).map fun i => Binary.mk ((K a).modulus.coeff i).val) := hK

theorem btime_characteristic (hK : PTime e K) : BTime e fun a => (K a).q := (ptime_description hK).fst

theorem ptime_fieldDegree (hK : PTime e K) : PTime e fun a => (K a).modulus.natDegree :=
  (ptime_description hK).snd.tail.length.congr (by simp)

private theorem ptime_lowerCoefficients (hK : PTime e K) : PTime e fun a => (K a).lowerCoefficients := by
  obtain ⟨l, hl, eq⟩ : ∃ l : α → List (Binary ℕ), PTime e l ∧ ∀ a (i : Fin (K a).modulus.natDegree),
      Binary.mk ((K a).modulus.coeff i).val = (l a).getD i ⟨0⟩ := ⟨_, (ptime_description hK).snd, by simp [Nat.lt_succ_of_lt]⟩
  have read : PTime (ext e fun a => Fin (K a).modulus.natDegree) fun p => (l p.1).getD p.2 ⟨0⟩ := by polytime
  exact .lam (.fin (ptime_fieldDegree hK)) (PTree.congr read fun p => congrArg enc (eq p.1 p.2))

theorem ptime_ofVector {u : ∀ a, Fin (K a).modulus.natDegree → 𝔽 (K a).q} (hu : PTime e u) :
    PTime e fun a => (K a).ofVector (u a) :=
  PTree.congr hu (by simp [GivenField.enc_eq])

theorem ptime_toVector {x : ∀ a, K a} (hx : PTime e x) : PTime e fun a => (K a).ofVector.symm (x a) :=
  PTree.congr hx fun _ => (GivenField.enc_eq ..).symm

theorem ptime_algebraMap {c : ∀ a, 𝔽 (K a).q} (hK : PTime e K) (hc : PTime e c) : PTime e fun a => algebraMap _ (K a) (c a) :=
  have := (pfield_primeField (btime_characteristic hK)).add
  have := ptime_fieldDegree hK
  (ptime_ofVector (by polytime)).congr fun a => ((K a).ofVector_algebraMap (c a)).symm

theorem pfield_givenField (hK : PTime e K) : PField e fun a => K a := by
  have hF := pfield_primeField (btime_characteristic hK)
  have ⟨_, _, _, _⟩ := hF
  have := ptime_fieldDegree hK
  have := ptime_lowerCoefficients hK
  have vectors : PAdd e fun a => Fin (K a).modulus.natDegree → 𝔽 (K a).q := by polytime
  have := vectors.bounded
  have bounded : Bounded e fun a => K a := vectors.bounded.of_codes (fun a => (K a).ofVector.symm) fun a => (K a).enc_eq
  have zero : PTime e fun a => (0 : K a) := (ptime_ofVector vectors.zero).congr (by simp)
  have left := ptime_toVector (PTime.var (e := e) (ι := fun a => K a × K a)).fst
  have right := ptime_toVector (PTime.var (e := e) (ι := fun a => K a × K a)).snd
  have only := ptime_toVector (PTime.var (e := e) (ι := fun a => K a))
  have mul : PMul e fun a => K a := ⟨bounded, (ptime_algebraMap hK hF.mul.one).congr (by simp),
    (ptime_ofVector (K := fun p : Σ a, K a × K a => K p.1)
      (u := fun p => mulCoordinates (K p.1).lowerCoefficients ((K p.1).ofVector.symm p.2.1) ((K p.1).ofVector.symm p.2.2))
      (by polytime [PTime.neg'])).congr fun _ => by simp [GivenField.ofVector_mul]⟩
  refine ⟨⟨bounded, zero, (ptime_ofVector (left.add (by polytime) right)).congr (by simp)⟩, mul,
    ⟨(ptime_ofVector (only.neg' (by polytime))).congr (by simp)⟩, ?_⟩
  -- The inverse of `x` solves a linear system whose columns are the products of `x` with the basis.
  let A (p : Σ a, K a) := Matrix.of fun j i => (K p.1).ofVector.symm ((K p.1).ofVector (Pi.single i 1) * p.2) j
  have system (p u) : (A p).mulVec u = (K p.1).ofVector.symm ((K p.1).ofVector u * p.2) := by
    conv_rhs => rw [pi_eq_sum_univ' u]
    ext j
    simp [A, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_comm (u _)]
  obtain ⟨u, hu, solves⟩ := PTime.exists_mulVec_eq (e := ext e fun a => K a) (A := A) (hF.pull _ ptree_ext) (by polytime)
    (by polytime [ptime_ofVector, ptime_toVector]) (ptime_toVector mul.one.weaken)
  classical
  have solution := ptime_ofVector hu
  have x := PTime.var (e := e) (ι := fun a => K a)
  refine (PTime.ite (.eq x zero.weaken) x solution).congr fun p => ?_
  split_ifs with h
  · simp [h]
  · exact inv_eq_of_mul_eq_one_left (by simpa [system] using solves p ⟨(K p.1).ofVector.symm p.2⁻¹, by simp [system, h]⟩)

/-! ## Elements as bit strings -/

private theorem cast_div_two_pow (x i : ℕ) : ((x / 2 ^ i : ℕ) : F2) = if x.testBit i then 1 else 0 := by
  rw [← ZMod.natCast_mod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

/-- Residues modulo a large number can be converted to and from their binary digits. -/
private theorem pspace_binary {q : α → ℕ} [∀ a, NeZero (q a)] (hq : BTime e q) :
    @PSpace α e (fun a => ZMod (q a)) _ (fun _ => Binary.code _) _ := by
  let _ (a) := Binary.code (ZMod (q a))
  have length : PTime e fun a => Nat.clog 2 (q a) := BTime.clog (PTime.const 2).btime hq
  refine ⟨Listed.fin length, ?_, ?_⟩
  · have digit : PTime (ext e fun a => ZMod (q a) × Fin (Nat.clog 2 (q a))) fun p => p.2.1.val.testBit p.2.2 :=
      BTime.testBit PTree.self.snd.fst PTree.self.snd.snd
    exact (PTime.ite (.eq digit (.const true)) (.const (1 : F2)) (.const 0)).congr fun p => cast_div_two_pow p.2.1.val p.2.2.1
  · let e' (p : Σ a, ZMod (q a)) := Complexity.Tree.node (e p.1) (enc (bits p.2))
    have length : PTime e' fun p => Nat.clog 2 (q p.1) := length.pull _ PTree.self.fst
    obtain ⟨t, ht, eq⟩ : ∃ t : ∀ p : Σ a, ZMod (q a), Fin (Nat.clog 2 (q p.1)) → F2, PTime e' t ∧
        ∀ p i, t p i = if p.2.val.testBit i then 1 else 0 := ⟨fun p => bits p.2, PTree.self.snd, fun _ _ => cast_div_two_pow ..⟩
    have lt (p : Σ a, ZMod (q a)) := p.2.val_lt.trans_le (Nat.le_pow_clog one_lt_two _)
    refine BTime.of_testBit length lt (PTime.congr (f := fun p => decide (∃ h, t p.1 ⟨p.2, h⟩ = 1)) (by polytime) fun p => ?_)
    by_cases h : p.2 < Nat.clog 2 (q p.1.1)
    · simp [h, eq]
    · simp [h, Nat.testBit_lt_two_pow ((lt p.1).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))]

theorem pspace_givenField (hK : PTime e K) : PSpace e fun a => K a :=
  let _ (a) := Binary.code (ZMod (K a).q)
  have h := PSpace.arrow (.fin (ptime_fieldDegree hK)) (pspace_binary (btime_characteristic hK))
  ⟨h.idx, PTime.pull h.read (fun p : Σ a, K a × Idx (K a) => ⟨p.1, GivenField.coefficients p.2.1, p.2.2⟩)
      (ptree_ext.node ((ptime_toVector PTime.var.fst).pair PTime.var.snd)),
    PTree.congr (PTime.pull h.write (fun p : Σ a, K a => ⟨p.1, GivenField.coefficients p.2⟩) .self) fun p => (K p.1).enc_eq p.2⟩

/-- The description of a field is short. -/
theorem GivenField.exists_size_le : ∃ c : ℕ, ∀ K : GivenField, (enc K).size ≤ (Nat.log 2 (Nat.card K) + 2) ^ c := by
  let ℓ (K : GivenField) := Nat.log 2 (Nat.card K) + 2
  have hℓ : PBound (fun K => enc (ℓ K)) ℓ := PTime.pbound PTree.self
  have two (K : GivenField) := K.prime.out.two_le
  have digits (K : GivenField) : K.q < 2 ^ ℓ K :=
    ((Nat.le_self_pow K.natDegree_pos.ne' _).trans_eq K.card.symm).trans_lt (Nat.lt_pow_of_log_lt one_lt_two (by simp [ℓ]))
  have degree (K : GivenField) : K.modulus.natDegree + 1 ≤ ℓ K :=
    Nat.add_le_add (Nat.le_log_of_pow_le one_lt_two (K.card ▸ Nat.pow_le_pow_left (two K) _)) one_le_two
  obtain ⟨b, hb, small⟩ := (SmallIf.lt_two_pow hℓ).prod (.list hℓ (.lt_two_pow hℓ))
  refine PBound.exists_le_pow (n := ℓ) (hb.of_le fun K => small K (_, _) ⟨digits K, by simpa using degree K, ?_⟩) (by simp [ℓ])
  exact List.forall_mem_map.2 fun i _ => (ZMod.val_lt _).trans (digits K)

end WorstCaseEquivalence

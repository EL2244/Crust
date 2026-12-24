import DualBasisHypotheses
import AbstractFrontBackEnd
import FlatBackEnd
import PinClassesFromCoins

/-! The fields GF(2) ⊂ GF(2^32) ⊂ GF(2^128) and the back-end data (mkFD, mkKD) exist for every shape. -/
open Polynomial Finset Module
namespace SampledLists.BuiltInstances
open PinProtocolCounts Fold FlatHiding

theorem fields : ∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : Field K) (_ : Fintype K)
    (_ : Algebra (ZMod 2) F) (_ : Algebra (ZMod 2) K) (_ : Algebra F K) (_ : IsScalarTower (ZMod 2) F K),
    finrank (ZMod 2) F = 32 ∧ finrank F K = 4 :=
  ⟨GaloisField 2 32, FiniteField.Extension (GaloisField 2 32) 2 4, inferInstance, Fintype.ofFinite _,
    inferInstance, Fintype.ofFinite _, inferInstance, inferInstance, inferInstance, inferInstance,
    GaloisField.finrank 2 (by norm_num), FiniteField.finrank_extension _ _ _⟩

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]
  [Algebra F K] [IsScalarTower (ZMod 2) F K]

lemma ch2 (K : Type) [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

/-- any basis of L over F2, its trace dual, squaring -/
noncomputable def bitD (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K] {L U : Type} [Field L] [Finite L]
    [Algebra (ZMod 2) L] [Fintype U] [DecidableEq U] {l : ℕ} (e : Basis U (ZMod 2) L)
    (h : finrank (ZMod 2) L = 2 ^ l) : BitD (ZMod 2) L K U l :=
  have := ch2 K
  have : Module.Finite (ZMod 2) L := Module.Finite.of_finite
  { e := e
    es := (Algebra.traceForm (ZMod 2) L).dualBasis (traceForm_nondegenerate _ _) e
    dual := fun c c' => by
      rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]; simp [eq_comm]
    fr := frobeniusEquiv K 2
    hfr := fun a => by simp [frobenius_def]
    rk := h }

lemma u1_ex : ∃ u : K, Algebra.trace F K u = 1 :=
  have : Module.Finite F K := Module.Finite.of_finite
  Algebra.trace_surjective F K 1

open Classical in
/-- K less GF(2^64) -/
noncomputable def Aset (K : Type) [Field K] [Fintype K] : Finset K := univ.filter fun ζ => ζ ^ 2 ^ 64 ≠ ζ
open Classical in
/-- for mkKD: one bit of ζ + ζ^(2^64) is set -/
noncomputable def Zk (τ : K →+ ZMod 2) : Finset K := univ.filter fun ζ => τ (ζ + ζ ^ 2 ^ 64) = 1

variable (hF : finrank (ZMod 2) F = 32) (hK : finrank F K = 4)
include hF in
lemma cardF : Fintype.card F = 2 ^ 32 := by rw [Module.card_eq_pow_finrank (K := ZMod 2), hF, ZMod.card]
include hF hK
lemma cardK : Fintype.card K = 2 ^ 128 := by
  rw [Module.card_eq_pow_finrank (K := F), hK, cardF hF, ← pow_mul]
lemma rankK : finrank (ZMod 2) K = 2 ^ 7 := by
  rw [← Module.finrank_mul_finrank (ZMod 2) F K, hF, hK]; rfl
lemma A_gen {ζ : K} (h : ζ ∈ Aset K) : Gen F ζ 4 :=
  gen_four hK (by rw [cardF hF, ← pow_mul]; simpa only [Aset, mem_filter, mem_univ, true_and] using h)
lemma A_deg {ζ : K} (h : ζ ∈ Aset K) : 4 ≤ (minpoly F ζ).natDegree := by
  have : Module.Finite F K := Module.Finite.of_finite
  by_contra n
  exact (A_gen hF hK h _ (minpoly.ne_zero (.of_finite F _)) (by omega)).ne_zero (minpoly.aeval _ _)
lemma A_card : 2 ^ 128 - 2 ^ 64 ≤ (Aset K).card := by
  classical
  have a := card_filter_add_card_filter_not (s := (univ : Finset K)) fun ζ => ζ ^ 2 ^ 64 = ζ
  have h1 : 1 < 2 ^ 64 := by norm_num
  have b := roots_le (univ : Finset K) (FiniteField.X_pow_card_sub_X_ne_zero K h1)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq K h1] at b
  simp only [eval_sub, eval_pow, eval_X, sub_eq_zero] at b
  rw [card_univ, cardK hF hK] at a
  rw [← a, tsub_le_iff_left]
  exact add_le_add (by convert b) (by unfold Aset; convert le_rfl)
lemma et_ex : ∃ et : K, et ∈ Aset K := card_pos.1 (lt_of_lt_of_le (by norm_num) (A_card hF hK))
lemma Zk_ok : (∀ τ : K →+ ZMod 2, ∀ ζ ∈ Zk τ, Gen F ζ 4) ∧
    (∀ τ : K →+ ZMod 2, (Zk τ).Nonempty → (Zk τ).card = 2 ^ 127) ∧ ∃ τ : K →+ ZMod 2, (Zk τ).Nonempty := by
  classical
  have := ch2 K
  refine ⟨fun τ ζ h => A_gen hF hK (mem_filter.2 ⟨mem_univ _, fun e => ?_⟩), fun τ ⟨z, hz⟩ => ?_, ?_⟩
  · have := UniformProbability.mf h
    rw [e, CharTwo.add_self_eq_zero, map_zero] at this
    exact zero_ne_one this
  · have hz := UniformProbability.mf hz
    have a := card_filter_add_card_filter_not (s := (univ : Finset K)) fun ζ => τ (ζ + ζ ^ 2 ^ 64) = 1
    have : (univ.filter fun ζ : K => τ (ζ + ζ ^ 2 ^ 64) = 1).card =
        (univ.filter fun ζ : K => ¬ τ (ζ + ζ ^ 2 ^ 64) = 1).card :=
      card_equiv (Equiv.addRight z) fun ζ => by
        simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
        rw [add_pow_char_pow, add_add_add_comm, map_add τ (ζ + _), hz]
        generalize τ _ = t; revert t; decide
    rw [← this, card_univ, cardK hF hK] at a
    have : (Zk τ).card + (Zk τ).card = 2 ^ 128 := by unfold Zk; convert a
    omega
  · obtain ⟨z, hz⟩ := et_ex hF hK
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (x := z + z ^ 2 ^ 64) fun e =>
      UniformProbability.mf hz (CharTwo.add_eq_zero.1 e).symm
    refine ⟨f.toAddMonoidHom, z, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    change f _ = 1
    revert hf; generalize f _ = t; revert t; decide
omit hF hK

variable {R J Im Ω X S0 Qs : Type}
/-- T = s_m, X_c, X*_c -/
noncomputable def mkXP (m dB dh : ℕ) (ξ : Ω → J → K) (φ : Ω → J → R → K) (mid : X → Ω → (J → K) → Pt S0)
    (ck : X → S0 → Prop) (Zs : Finset K) (im : Im → R) (pos : Qs → Finset F) :
    XP F R J K Im Ω X S0 Unit Qs (2 ^ m) where
  T := sb F m
  hT := sb_blk m
  Xc c := Xn F m c
  hX := (spec_dual m).1
  Xs c := Xd F m c
  hS := (spec_dual m).2
  ξ := ξ
  φ := φ
  mid := mid
  Bh := 0
  dB := dB
  hB := by simp
  hp := 0
  dh := dh
  ck st s _ := ck st s
  Zs := Zs
  im := im
  pos := pos

/-- X_j for any j -/
noncomputable def XX (F : Type) [Field F] (j : ℕ) : F[X] := Xn F j j
lemma XX_deg (j : ℕ) : (XX F j).Monic ∧ (XX F j).natDegree = j := Xn_deg j j Nat.lt_two_pow_self
lemma XX_degree (j : ℕ) : (XX F j).degree = j := by
  rw [degree_eq_natDegree (XX_deg j).1.ne_zero, (XX_deg j).2]
def bitsOf {n : ℕ} (l : ℕ) (i : Fin n) (β : Fin l) : Bool := i.1.testBit β
lemma bitsOf_inj {n l : ℕ} (h : n ≤ 2 ^ l) : Function.Injective (bitsOf (n := n) l) := fun i j e =>
  Fin.ext (Nat.eq_of_testBit_eq fun β => by
    by_cases c : β < l
    · exact congrFun e ⟨β, c⟩
    · have := h.trans (Nat.pow_le_pow_right two_pos (not_lt.1 c))
      rw [Nat.testBit_lt_two_pow (i.2.trans_le this), Nat.testBit_lt_two_pow (j.2.trans_le this)])

/-- r ≤ 2^lr rows, k = 2^lc (m+1) -/
noncomputable def mkKD {U : Type} [Fintype U] [DecidableEq U] (e : Basis U (ZMod 2) F) {r lr lc m : ℕ}
    (hr : r ≤ 2 ^ lr) (P0 : XP F (Fin r) J K Im Ω X S0 Unit Qs (2 ^ lc))
    (Wt : S0 → Fin r → Fin (2 ^ lc) → Fin (m + 1) → U → K) (val : S0 → K) :
    KD (ZMod 2) F (Fin r) J K Im Ω X S0 Qs U (2 ^ lc) m 5 lr lc where
  P0 := P0
  B := bitD K e hF
  Yh j := XX F j
  hY j := XX_degree j
  ri := bitsOf lr
  hri := bitsOf_inj hr
  ci := bitsOf lc
  hci := bitsOf_inj le_rfl
  Wt := Wt
  val := val
  ε1 := 1 / Fintype.card K
  ε2 := 2 / Fintype.card K

lemma blkX {n : ℕ} (hn : 1 ≤ n) : Blk (XX F n) n := ⟨(XX_deg n).1, (XX_deg n).2, hn⟩
lemma dualX {n : ℕ} (hn : 1 ≤ n) : ∃ Xs : Fin n → F[X], (∀ c, (Xs c).natDegree < n) ∧
    DualB (blkX hn) (fun j => XX F j) Xs := by
  obtain ⟨Xs, h⟩ := dual_exists (blkX (F := F) hn) (Xc := fun j => XX F j) fun j => XX_degree j
  exact ⟨Xs, h⟩
include hF hK in
lemma br_ex {et : K} (h : et ∈ Aset K) (z : K) : ∃ f : F[X], aeval et f = z ∧ f.natDegree ≤ 3 := by
  have : Module.Finite F K := Module.Finite.of_finite
  obtain ⟨a, a1, a2⟩ := lift (hK ▸ A_gen hF hK h) z
  exact ⟨a, a2, by have := nat_le a1; omega⟩

/-- n = J ≥ 2, sg = X_J, be = (0, X_(4J-1), 1, X_4, 0, ..) on row rR -/
noncomputable def mkFD [DecidableEq R] {U : Type} [Fintype U] [DecidableEq U] (e : Basis U (ZMod 2) K)
    {et : K} (het : et ∈ Aset K) {b n : ℕ} (hn : 2 ≤ n) (P0 : XP F R J K (Fin 0) Ω X S0 Unit Qs b)
    (hB : P0.dB = 4 * n - 1) (rR : R) (yi : Fin 7 → R × Fin b × Fin n)
    (W : S0 → R × Fin b × Fin n → U → K) (pw : S0 → R × Fin b × Fin n → K) (val : S0 → K) :
    FD (ZMod 2) F R J K Ω X S0 Qs U b n 7 where
  P0 := P0
  B := bitD K e (rankK hF hK)
  sg := XX F n
  hsg := blkX (by omega)
  et := et
  Xj j := XX F j
  Xd := (dualX (F := F) (n := n) (by omega)).choose
  dual := (dualX (by omega)).choose_spec.2
  hXd := (dualX (by omega)).choose_spec.1
  br z := (br_ex hF hK het z).choose
  hbr z := (br_ex hF hK het z).choose_spec.1
  db := 3
  hdb z := (br_ex hF hK het z).choose_spec.2
  be i c := if i = rR then (if c.1 = 1 then XX F (4 * n - 1) else if c.1 = 2 then 1 else
    if c.1 = 3 then XX F 4 else 0) else 0
  hbe i c := by
    rw [hB]; split_ifs <;> simp [(XX_deg _).2]; omega
  hdB := by omega
  yi := yi
  W := W
  pw := pw
  val := val
  ε1 := 1 / Fintype.card K
end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.fields
#print axioms SampledLists.BuiltInstances.Zk_ok
#print axioms SampledLists.BuiltInstances.A_card
#print axioms SampledLists.BuiltInstances.mkKD
#print axioms SampledLists.BuiltInstances.mkFD

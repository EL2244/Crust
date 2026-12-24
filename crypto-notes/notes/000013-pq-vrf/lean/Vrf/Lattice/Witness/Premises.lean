import Vrf.Lattice.Statement
import Vrf.Lattice.Proof.Bytes.Main
/-! # Witnesses for the premises of Lemmas 3 and 4 and of Theorem 2 -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Vrf.Core

/-- For each φ, m and η, the premises of `DigitsMove` are met by some φ′ and m′ with any first masks. -/
def DigitsMet : Prop := ∀ (M : Masked) (n : ℕ) (φ : Blocks M.ℓ n) (m : Blocks (M.ℓ + 1) n) (η : Vec n) (e : Blocks M.ℓ n),
  ∃ (φ' : Blocks M.ℓ n) (m' : Blocks (M.ℓ + 1) n), (∀ d, m' d.castSucc = e d) ∧ m' (Fin.last _) = m (Fin.last _) + η ∧
    ∀ d i k, φ' d i k - m' d.castSucc i k ≡ φ d i k - m d.castSucc i k + M.message η d i k [ZMOD M.q]
/-- **The guard can hold, and is needed.** One layer modulo 101 = 10·10 + 1 with A = 1, s = 1, noise -1 and the move γ = 1 from c = 0. At
z = 55 the guard and the conclusion of `FanMoves` hold, and at z = 50 both fail. -/
def GuardNeeded : Prop := ∀ a ∈ [55, 50], let z : ℕ → Vec 1 := fun _ _ => .of fun _ => a
  let K : Layer 1 1 1 := .make 101 (fun _ _ _ => 1) (fanMessage 10 1 1 fun _ => 1) (fun _ _ => -1) 0
  (FanGuard 101 10 10 1 K (0 + 1) z ↔ a = 55) ∧
  (fanLayer 101 10 1 K (0 + 1) z 0 = fanLayer 101 10 1 K 0 z 0 + (fun _ => strided (1 * 1) 0 1 * 1) ↔ a = 55)
/-- One output has the density 2^-256, and so has each string under a uniform input of 32 bytes that serves all keys. -/
def Densities : Prop := (∀ y : Output, mass (unif Output) {y} = 1 / 2 ^ 256) ∧ ∀ m : ℕ,
  let χ : PMF (Fin m → Input) := (unif Output).map fun u _ => ⟨List.ofFn u, by simp⟩
  ∀ x, mass χ {y | ∃ i, y i = x} ≤ 1 / 2 ^ 256
def PremisesClaim : Prop := DigitsMet ∧ GuardNeeded ∧ Densities

theorem digitsMet : DigitsMet := fun M n φ m η e =>
  ⟨fun d => e d + (φ d - m d.castSucc + M.message η d), Fin.snoc (α := fun _ => Vec n) e (m (Fin.last _) + η), by simp, by simp,
    fun d i k => by simp [Int.ModEq]⟩
theorem guardNeeded : GuardNeeded := by
  intro a ha z K
  have t (k : Fin 256) : K.t 0 0 k = if k = 0 then 9 else 0 := by
    simp only [K, Layer.make, fanMessage, Mat.app, coef_apply, Digest.Poly.sub_apply, Digest.Poly.add_apply, part_apply, Nat.mod_one]
    simp [Digest.Poly.one_apply]; split <;> rfl
  have ph (c : R) (k) : fanPhase 101 1 K c z 0 0 0 k = ((c * K.t 0 0) k + a) % 101 := by
    simp [fanPhase_apply, Layer.phase, Mat.app, K, Layer.make, z]
  have la (c : R) (k) : fanLayer 101 10 1 K c z 0 0 k = ((c * K.t 0 0) k + a) % 101 / 10 := by
    rw [fanLayer_apply K c z (by norm_num) 0 0 k 0 (by simp [Nat.mod_one])]; simp [ph]
  simp only [FanGuard, Nat.lt_one_iff, forall_eq, Fin.forall_fin_one, mul_one, ph, la, funext_iff, Digest.Poly.ext_iff, Pi.add_apply,
    Digest.Poly.add_apply, zero_add, one_mul, zero_mul, t, strided_one, Digest.Poly.one_apply, Digest.Poly.zero_apply, Keeps]
  rcases List.mem_pair.1 ha with rfl | rfl <;> decide +kernel
theorem densities : Densities := by
  have one (y : Output) : mass (unif Output) {y} = 1 / 2 ^ 256 := by
    simp [mass]; norm_num
  refine ⟨one, fun m x => ?_⟩
  by_cases h : ∃ u : Output, List.ofFn u = x.1
  · obtain ⟨u, hu⟩ := h
    rw [← one u, mass, mass, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) (MeasureTheory.measure_mono ?_)
    · rw [PMF.toOuterMeasure_apply_singleton]; exact PMF.coe_le_one _ _
    · rintro v ⟨_, e⟩
      exact List.ofFn_injective ((congrArg Subtype.val e).trans hu.symm)
  · rw [mass, PMF.toOuterMeasure_map_apply, Set.eq_empty_of_forall_notMem (s := _ ⁻¹' _)]
    · simp
    · exact fun v ⟨_, e⟩ => h ⟨v, congrArg Subtype.val e⟩
theorem premisesClaim : PremisesClaim := ⟨digitsMet, guardNeeded, densities⟩
end Vrf.Lattice.Witness

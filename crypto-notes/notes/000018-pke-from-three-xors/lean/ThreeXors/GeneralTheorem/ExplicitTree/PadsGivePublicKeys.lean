import ThreeXors.Background.Translation.ShallowFunctionsAndParities
import ThreeXors.GeneralTheorem.ExplicitTree.CompressionAndGenerator
import ThreeXors.GeneralTheorem.ExplicitTree.CycleOfConstants
import ThreeXors.GeneralTheorem.ExplicitTree.EncryptionAlongIndices
import ThreeXors.GeneralTheorem.ExplicitTree.EquivalenceOfPads
import ThreeXors.GeneralTheorem.ExplicitTree.FittingTheTree
import ThreeXors.GeneralTheorem.ExplicitTree.GrowingSettings
import ThreeXors.GeneralTheorem.ExplicitTree.PadsFromLookups
import ThreeXors.GeneralTheorem.ExplicitTree.PadsFromTwoParts
import ThreeXors.GeneralTheorem.ExplicitTree.SchemesForAllSettings
import ThreeXors.GeneralTheorem.ExplicitTree.SecurityAtOneScale
import ThreeXors.GeneralTheorem.ExplicitTree.SufficientConditionsForPads
import ThreeXors.GeneralTheorem.ExplicitTree.ObfuscationByMachines
import ThreeXors.GeneralTheorem.ExplicitTree.PadsFromDecomposition
import ThreeXors.GeneralTheorem.ExplicitTree.PolynomialAndSubexponentialHardness

/-! # The general construction, in the working definitions

Theorem 29.11 (`construction`) and Proposition 29.12 (`forFixedSetting_of_schemes`) are carried over to their statements
with machines and lists. -/

open scoped Classical

noncomputable section
namespace Pke.GeneralProof
open Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-- The hypothesis H(z; L), as the working definitions state it, implies the form that the proofs use. -/
theorem hypIn (Pa : PadsIff) (Sh : ShallowWeakPrfTranslates) {κ W j z L : ℕ} (hz : 0 < z)
    (h : Generic.Hypothesis κ W j z L) : HypI κ W j z L :=
  ⟨((Pa _ _ _ _ _ _ (Nat.two_pow_pos j) hz).1 h.1).mono le_rfl (le_of_eq (by simp [Generic.inv, lv])), Sh _ _ _ _ h.2.1,
    fun g => h.2.2 (ThreeXors.Bridge.hintSolved g)⟩

/-- The exponents e_r of the tree are at least 6. In particular E is positive. -/
theorem six_le (κ : ℕ) : ∀ r, 6 ≤ Generic.exponent κ r
  | 0 => le_rfl
  | _ + 1 => le_trans (by decide) (Nat.le_add_left 8 _)

/-- **Theorem 29.11.** Pad the families and run them on machines. A larger constant a pays for the padding. -/
theorem construction (Ou : FamiliesRunOnMachines) (Pa : PadsIff) (Sh : ShallowWeakPrfTranslates) {c₀ a : ℕ}
    (h : GeneralSchemes c₀ a) : Generic.Construction Sig.ka c₀ := by
  have c0 : 256 ≤ c₀ := h.1.2.1
  have Up (j : ℕ) : 2 ^ j ≤ U j :=
    Nat.le_self_pow (by have := six_le Sig.ka (Generic.segments Sig.ka); unfold Generic.E; omega) _
  -- The numbers W, j and m are at most 2^n₁, so the families run on machines.
  obtain ⟨a₀, b, obj⟩ :=
      Ou _ (Ok c₀) args top (fun i => i.2.2) (fun i β => Both i (a * (β + top i))) 3 (fun ⟨W, j, m⟩ ⟨s, hm⟩ => by
    replace hm : c₀ ≤ m := hm
    have p := Nat.two_pow_pos j
    have u := Up j
    have u2 : U j ≤ U j ^ 2 := Nat.le_self_pow two_ne_zero _
    have t₁ : U j ^ 2 ≤ U j ^ 2 * m := Nat.le_mul_of_pos_right _ (by omega)
    have t₂ : m ≤ U j ^ 2 * m := Nat.le_mul_of_pos_left _ (by omega)
    have t₃ := (U j ^ 2 * m).lt_two_pow_self
    have t₄ := j.lt_two_pow_self
    have t₅ : W + 12 ≤ 2 ^ j := le_trans ((Nat.le_self_pow two_ne_zero _).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos four_pos (Nat.pow_pos (by omega))))) s.2.2.2
    refine ⟨show 0 < U j ^ 2 * m by omega, t₂, rfl, fun x hx => ?_⟩
    show x ≤ 2 ^ (U j ^ 2 * m)
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega) h.2.1 h.2.2
  -- The constant a (b + 1) pays for the loss b n₁ in the level.
  refine ⟨a₀, a * (b + 1), objects_mono obj fun ⟨W, j, m⟩ β ⟨_, hm⟩ hyp => ?_⟩
  replace hm : c₀ ≤ m := hm
  have le : a * (β + b * top (W, j, m) + top (W, j, m)) ≤ a * (b + 1) * (β + U j ^ 2 * m) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    show β + b * (U j ^ 2 * m) + U j ^ 2 * m ≤ _
    rw [add_mul, mul_add, one_mul]
    omega
  exact ⟨(hypIn Pa Sh (show 0 < m by omega) (hyp m (by simp))).mono le,
    (hypIn Pa Sh (Nat.mul_pos ((Nat.two_pow_pos j).trans_le (Up j)) (show 0 < m by omega)) (hyp _ (by simp))).mono le⟩

/-- **Proposition 29.12,** with its hypothesis as the working definitions state it. -/
theorem forFixedSetting_of_schemes (Le : FixedSettingGivesConclusions) (Pa : PadsIff) (Sh : ShallowWeakPrfTranslates)
    {c₀ a : ℕ} (h : GeneralSchemes c₀ a) : Generic.ForFixedSetting Sig.ka c₀ := fun W j s =>
  ⟨fun T => (Le c₀ a h W j s).1 fun q =>
      let ⟨N, T⟩ := T q
      ⟨N + 1, fun z hz => hypIn Pa Sh (by omega) (T z (by omega))⟩,
    fun r hr ⟨N, T⟩ => (Le c₀ a h W j s).2 r hr ⟨N + 1, fun z hz => hypIn Pa Sh (by omega) (T z (by omega))⟩⟩

end Pke.GeneralProof

open Pke.GeneralProof in
/-- The steps up to the polynomial-time families, joined for the use of other papers. -/
theorem Pke.GeneralProof.eng : GeneralSchemesExist := engSt (pairSt (scaleSt fitSt tabsSt gensSt lawsSt))

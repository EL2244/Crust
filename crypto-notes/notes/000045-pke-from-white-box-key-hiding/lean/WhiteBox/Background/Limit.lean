import Shared.Complexity.PolyTime.Bridge
import Shared.Cryptography.Asymptotics
import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-!
# From random oracles to one oracle

Suppose that countably many quantities are each negligible on average over the oracle. Then they are all negligible for one
fixed oracle. The paper uses Markov's inequality and the Borel–Cantelli lemma. We need no infinite probability space. Any
finitely many of the bounds are met by some outcome of an oracle that is random at finitely many points, and since the
oracles form a compact space, one oracle meets them all.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Shared

variable {Ω Q R I α β : Type} [TopologicalSpace Ω]

/-- The finitely many elements whose codes have length at most `N`. -/
def upToLength (Q : Type) [Coded Q] (N : ℕ) : Finset Q :=
  ((List.finite_length_le Bool N).preimage encode_injective.injOn).toFinset

@[simp] theorem mem_upToLength [Coded Q] {N : ℕ} {q : Q} : q ∈ upToLength Q N ↔ codeLength q ≤ N := Set.Finite.mem_toFinset _

/-! ## What depends on finitely many answers is locally constant -/

section
variable {O : Ω → Q → R} {μ : Ω → Law α}

theorem _root_.DependsOn.isLocallyConstant {F : (Q → R) → α} {s : Set Q} (h : DependsOn F s) (finite : s.Finite)
    (hO : ∀ q, IsLocallyConstant (O · q)) : IsLocallyConstant fun ω => F (O ω) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun ω =>
    (finite.eventually_all.2 fun q _ => (hO q).eventually_eq ω).mono fun _ same => h same

/-- A locally constant value may choose which locally constant function comes next. -/
theorem _root_.IsLocallyConstant.select {f : Ω → α} (hf : IsLocallyConstant f) (g : α → Ω → β)
    (hg : ∀ a, IsLocallyConstant (g a)) : IsLocallyConstant fun ω => g (f ω) ω :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun ω => by
    filter_upwards [hf.eventually_eq ω, (hg (f ω)).eventually_eq ω] with ω' first second
    rw [first, second]

theorem isLocallyConstant_run (A : QueryAlg Q R α) (hO : ∀ q, IsLocallyConstant (O · q)) :
    IsLocallyConstant fun ω => A.run (O ω) := by
  induction A with
  | ret a => exact .const a
  | ask q k ih => exact (hO q).select (fun r ω => (k r).run (O ω)) ih

theorem isLocallyConstant_map (ν : Law Q) (hO : ∀ q, IsLocallyConstant (O · q)) : IsLocallyConstant fun ω => ν.map (O ω) :=
  DependsOn.isLocallyConstant (fun _ _ => ν.map_congr_support) ν.support.finite_toSet hO

theorem isLocallyConstant_ex {φ : Ω → α → ℝ} (hμ : IsLocallyConstant μ) (hφ : ∀ a, IsLocallyConstant (φ · a)) :
    IsLocallyConstant fun ω => (μ ω).ex (φ ω) :=
  hμ.select (fun ν ω => ν.ex (φ ω)) fun ν =>
    DependsOn.isLocallyConstant (fun _ _ => ν.ex_congr_support) ν.support.finite_toSet hφ

open Classical in
theorem isLocallyConstant_pr {E : Ω → α → Prop} (hμ : IsLocallyConstant μ) (hE : ∀ a, IsLocallyConstant (E · a)) :
    IsLocallyConstant fun ω => (μ ω).pr (E ω) :=
  isLocallyConstant_ex hμ fun a => (hE a).comp fun holds => if holds then (1 : ℝ) else 0

end

/-! ## One outcome for all quantities -/

variable [CompactSpace Ω] (μ : ℕ → Law Ω)

/-- If the means of some nonnegative variables have a finite sum, then at some point no variable exceeds that sum. -/
theorem exists_forall_le_tsum (φ : I → Ω → ℝ) {w : I → ℝ} (summable : Summable w) (continuous : ∀ i, Continuous (φ i))
    (nonneg : ∀ i ω, 0 ≤ φ i ω) (mean : ∀ i, ∀ᶠ N in atTop, (μ N).ex (φ i) ≤ w i) : ∃ ω, ∀ i, φ i ω ≤ ∑' j, w j := by
  refine Set.nonempty_iInter.1 <| CompactSpace.iInter_nonempty (t := fun i => {ω | φ i ω ≤ ∑' j, w j})
    (fun i => isClosed_le (continuous i) continuous_const) fun s => ?_
  obtain ⟨N, means⟩ := (s.eventually_all.2 fun i _ => mean i).exists
  obtain ⟨ω, typical⟩ := (μ N).exists_le_ex fun ω => ∑ j ∈ s, φ j ω
  refine ⟨ω, Set.mem_iInter₂.2 fun i hi => ?_⟩
  calc φ i ω ≤ ∑ j ∈ s, φ j ω := Finset.single_le_sum (fun j _ => nonneg j ω) hi
    _ ≤ ∑ j ∈ s, w j := typical.trans ((Law.ex_sum ..).trans_le (Finset.sum_le_sum means))
    _ ≤ ∑' j, w j := summable.sum_le_tsum s fun j _ => (mean j).exists.elim fun _ => (Law.ex_nonneg _ _ (nonneg j)).trans

/-- **One oracle is good for all.** Each quantity `φ i t` is continuous, and is negligible on average over `μ N` once `N` is
large enough. -/
theorem exists_forall_negligible [Countable I] (φ : I → ℕ → Ω → ℝ) (continuous : ∀ i t, Continuous (φ i t))
    (small : ∀ i, ∃ ε, Negligible ε ∧ ∀ t, ∀ᶠ N in atTop, ((μ N).ex fun ω => |φ i t ω|) ≤ ε t) :
    ∃ ω, ∀ i, Negligible fun t => φ i t ω := by
  replace small (i : I) : ∃ ε, Negligible ε ∧ ∀ t, 0 < ε t ∧ ∀ᶠ N in atTop, ((μ N).ex fun ω => |φ i t ω|) ≤ ε t := by
    obtain ⟨ε, negligible, mean⟩ := small i
    refine ⟨_, negligible.add .inv_two_pow, fun t => ?_⟩
    have : 0 ≤ ε t := (mean t).exists.elim fun _ => (Law.ex_nonneg _ _ fun _ => abs_nonneg _).trans
    exact ⟨by positivity, (mean t).mono fun _ le => le_add_of_le_of_nonneg le (by positivity)⟩
  choose ε negligible pos mean using small
  -- We allow each quantity to exceed its bound by a factor that is polynomial in `t`, and whose inverses have a finite sum.
  cases nonempty_encodable I
  let slack (i : I) (t : ℕ) : ℕ := 2 ^ Encodable.encode i * (t + 1) ^ 2
  have room (i : I) (t : ℕ) : 0 < slack i t * ε i t := mul_pos (by positivity) (pos i t)
  have summable : Summable fun x : I × ℕ => (slack x.1 x.2 : ℝ)⁻¹ :=
    (summable_geometric_two_encode.mul_of_nonneg ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two))
      (fun _ => by positivity) fun _ => by positivity).congr fun x => by simp [slack, mul_comm]
  let ratio (x : I × ℕ) (ω : Ω) : ℝ := |φ x.1 x.2 ω| / (slack x.1 x.2 * ε x.1 x.2)
  obtain ⟨ω, bounded⟩ := exists_forall_le_tsum μ ratio summable (fun x => (continuous x.1 x.2).abs.div_const _)
    (fun x _ => div_nonneg (abs_nonneg _) (room x.1 x.2).le) fun x => (mean x.1 x.2).mono fun N le => by
      rwa [Law.ex_div_const, div_le_iff₀ (room ..), inv_mul_cancel_left₀ (by positivity)]
  exact ⟨ω, fun i => .of_le (((negligible i).poly_mul (m := slack i) (by unfold slack; fun_prop)).const_mul _)
    (.of_forall fun t => (div_le_iff₀ (room i t)).1 (bounded (i, t)))⟩

end WhiteBox

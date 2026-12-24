import Shared.Complexity.PolyTime
import Shared.Cryptography.UniformAdvice
import Shared.LinearAlgebra.Logb
import WhiteBox.Background.Settings

/-!
# Indistinguishability without advice

The usual rules, for adversaries of any power. In the hybrid argument the reduction picks its position at random.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter Finset Shared

/-! ## A random number from fair coins -/

/-- A number below `n` takes `Nat.clog 2 n` coins, and these have only polynomially many outcomes. -/
@[ptime] theorem pbound_two_pow_clog {α : Type} {e : α → Tree} {n : α → ℕ} (h : PTime e n) :
    PBound e fun a => 2 ^ Nat.clog 2 (n a) :=
  ((PBound.const 2).mul (h.pbound.add (.const 1))).of_le fun a =>
    le_trans (by gcongr <;> simp) (Nat.pow_clog_lt_mul one_lt_two (n a).succ_pos).le

theorem ex_unif_num (k : ℕ) (φ : ℕ → ℝ) : ((unif (Str k)).ex fun r => φ (num r)) = (∑ i ∈ range (2 ^ k), φ i) / 2 ^ k := by
  rw [← ex_unif_equiv (binEquiv k), ex_unif, ← Fin.sum_univ_eq_sum_range, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact congrArg (· / _) (sum_congr rfl fun i _ => congrArg φ (num_bin i.2))

/-- A polynomial multiple of a negligible function is negligible, and so is any nonnegative function below it. -/
theorem negligible_of_le_mul {ε δ : ℕ → ℝ} (m : ℕ → ℕ) (h : Negligible ε) (nonneg : ∀ t, 0 ≤ δ t) (le : ∀ t, δ t ≤ m t * ε t)
    (hm : PTime enc m := by ptime) : Negligible δ :=
  (h.poly_mul (polyBounded_of_pbound hm.pbound)).of_le (.of_forall fun t => (abs_of_nonneg (nonneg t)).trans_le (le t))

/-! ## Hybrids -/

section
variable {X : Type} (μ ν : Law X) (m : ℕ)

/-- The first `i` samples are from `μ` and the others from `ν`. -/
def hybrid (i : ℕ) : Law (Fin m → X) := Law.pi fun j => if j.val < i then μ else ν

/-- The same, with `x` in place `i`. -/
def hybridAround (i : ℕ) (x : X) : Law (Fin m → X) := (hybrid μ ν m i).map fun y j => if j.val = i then x else y j

theorem bind_hybridAround (i : ℕ) (ρ : Law X) :
    ρ.bind (hybridAround μ ν m i) = Law.pi fun j => if j.val = i then ρ else if j.val < i then μ else ν := by
  by_cases inside : i < m
  · have update {Z : Type} (y : Fin m → Z) (z : Z) :
        (fun j => if j.val = i then z else y j) = Function.update y ⟨i, inside⟩ z :=
      funext fun j => by simp [Function.update_apply, Fin.ext_iff]
    rw [update, Law.pi_update]
    exact (ρ.bind_comm (hybrid μ ν m i) fun x y => .pure fun j : Fin m => if j.val = i then x else y j).trans
      ((hybrid μ ν m i).bind_congr fun y => ρ.map_congr (update y))
  · have never (j : Fin m) : j.val ≠ i := by omega
    unfold hybridAround
    simp [never, hybrid]

/-- A test for `m` samples gives a test for one. -/
theorem advantage_iid (D : (Fin m → X) → Law F2) :
    advantage D (μ.iid (Fin m)) (ν.iid (Fin m)) = 2 ^ Nat.clog 2 m *
      advantage (fun x => (unif (Str (Nat.clog 2 m))).bind fun r => (hybridAround μ ν m (num r) x).bind D) μ ν := by
  let accept (i : ℕ) : ℝ := ((hybrid μ ν m i).bind D).pr (· = 1)
  have step (i : ℕ) : signedAdvantage (fun x => (hybridAround μ ν m i x).bind D) μ ν = accept (i + 1) - accept i := by
    rw [signedAdvantage, ← Law.bind_bind, ← Law.bind_bind, bind_hybridAround, bind_hybridAround]
    simp only [accept, hybrid]
    congr 4 <;> funext j <;> split_ifs <;> first | rfl | omega
  have last : hybrid μ ν m (2 ^ Nat.clog 2 m) = μ.iid (Fin m) :=
    congrArg Law.pi (funext fun j => ite_eq_left (j.2.trans_le (Nat.le_pow_clog one_lt_two m)))
  change _ = _ * |signedAdvantage _ μ ν|
  simp only [signedAdvantage_bind, step]
  rw [ex_unif_num _ fun i => accept (i + 1) - accept i, sum_range_sub accept, abs_div,
    abs_of_pos (a := 2 ^ _) (by positivity), mul_div_cancel₀ _ (by positivity)]
  simp only [accept, last]
  rfl

end

/-! ## Ensembles -/

variable {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Y t)] {π : Power}

/-- No test with the power `π` tells `μ` from `ν`. -/
def LooksLike (π : Power) (μ ν : ∀ t, Law (X t)) : Prop :=
  ∀ D : ∀ t, X t → Law F2, Sample (ext enc X) (fun x => D x.1 x.2) π → Negligible fun t => advantage (D t) (μ t) (ν t)

theorem Setting.indistinguishable_iff [∀ t, Bits (X t)] [∀ t, Coded (Idx (X t))] {s : Setting} {μ ν : ∀ t, Law (X t)}
    (hX : PSpace enc X := by ptime) (short : Bounded enc X := by ptime) :
    s.Indistinguishable μ ν ↔ LooksLike s.hostile μ ν :=
  forall_congr' fun _ => imp_congr_left (adversary_iff hX (.const F2) short)

section
variable [∀ t, Bits (X t)] [∀ t, Coded (Idx (X t))] {s : Setting} {μ ν : ∀ t, Law (X t)}

theorem LooksLike.indistinguishable (h : LooksLike s.hostile μ ν) (hX : PSpace enc X := by ptime)
    (short : Bounded enc X := by ptime) : s.Indistinguishable μ ν := (Setting.indistinguishable_iff hX short).2 h

theorem Setting.Indistinguishable.looksLike (h : s.Indistinguishable μ ν) (hX : PSpace enc X := by ptime)
    (short : Bounded enc X := by ptime) : LooksLike s.hostile μ ν := (Setting.indistinguishable_iff hX short).1 h

end

theorem abs_advantage_le {X : Type} (D : X → Law F2) (μ ν : Law X) : |advantage D μ ν| ≤ statDist μ ν :=
  (abs_abs _).trans_le ((close_statDist μ ν).bind_left D _)

theorem Setting.indistinguishable_of_statDist [∀ t, Bits (X t)] {s : Setting} {μ ν : ∀ t, Law (X t)}
    (h : Negligible fun t => statDist (μ t) (ν t)) : s.Indistinguishable μ ν :=
  fun _ _ => h.of_le (.of_forall fun _ => abs_advantage_le ..)

namespace LooksLike
variable {μ ν ρ μ' ν' : ∀ t, Law (X t)}

theorem of_statDist (h : Negligible fun t => statDist (μ t) (ν t)) : LooksLike π μ ν :=
  fun _ _ => h.of_le (.of_forall fun _ => abs_advantage_le ..)

theorem refl (μ : ∀ t, Law (X t)) : LooksLike π μ μ := of_statDist (by simpa using Negligible.zero)

theorem congr (h : LooksLike π μ ν) (left : ∀ t, μ' t = μ t) (right : ∀ t, ν' t = ν t) : LooksLike π μ' ν' := by
  rwa [funext left, funext right]

theorem symm (h : LooksLike π μ ν) : LooksLike π ν μ := fun D hD => by simpa only [advantage, abs_sub_comm] using h D hD

theorem trans (h : LooksLike π μ ν) (h' : LooksLike π ν ρ) : LooksLike π μ ρ := fun D hD =>
  ((h D hD).add (h' D hD)).of_le (.of_forall fun _ => (abs_abs _).trans_le (abs_sub_le ..))

theorem bind (h : LooksLike π μ ν) (f : ∀ t, X t → Law (Y t))
    (hf : Sample (ext enc X) (fun x => f x.1 x.2) π := by relative) :
    LooksLike π (fun t => (μ t).bind (f t)) fun t => (ν t).bind (f t) :=
  fun D hD => h (fun t x => (f t x).bind (D t)) (by relative)

theorem map (h : LooksLike π μ ν) (f : ∀ t, X t → Y t) (hf : Time (ext enc X) (fun x => f x.1 x.2) π := by relative) :
    LooksLike π (fun t => (μ t).map (f t)) fun t => (ν t).map (f t) := h.bind (fun t x => .pure (f t x)) (.pure hf)

/-- **The hybrid argument.** -/
theorem iid (h : LooksLike π μ ν) (m : ℕ → ℕ) (hm : PTime enc m := by ptime) (hμ : Sample enc μ π := by relative)
    (hν : Sample enc ν π := by relative) : LooksLike π (fun t => (μ t).iid (Fin (m t))) fun t => (ν t).iid (Fin (m t)) := by
  intro D hD
  refine negligible_of_le_mul (fun t => 2 ^ Nat.clog 2 (m t))
    (h (fun t x => (unif (Str (Nat.clog 2 (m t)))).bind fun r => (hybridAround (μ t) (ν t) (m t) (num r) x).bind (D t)) ?_)
    (fun _ => abs_nonneg _) fun t => by rw [advantage_iid]; push_cast; rfl
  unfold hybridAround hybrid
  relative

end LooksLike

/-- The bit looks uniform, given what comes with it. -/
def HiddenBit (π : Power) (μ : ∀ t, Law (X t × F2)) : Prop := LooksLike π μ fun t => ((μ t).map Prod.fst).prod (unif F2)

namespace HiddenBit
variable {μ ν : ∀ t, Law (X t × F2)}

theorem congr (h : HiddenBit π μ) (same : ∀ t, ν t = μ t) : HiddenBit π ν := by rwa [funext same]

theorem map (h : HiddenBit π μ) (f : ∀ t, X t → Y t) (hf : Time (ext enc X) (fun x => f x.1 x.2) π := by relative) :
    HiddenBit π fun t => (μ t).map fun x => (f t x.1, x.2) := LooksLike.map h fun t x => (f t x.1, x.2)

theorem of_looksLike (h : HiddenBit π ν) (alike : LooksLike π μ ν) : HiddenBit π μ :=
  alike.trans (LooksLike.trans h (alike.symm.bind fun _ x => (unif F2).map fun u => (x.1, u)))

/-- A hidden bit is a one-time pad. -/
theorem pad (h : HiddenBit π μ) (b : F2) :
    LooksLike π (fun t => (μ t).map fun x => (x.1, x.2 + b)) fun t => ((μ t).map Prod.fst).prod (unif F2) :=
  (LooksLike.map h fun _ x => (x.1, x.2 + b)).congr (fun _ => rfl) fun t =>
    (μ t).bind_congr fun x => (law_comp (law_add_right b) fun u => (x.1, u)).symm

end HiddenBit

/-- Every algorithm with the power `π` fails to find `y` from `x` with probability at least `1 / q`. -/
def Hard (π : Power) (q : ℕ → ℕ) (μ : ∀ t, Law (X t × Y t)) : Prop :=
  ∀ A : ∀ t, X t → Law (Y t), Sample (ext enc X) (fun x => A x.1 x.2) π → ∀ᶠ t in atTop, success (A t) (μ t) ≤ 1 - 1 / q t

theorem Hard.of_looksLike {q : ℕ → ℕ} {μ ν : ∀ t, Law (X t × Y t)} (hard : Hard π q ν) (hq : PTime enc q)
    (pos : ∀ t, 0 < q t) (alike : LooksLike π μ ν) : ∃ d : ℕ, Hard π (· ^ d) μ := by
  classical
  obtain ⟨d, below⟩ := polyBounded_iff_eventually.1 ((polyBounded_of_pbound hq.pbound).mul (.const 2))
  refine ⟨d, fun A hA => ?_⟩
  have tested := alike (fun t z => (A t z.1).map fun y => if y = z.2 then 1 else 0) (by relative)
  filter_upwards [hard A hA, tested.abs_le_inv_pow d, below] with t bounded near below
  replace near : |success (A t) (μ t) - success (A t) (ν t)| ≤ 1 / (t ^ d : ℕ) := by simpa [advantage, success] using near
  have half := one_div_natCast_le (Nat.mul_pos (pos t) two_pos) below
  rw [Nat.cast_mul, ← div_div, Nat.cast_ofNat] at half
  linarith [(abs_le.1 near).2]

end WhiteBox

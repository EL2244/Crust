import AverageThreeSum.Cost.Exponents
import MerklePuzzles.Models.Realized

/-!
# Changing the scale of a model

The companion note 000076 measures costs in powers of a *scale*, which its programs are given together with `N`. If the scale
is about `N ^ K`, then multiplying all exponents by `K` gives a model whose costs are powers of `N`, and which still
knows the old scale. We use this to hand a program one precomputed number.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

/-- The scale is `N ^ (K + o(1))`. -/
structure ScaleIsPower [Scale] (K : ℝ) : Prop where
  pos : 0 < K
  grows_iff {f : ℕ → ℕ} {a : ℝ} : Grows f (a / K) ↔ @Grows .polynomial f a

/-- The scale `N ^ K + P N`, from which `P N` can be read off. -/
abbrev scaleCarrying (P : ℕ → ℕ) (K : ℕ) [NeZero K] : Scale :=
  ⟨fun N => N ^ K + P N, fun N => (Nat.le_self_pow (NeZero.ne K) N).trans (Nat.le_add_right ..)⟩

theorem scaleIsPower_carrying {P : ℕ → ℕ} {K : ℕ} [NeZero K] (small : @Grows .polynomial P K) :
    @ScaleIsPower (scaleCarrying P K) K := by
  let _ := Scale.polynomial
  have pos : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  have upper : Grows (fun N => N ^ K + P N) K := have := Grows.length; .infer
  refine @ScaleIsPower.mk (scaleCarrying P K) K pos fun {f a} => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨nonneg, le⟩ := h
    refine ⟨by rwa [le_div_iff₀ pos, zero_mul] at nonneg, fun b lt => ?_⟩
    obtain ⟨c, above, below⟩ := exists_between (div_lt_div_of_pos_right lt pos)
    filter_upwards [le c above, eventually_rpow_le upper (nonneg.trans above.le) ((lt_div_iff₀' pos).1 below)]
      with N using le_trans
  · refine @Grows.mk (scaleCarrying P K) _ _ (div_nonneg h.nonneg pos.le) fun b lt => ?_
    filter_upwards [h.le (K * b) ((div_lt_iff₀' pos).1 lt)] with N le
    rw [Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, ← Nat.cast_pow] at le
    exact le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.le_add_right (N ^ K) (P N)))
      ((div_nonneg h.nonneg pos.le).trans lt.le))

namespace ScaleIsPower
variable [Scale] {K a : ℝ} {m : ℕ → ℕ} (h : ScaleIsPower K)
include h

theorem exists_le_pow (poly : Poly m) : ∃ k, ∀ᶠ N in atTop, m N ≤ N ^ k := by
  obtain ⟨a, grows⟩ := poly
  obtain ⟨-, le⟩ := h.grows_iff.1 (grows.mono (mul_div_cancel_right₀ a h.pos.ne').ge)
  obtain ⟨k, lt⟩ := exists_nat_gt (a * K)
  exact ⟨k, (le k lt).mono fun N (le : _ ≤ (N : ℝ) ^ (k : ℝ)) => by rw [Real.rpow_natCast] at le; exact_mod_cast le⟩

variable [Model]

/-- The same model, with its costs written as powers of `N`. -/
abbrev model : @Model .polynomial :=
  have free {F : Routine} : Runs (0 / K) F ↔ Runs 0 F := by rw [zero_div]
  @Model.mk .polynomial (fun a => Runs (a / K))
    (mono := fun runs le => Model.mono runs (div_le_div_of_nonneg_right le h.pos.le))
    (comp := Model.comp)
    (const := fun c => free.2 (Model.const c))
    (length := free.2 Model.length)
    (scale := free.2 Model.length)
    (logScale := free.2 ((Param.log (m := fun N => N) (k := fun _ => 2) fun _ => le_rfl).runs.op .add (Model.const 1)))
    (zip := fun op _ _ _ => Model.zip op)
    (copy := fun known grows => Model.copy (free.1 known) (h.grows_iff.2 grows))
    (indices := fun known grows => Model.indices (free.1 known) (h.grows_iff.2 grows))
    (join := fun known grows => Model.join (free.1 known) (h.grows_iff.2 grows))
    (batch := fun known grows runs =>
      Model.mono (Model.batch (free.1 known) (h.grows_iff.2 grows) runs) (add_div ..).ge)
    (iterate := fun known few start next ⟨_, short⟩ =>
      Model.iterate (free.1 known) ((h.grows_iff.2 few).mono (zero_div K).le) start next (h.grows_iff.2 short).poly)

theorem knownLength_iff : @KnownLength .polynomial h.model m a ↔ KnownLength m (a / K) := by
  constructor <;> rintro ⟨runs, grows⟩
  · exact ⟨Model.mono (a := 0 / K) runs (zero_div K).le, h.grows_iff.2 grows⟩
  · exact @KnownLength.mk .polynomial h.model m a (Model.mono runs (zero_div K).ge) (h.grows_iff.1 grows)

theorem param_iff : @Param .polynomial h.model m ↔ Param m := by
  constructor <;> rintro ⟨runs, a, grows⟩
  · exact ⟨Model.mono (a := 0 / K) runs (zero_div K).le, _, h.grows_iff.2 grows⟩
  · exact @Param.mk .polynomial h.model m (Model.mono runs (zero_div K).ge)
      ⟨_, h.grows_iff.1 (grows.mono (mul_div_cancel_right₀ a h.pos.ne').ge)⟩

theorem realized_iff {X Y : ℕ → Type} [∀ N, MerklePuzzles.Written (X N)] [∀ N, MerklePuzzles.Written (Y N)]
    {A : ∀ N, X N → Law (Y N)} : @Realized .polynomial h.model a X Y _ _ A ↔ Realized (a / K) A :=
  exists₂_congr fun _ _ => and_congr_left' h.knownLength_iff

end ScaleIsPower
end AverageThreeSum

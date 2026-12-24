import MaxCutOneWay.Cuts.Parameters
import MaxCutOneWay.Function.Lengths

/-!
# The input has about `N ^ (5 + 2 σ C)` bits (Section 5)

Each array has `b ^ 2 ≈ N ^ (2 σ C)` entries. The numbers of copies, tables and coordinates are `O(N)`, and a table has
`O(N ^ 2)` arrays.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Filter

/-- If a vertex is no longer than a digit, then a vector has about one coordinate for each part. -/
theorem Parameters.d_le (P : Parameters) [P.Valid] (digit : P.a * P.b ≤ P.B) : P.d ≤ P.k + 8 := by
  have field : P.a * P.b ≤ P.q := digit.trans ((Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans P.le_q)
  have digits {c x e : ℕ} (hc : c ≤ 2 ^ 7) (hx : x ≤ P.q) : Nat.clog P.q (c * x ^ e) ≤ 7 + e := by
    refine Nat.clog_le_of_le_pow ?_
    grw [pow_add, hc, hx, P.two_le_q]
  have := digits (c := 100) (e := P.k) (by norm_num) ((Nat.le_mul_of_pos_left _ (NeZero.pos P.a)).trans field)
  have := digits (c := 16) (e := P.k / 3) (by norm_num) ((Nat.le_mul_of_pos_right _ (NeZero.pos P.b)).trans field)
  unfold d κ
  omega

namespace cutParameters
variable (σ : ℚ) (C : ℕ) [range : CutConstants σ C]

attribute [local instance] Scale.polynomial

/-- Here the exponents are those of powers of `N`. -/
theorem grows_inputLength (pos : (0 : ℝ) < σ) :
    Grows (fun N => (cutParameters σ C N).inputLength) (5 + 2 * (σ * C)) := by
  let P := cutParameters σ C
  have := Grows.length
  have copies : Grows (fun N => (P N).copies) 1 :=
    (.infer : Grows (fun N => 2 * (N + 2)) 1).of_le fun N => show 2 * max N 2 ≤ _ by omega
  have k : Grows (fun N => (P N).k) 1 := Grows.length.of_eventually_le (k_le σ C)
  have K : Grows (fun N => (P N).k.choose 2) 2 :=
    (.infer : Grows (fun N => (P N).k ^ 2) 2).of_le fun _ => Nat.choose_le_pow ..
  have d : Grows (fun N => (P N).d) 1 :=
    (.infer : Grows (fun N => (P N).k + 8) 1).of_le fun N => (cutParameters σ C N).d_le (a_mul_b σ C N).le
  have D : Grows (fun N => (P N).D) 1 := d.of_le fun _ => Nat.sub_le ..
  have B : Grows (fun N => (P N).B) C := (.infer : Grows (fun N => (P N).copies ^ C) C).of_le (B_le_pow σ C)
  have b : Grows (fun N => (P N).b) (σ * C) := grows_of_le_rpow B pos (.of_forall fun N => (b_near σ C N).1)
  have := b.nonneg
  have m : Grows (fun N => (P N).m) (4 + 2 * (σ * C)) := by
    unfold Parameters.m
    exact .infer
  obtain ⟨_, q⟩ : Poly fun N => (P N).q :=
    (Poly.infer fun N => 2 * ((P N).k.choose 2 * (P N).B + 1)).of_le fun N => (P N).q_le
  have ℓ : Small fun N => (P N).ℓ := small_clog_two (.infer fun N => 200 * (P N).m * (P N).q * (P N).b)
  exact .of_le (g := fun N => (P N).copies * ((P N).m * (P N).ℓ)) .infer fun N => (P N).inputLength_eq.le

theorem inputLength_le (pos : (0 : ℝ) < σ) {e : ℕ} (lt : 5 + 2 * (σ * C) < e) :
    ∀ᶠ N in atTop, (cutParameters σ C N).inputLength ≤ N ^ e :=
  ((grows_inputLength σ C pos).le e (by exact_mod_cast lt)).mono fun N le => by
    rwa [Real.rpow_natCast, ← Nat.cast_pow, Nat.cast_le] at le

end cutParameters
end MaxCutOneWay

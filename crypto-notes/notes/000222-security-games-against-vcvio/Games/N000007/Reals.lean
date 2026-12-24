import Mathlib
import Ring.Real
/-! The real numbers of note 000007 are Mathlib's. -/
open Filter Topology
namespace Games.N000007
open Sig (Cau)

theorem cau_tendsto (a : Cau) : Tendsto (fun n => (a.f n : ℝ)) atTop (𝓝 (limUnder atTop fun n => (a.f n : ℝ))) :=
  CauchySeq.tendsto_limUnder <| Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨δ, h0, h1⟩ := exists_rat_btwn hε
    obtain ⟨N, h⟩ := a.cau δ (by exact_mod_cast h0)
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ h1⟩
    have a1 : ((a.f m - a.f n : ℚ) : ℝ) ≤ δ := Rat.cast_le.2 (h m n hm hn)
    have a2 : ((a.f n - a.f m : ℚ) : ℝ) ≤ δ := Rat.cast_le.2 (h n m hn hm)
    push_cast at a1 a2
    rw [Real.dist_eq, abs_le]; constructor <;> linarith

theorem cau_le (a b : Cau) : a.Le b ↔ (limUnder atTop fun n => (a.f n : ℝ)) ≤ limUnder atTop fun n => (b.f n : ℝ) := by
  have t := (cau_tendsto a).sub (cau_tendsto b)
  constructor
  · refine fun h => sub_nonpos.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨δ, h0, h1⟩ := exists_rat_btwn hε
    obtain ⟨N, h⟩ := h δ (by exact_mod_cast h0)
    exact (le_of_tendsto t (eventually_atTop.2 ⟨N, fun n hn => by exact_mod_cast h n hn⟩)).trans (by linarith : (δ : ℝ) ≤ 0 + ε)
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually_le_const ((sub_nonpos.2 h).trans_lt (Rat.cast_pos.2 hε)))
    exact ⟨N, fun n hn => by exact_mod_cast hN n hn⟩

/-- The limit of a sequence that names the number. -/
noncomputable def real : Sig.Real → ℝ := Quotient.lift (fun a : Cau => limUnder atTop fun n => (a.f n : ℝ)) fun a b h =>
  ((cau_le a b).1 h.1).antisymm ((cau_le b a).1 h.2)

theorem real_le {x y : Sig.Real} : real x ≤ real y ↔ x ≤ y := by
  induction x using Sig.Real.ind; induction y using Sig.Real.ind
  exact (cau_le _ _).symm.trans Sig.Real.mk_le.symm
theorem real_add (x y : Sig.Real) : real (x + y) = real x + real y := by
  induction x using Sig.Real.ind; induction y using Sig.Real.ind
  rw [Sig.Real.mk_add]
  exact tendsto_nhds_unique (cau_tendsto _) (((cau_tendsto _).add (cau_tendsto _)).congr fun _ => (Rat.cast_add ..).symm)
theorem real_mul (x y : Sig.Real) : real (x * y) = real x * real y := by
  induction x using Sig.Real.ind; induction y using Sig.Real.ind
  rw [Sig.Real.mk_mul]
  exact tendsto_nhds_unique (cau_tendsto _) (((cau_tendsto _).mul (cau_tendsto _)).congr fun _ => (Rat.cast_mul ..).symm)
theorem real_ofRat (r : ℚ) : real (.ofRat r) = r := tendsto_nhds_unique (cau_tendsto (.const r)) tendsto_const_nhds
theorem real_zero : real 0 = 0 := (real_ofRat 0).trans Rat.cast_zero
theorem real_sub (x y : Sig.Real) : real (x - y) = real x - real y := by
  rw [eq_sub_iff_add_eq, ← real_add]; congr; grind

theorem real_bijective : Function.Bijective real := by
  refine ⟨fun x y h => Std.le_antisymm (real_le.1 h.le) (real_le.1 h.ge), fun x => ?_⟩
  choose q hq using fun n : ℕ => exists_rat_near x (Nat.one_div_pos_of_nat (n := n))
  have t : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact (hq n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨.mk ⟨q, fun ε hε => ?_⟩, tendsto_nhds_unique (cau_tendsto _) t⟩
  obtain ⟨N, h⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε (by exact_mod_cast hε)
  exact ⟨N, fun m n hm hn => by exact_mod_cast (le_abs_self _).trans (h m hm n hn).le⟩

/-- The map back. -/
noncomputable def unreal : ℝ → Sig.Real := Function.surjInv real_bijective.2
theorem real_unreal (x) : real (unreal x) = x := Function.surjInv_eq _ _
theorem unreal_real (x) : unreal (real x) = x := real_bijective.1 (real_unreal _)

end Games.N000007

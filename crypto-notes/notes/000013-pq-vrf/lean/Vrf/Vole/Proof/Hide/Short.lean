import Vrf.Vole.Proof.Hide.Sum
import Vrf.Vole.Proof.Hide.Meet
import Vrf.Vole.Proof.Hide.CrowdSalt
/-! # Short salts, which up to t statements share -/
noncomputable section
namespace Vrf.Vole.Setup
open Classical Common Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {A : Setup R X ζ}
theorem hides_short [ζ.Fine] (hS : S.Exact) (hR : R.Graded (S.dm + 1)) (hU : A.U.Direct A.x A.a) {ρ} (hc : A.co = .derived ρ)
    (ha : A.sa = .hashed) (hb : X.binds) {γ : ℝ≥0∞} (hG : A.Y.Guards A.path γ) {L M : ℝ} (h0 : 0 < M) (hs : A.Short (nv S R))
    (hL : 1 ≤ L) (hγ : γ ≤ .ofReal (1 / L)) (sp : A.Y.Spread (.ofReal (2 / L))) (hD : M ≤ card X.D) (hC : M ≤ card S.Com ^ S.τ) :
    A.Γ.Hides Pt.law fun q n => let N : ℝ := q + 2 * n * nv S R
      3 * A.t * N / L + (q + n).choose (A.t + 1) / card X.Salt ^ A.t + n * A.F.stuck + 4 * N ^ 2 / M := by
  have st : 0 ≤ A.F.stuck := ENNReal.toReal_nonneg
  have o : A.co.once := hc ▸ trivial
  have L0 : 0 < L := one_pos.trans_le hL
  have cl := clash_rare A _ _ hU hs (inv_le h0 hD) (by exact_mod_cast inv_le (k := card S.Com ^ S.τ) h0 (by exact_mod_cast hC))
  refine hides_of hS hR hU (hc ▸ trivial) hG (lost := fun r => A.crowded r.sim) (fun q n r T l σ => not_lt.1 fun e => l ⟨σ, e⟩)
    (fun G α RG E B q n hB => (mean_ind_mono _ fun r hr ⟨σ, e⟩ => by_contra fun c =>
      not_lt.2 ((tidy hU E B hB r hr).under_salt o ha c σ) e).trans (crowdSalt_rare hU G α RG E B q n hB))
    (stuck_rare A hU) cl (fun G α RG E B q n hB => (mean_mono _ fun _ _ => mean_ind_mono _ fun _ _ h => ⟨h.1, h.2.1⟩).trans
      (meetShort_rare A _ _ hU hs (fun _ => hb) sp G α RG E B q n hB)) (fun q n => by positivity) fun q n => ?_
  have c := total (a := (q + n).choose (A.t + 1) / card X.Salt ^ A.t) (g := 0) (q := q) (n := n) (t := A.t) (by positivity) st le_rfl h0
    (nv_ge (S := S) (R := R))
  simp only [mul_zero, zero_add, ENNReal.ofReal_zero, add_zero] at c
  dsimp only
  rw [add_assoc (3 * _ * _ / L), add_assoc (3 * _ * _ / L), ENNReal.ofReal_add (by positivity) (by positivity), add_comm (ENNReal.ofReal _),
    add_assoc (_ + _ + _)]
  refine add_le_add (le_trans ?_ c) ?_
  · refine le_trans ?_ le_self_add
    gcongr
    refine le_trans (le_of_eq ?_) le_add_self
    rw [ENNReal.ofReal_div_of_pos (by have := card_pos (α := X.Salt); positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  · have e : ENNReal.ofReal (2 / L) = 2 * .ofReal (1 / L) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_one_div]
    rw [e, div_eq_mul_one_div (3 * _ * _), ENNReal.ofReal_mul (by positivity),
      show (3 * A.t * (q + 2 * n * nv S R) : ℝ) = (3 * A.t * (q + 2 * n * nv S R) : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]
    refine (add_le_add_right (mul_le_mul_right (mul_le_mul_right hγ _) _) _).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    gcongr
    norm_cast
    nlinarith [Nat.zero_le (A.t * n * nv S R)]
end Vrf.Vole.Setup

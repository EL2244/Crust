import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Lattice.Proof.Claims
/-! # The digits of a uniform value are uniform, since J is odd -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Claims
variable {P : Params}

theorem digits_share (h : P.Sized) (d : Bytes) :
    mean (unif (Value P)) (fun v => ind (d = digits P (lift P v))) ≤ .ofReal (2⁻¹ ^ (P.m * P.β)) := by
  obtain ⟨-, -, h8, hβ, -⟩ := h.value
  have hQ : P.Q = 2 ^ P.β * 2 ^ (P.logQ - P.β) := by rw [← pow_add, Nat.add_sub_cancel' hβ, Params.Q]
  have unit : IsUnit (J : ZMod P.Q) := (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ (by decide))
  let e : Value P ≃ Value P := Equiv.piCongrRight fun _ => unit.unit.mulLeft
  let F (a : Fin P.m → ℤ) := ind (d = pack P.β (List.ofFn fun i => (a i).toNat))
  have key (v : Value P) : ind (d = digits P (lift P v)) = F fun i => (e v i).val / (2 ^ (P.logQ - P.β) : ℕ) := by
    refine congrArg (fun l => ind (d = pack P.β (List.ofFn l))) (funext fun i => congrArg Int.toNat ?_)
    have : (J : ℤ) * lift P v i % P.Q = (e v i).val := by
      rw [show e v i = ((J * (v i).val : ℤ) : ZMod P.Q) by simp [e], ZMod.val_intCast]; rfl
    rw [this]; dsimp only
    generalize (e v i).val = a
    rw [hQ]; push_cast
    exact Int.mul_ediv_mul_of_pos _ _ (by positivity)
  simp only [key]
  rw [mean_unif_congr e fun v => F fun i => (v i).val / (2 ^ (P.logQ - P.β) : ℕ), split hQ fun a _ => F a]
  simp only [mean_const]
  by_cases x : ∃ a : Fin P.m → Fin (2 ^ P.β), d = pack P.β (List.ofFn fun i => (a i).val)
  · obtain ⟨a, rfl⟩ := x
    refine (mean_mono _ (g' := fun b => ind (b = a)) fun b _ => ind_mono fun e => ?_).trans ?_
    · have := pack_inj (by simp) (by simpa using h8) (by simp [List.mem_ofFn]) (by simp [List.mem_ofFn]) e
      exact funext fun i => Fin.ext (by simpa using (congrFun (List.ofFn_injective this) i).symm)
    · rw [mean_ind_eq, unif_apply, inv_pow, ENNReal.ofReal_inv_of_pos (by positivity)]
      simp [ENNReal.ofReal_pow, ← pow_mul, mul_comm]
  · exact mean_le _ fun b _ => (ind_neg fun e => x ⟨b, by simpa using e⟩).trans_le zero_le
end Vrf.Lattice.Secrecy

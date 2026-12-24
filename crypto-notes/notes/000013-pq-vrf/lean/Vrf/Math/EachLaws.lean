import Common.Tools.Product
import Common.Tools.StatDistBind
/-! # Independent draws: maps, steps, uniform tables and blocks -/
noncomputable section
namespace Vrf.Math
open Common Common.Subgaussian Classical
variable {α β : Type} {n m : ℕ}

theorem each_map_law (p : Fin n → PMF α) (f : Fin n → α → β) : (each n p).map (fun v i => f i (v i)) = each n fun i => (p i).map (f i) := by
  rw [← pi_eq_each, ← pi_eq_each, pi_map]
theorem each_bind_law (p : Fin n → PMF α) (f : Fin n → α → PMF β) :
    (each n p).bind (fun v => each n fun i => f i (v i)) = each n fun i => (p i).bind (f i) := by
  simp only [← pi_eq_each, pi_bind]
theorem each_unif_law [Fintype α] [Nonempty α] : each n (fun _ => unif α) = unif (Fin n → α) := by
  ext v; simp [each_apply, ENNReal.inv_pow]
theorem each_append_law (p : PMF α) :
    each (n + m) (fun _ => p) = (each n fun _ => p).bind fun a => (each m fun _ => p).map (Fin.append a) := by
  ext z
  have e : ∀ a b, z = Fin.append a b ↔ a = (fun i => z (i.castAdd m)) ∧ b = fun i => z (i.natAdd n) := fun a b =>
    ⟨fun h => by simp [h], fun ⟨h, h'⟩ => by rw [h, h', Fin.append_castAdd_natAdd]⟩
  rw [← mean_ind_eq (PMF.bind _ _), mean_bind, each_apply, Fin.prod_univ_add, ← each_apply (fun _ => p), ← each_apply (fun _ => p),
    ← mean_ind_eq, ← mean_ind_eq, ← mean_mul_const]
  refine mean_congr _ fun a _ => ?_
  rw [mean_map, ← mean_mul]
  exact mean_congr _ fun b _ => by rw [← ind_and]; exact ind_congr ((e a b).symm.trans eq_comm)

end Vrf.Math

import SegmentedCounting
/-! Instances of Tri and one_element over any finite field, and holders that leak when a condition fails. -/
open Finset Function
namespace ShareCounting
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
/-- Output i is lam i times pad i plus g i, where lam i ≠ 0 and g i are any functions of the earlier pads (the witness is inside them). -/
theorem tri_pads (lam g : Fin r → (Fin r → F) → F) (hl : ∀ i c, lam i c ≠ 0) (hm : ∀ c i a j, j ≤ i → lam j (update c i a) = lam j c)
    (hg : ∀ c i a j, j ≤ i → g j (update c i a) = g j c) : Tri (C := fun _ => F) (Y := fun _ => F) fun c i => lam i c * c i + g i c :=
  ⟨fun c i a j h => by simp only [update_of_ne h.ne, hg c i a j h.le, hm c i a j h.le],
    fun c i => ⟨AddMonoidHom.mulLeft (lam i c), fun y => ⟨(lam i c)⁻¹ * y, by simp [hl i c]⟩, g i c, fun a => by simp [hg c i a i le_rfl, hm c i a i le_rfl]⟩⟩
/-- A holder with witness (u, v) and open value u v. With masks p, q, m it sends p + u, q + v and m + p q u. -/
def send (u v : F) (c : Fin 3 → F) : Fin 3 → F := ![c 0 + u, c 1 + v, c 2 + c 0 * c 1 * u]
theorem send_tri (u v : F) : Tri (C := fun _ => F) (Y := fun _ => F) (send u v) := by
  have := tri_pads (fun (_ : Fin 3) _ => (1:F)) (fun i c => ![u, v, c 0 * c 1 * u] i) (fun _ _ => one_ne_zero) (fun _ _ _ _ _ => rfl) fun c i a j h => by
    fin_cases i <;> fin_cases j <;> simp_all
  convert this using 2 with c
  funext i; fin_cases i <;> simp [send]
/-- Two witnesses with one product give one distribution of the three outputs and e = u v - their sum. -/
theorem send_hides {V : Type} [DecidableEq V] (u v u' v' : F) (h : u * v = u' * v') (G : (Fin 3 → F) → F → V) (x : V) :
    #{c | G (send u v c) (u * v - ∑ i, send u v c i) = x} = #{c | G (send u' v' c) (u' * v' - ∑ i, send u' v' c i) = x} :=
  one_element (C := fun _ => F) (Y := fun _ => F) _ _ (send_tri u v) (send_tri u' v') _ _ (fun _ => u * v) (fun _ => u' * v')
    (fun y => ∑ i, y i) (fun _ o => o) (u * v) (fun _ => by ring) (fun _ => by ring) (fun _ => rfl) (fun _ => h.symm) G x
/-- A challenge of 0 (the map is not onto): the output is the witness. -/
theorem needs_onto : #{c : Fin 1 → F | 0 * c 0 + 0 = 0} ≠ #{c : Fin 1 → F | 0 * c 0 + 1 = 0} := by simp
/-- One mask under two outputs: their difference shows the witness. -/
theorem needs_fresh : #{c : Fin 2 → F | (c 0 + 0) - (c 0 + 0) = 0} ≠ #{c : Fin 2 → F | (c 0 + 1) - (c 0 + 0) = 0} := by simp
/-- An earlier output that reads a later mask: each output is a bijection of its own mask, and their difference shows the witness. -/
theorem needs_order : #{c : Fin 2 → F | (c 0 + c 1 + 0) - (c 0 + c 1) = 0} ≠ #{c : Fin 2 → F | (c 0 + c 1 + 1) - (c 0 + c 1) = 0} := by simp
/-- send_hides with the defect u in place of the open value u v: the witnesses (0, 0) and (1, 0) are told apart. -/
theorem needs_open : ¬ ∀ u v u' v' : F, u * v = u' * v' → ∀ (G : (Fin 3 → F) → F → F) (x : F),
    #{c | G (send u v c) (u - ∑ i, send u v c i) = x} = #{c | G (send u' v' c) (u' - ∑ i, send u' v' c i) = x} := fun h => by
  simpa using h 0 0 1 0 (by simp) (fun y e => e + ∑ i, y i) 0
/-- partition fails outside characteristic 2. -/
theorem needs_two : ¬ ((1+1)*(0 + 1*1) + 1*(0 + (1+1)*1) = (0:ℤ)) := by decide
/-- The challenge field of the page has 2^192 elements. -/
theorem send_tri192 : ∀ u v : GaloisField 2 192, haveI := Fintype.ofFinite (GaloisField 2 192); haveI := Classical.decEq (GaloisField 2 192)
    Tri (C := fun _ => GaloisField 2 192) (Y := fun _ => GaloisField 2 192) (send u v) := fun u v => by
  classical
  haveI := Fintype.ofFinite (GaloisField 2 192); exact send_tri u v
end ShareCounting
#print axioms ShareCounting.tri_pads
#print axioms ShareCounting.send_hides
#print axioms ShareCounting.needs_onto
#print axioms ShareCounting.needs_fresh
#print axioms ShareCounting.needs_order
#print axioms ShareCounting.needs_open
#print axioms ShareCounting.needs_two
#print axioms ShareCounting.send_tri192

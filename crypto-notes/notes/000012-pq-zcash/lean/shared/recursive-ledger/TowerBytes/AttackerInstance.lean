import TowerBytes.EveryRealPoint
/-! An attacker that meets the bound on calls and sizes in FinYBase and its variants. -/
namespace TowerProofs.ByteImages.FTwoLanes.EndTheorem
/-- For any image, leaf and object: one call to each oracle, then a block with that leaf and that object. The bound c on the check's calls has no number. -/
theorem three_calls {A B C D E F : Type} (a : A) (b : C) (k : E) (m ptr pa) (l : ℕ × ByteArray) (e : Ob) : let N := max 1 e.2.2.1.length
    ∃ c, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkAt m ptr pa e).Dp Any c)
      (.a a fun _ : B => .b b fun _ : D => .c k fun _ : F => .ret ([l], [e])) 3 :=
  have ⟨c, h⟩ := dp_ex (chkAt m ptr pa e)
  ⟨c, .a fun _ => .b fun _ => .c fun _ => .ret ⟨le_max_left .., le_max_left .., List.forall_mem_singleton.2 ⟨le_max_right .., h⟩⟩⟩
#print axioms three_calls
end TowerProofs.ByteImages.FTwoLanes.EndTheorem

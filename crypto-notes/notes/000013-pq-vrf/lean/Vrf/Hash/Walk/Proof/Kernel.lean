import Vrf.Hash.Walk.Proof.Entry
/-! The two computations, run by the kernel. Each row of the table and each round is run below the one before, which keeps
every chain of steps short. -/
namespace Vrf.Hash.Walk.Check
def rows : List (List ℕ) → (List (List ℕ) → ℕ) → ℕ
  | [], k => k []
  | x :: l, k => forceL x fun y => force (rows l fun l' => k (y :: l')) id
def rounds (e d : ℕ) (G : List ℕ) (M : List (List ℕ)) : ℕ → List ℕ → ℕ → ℕ
  | 0, _, c => c
  | k + 1, V, c => forceL (next M V) fun V' => force (max (above e d c) (slope G V')) fun c' => force (rounds e d G M k V' c') id
theorem rows_eq (x : List (List ℕ)) (k : List (List ℕ) → ℕ) : rows x k = k x := by
  induction x generalizing k with
  | nil => rfl
  | cons a l ih => rw [rows, forceL_eq, force_eq, id, ih]
theorem rounds_eq (e d G M k V c) : rounds e d G M k V c = loop e d G M k V c := by
  induction k generalizing V c with
  | zero => rfl
  | succ k ih => simp only [rounds, loop, forceL_eq, force_eq, id, ih]
theorem bound_eq (Q e d n k : ℕ) : bound Q e d n k = forceL (grid n 0) fun G => rows (G.map fun m => G.map fun g => entry Q e m (g + 1))
    fun M => rounds e d G M k (G.map fun g => if g = 0 then 0 else one) one := by
  simp only [bound, forceL_eq, forceM_eq, rows_eq, rounds_eq]
theorem far_short : far 1024 10 16 121 := by unfold far; decide +kernel
theorem far_long : far 1024 4 48 106 := by unfold far; decide +kernel
theorem bound_short : bound 1024 10 16 121 14 ≤ 2 ^ 192 := by rw [bound_eq]; decide +kernel
theorem bound_long : bound 1024 4 48 106 35 ≤ 2 ^ 192 := by rw [bound_eq]; decide +kernel
end Vrf.Hash.Walk.Check

import PlainMinRank.Decomposition.Trains
import PlainMinRank.Rules.FamilyPads

/-!
# Pads with narrow noise (the end of Step 1)

The cores of a train are oblong, and common-support pads are square. The paper keeps the cores nearly square by regularizing the
bond sizes. That can be avoided: a core that is far from square is a compression family as it stands.
-/

noncomputable section
namespace PlainMinRank
open Complexity

variable {𝒟 : Tests} {ε : ℝ} {q h g K : ℕ}

/-- A tall family is either a stack of not too many square ones, or so tall that all its columns together span a thin space. -/
theorem Tests.FamilyPad.tall {e e' : ℕ} (square : 𝒟.FamilyPad ε (q ^ e) (q ^ (3 * h)) (q ^ e) K (q ^ (e - g)) (q ^ (e - g)))
    (pos : 0 < q) (site : g ≤ h) (side : g ≤ e) (le : e ≤ e') :
    𝒟.FamilyPad ε (q ^ e') (q ^ h) (q ^ e) K (q ^ (e' - g)) (q ^ (e - g)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  by_cases near : d ≤ 2 * h
  · rw [pow_add, show e + d - g = e - g + d by omega, pow_add]
    refine Tests.FamilyPad.stack (Tests.FamilyPad.mono square le_rfl le_rfl ?_ le_rfl le_rfl le_rfl le_rfl)
    exact (pow_add q h d).ge.trans (Nat.pow_le_pow_right pos (by omega))
  · refine Tests.Pad.transpose (Tests.FamilyPad.of_few_rows (Tests.Pad.nonneg square) ?_)
    exact (pow_add q h e).ge.trans (Nat.pow_le_pow_right pos (by omega))

theorem sumsOf_subset_narrow {X H H' : Type} {index : X → ℕ} {n r : ℕ} {A : Set (X → Matrix H H' F2)}
    (sub : A ⊆ narrow index n r) (t : ℕ) : sumsOf t A ⊆ narrow index n (t * r) := by
  induction t with
  | zero => exact Set.singleton_subset_iff.2 zero_mem_narrow
  | succ t ih =>
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact Nat.succ_mul t r ▸ add_mem_narrow (ih hx) (Set.insert_subset zero_mem_narrow sub hy)

/-- **Step 1 of Proposition 10.1,** with `k` digits of `q ^ h` values. The noise is almost a factor `q ^ g` below the side of the
matrices, although the family may have many more members than rows. -/
theorem narrow_pad {N ν k n rounds K' r : ℕ} (unit : q = 2 ^ N) (site : g ≤ h) (side : 2 * g ≤ ν) (pos : 0 < K)
    (digits : n ≤ N * (h * k)) (depth : k * (ν + k * h) < rounds * g)
    (few : (2 * k + 3) ^ rounds * ((ν + k * h + 1) * (K + 1)) ^ (k + 1) ≤ K') (thin : (2 * k + 3) ^ rounds * q ^ (ν - g) ≤ r)
    (pads : ∀ e, ν ≤ e + g → e ≤ ν + k * h → 𝒟.FamilyPad ε (q ^ e) (q ^ (3 * h)) (q ^ e) K (q ^ (e - g)) (q ^ (e - g))) :
    𝒟.Pad (V := Fin (2 ^ n) → Mat (q ^ ν) (q ^ ν)) (2 * (K' * ε)) K' (narrow Fin.val n r) := by
  obtain ⟨lo, rfl⟩ := Nat.exists_eq_add_of_le' (show g ≤ ν by omega)
  rw [Nat.add_sub_cancel] at thin
  have q_pos : 0 < q := unit ▸ Nat.two_pow_pos N
  let σ : TrainShape (Fin (2 ^ n)) := ⟨Fin.val, q, q ^ h, lo, lo + g + k * h, g, q_pos, Nat.pow_pos q_pos⟩
  have cores : σ.DescribesCores 𝒟 ε (K + 1) := fun e e' (low : lo ≤ e) high (low' : lo ≤ e') high' => .of_pad <| by
    rcases le_total e' e with le | le
    · exact Tests.FamilyPad.tall (pads e' (by omega) high') q_pos site (by omega : g ≤ e') le
    · exact Tests.Pad.transpose (Tests.FamilyPad.tall (pads e (by omega) high) q_pos site (by omega : g ≤ e) le)
  refine Tests.Describes.pad ((σ.describes_train (k := k) cores (by omega) (Nat.le_add_right _ _) rounds depth).mono
    (le_trans ?_ few) (fun T _ => ?_) fun E hE => narrow_mono thin ?_)
  · rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  -- Every family is a train.
  · refine Set.mem_of_eq_of_mem (funext fun θ => ?_)
      (σ.mem_train (k := k) (e := lo + g) rfl (Nat.le_add_right _ _) le_rfl le_rfl fun θ => if h : θ < 2 ^ n then T ⟨θ, h⟩ else 0)
    have lt : θ.1 < (q ^ h) ^ k := by
      rw [unit, ← pow_mul, ← pow_mul]
      exact θ.2.trans_le (Nat.pow_le_pow_right two_pos digits)
    change T θ = if h : θ.1 % (q ^ h) ^ k < 2 ^ n then T ⟨_, h⟩ else 0
    simp only [Nat.mod_eq_of_lt lt, dite_eq_left θ.2]
  -- A sum of finished terms is narrow noise.
  · refine sumsOf_subset_narrow ?_ _ hE
    rintro y ⟨c, -, hy⟩
    rw [show σ.S ^ c = 2 ^ (N * h * c) by rw [pow_mul, pow_mul, ← unit]] at hy
    exact hy.mem_narrow Fin.isLt

end PlainMinRank

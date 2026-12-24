import ShallowCiphers.Background.Depth
import ShallowCiphers.Statements

/-! # Networks with O(log n) rounds are shallow

An output bit of a round depends on one column, which has a constant number of bits. So each round adds a constant to the
depth, and n bits to the round keys. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {α : Type} [Bits α] {N a w : ℕ}

theorem Round.hasDepth (R : Round N a w) (p : Position N a w) : HasDepth (R.apply · p) (2 * (a * w)) := by
  have column := hasDepth_any fun y : Fin a × Fin w → F2 =>
    R.mix (R.wiring p.1).1 (fun i => R.sbox ((R.wiring p.1).1, i) fun t => y (i, t)) (R.wiring p.1).2 p.2
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at column
  have bit := column.comp_proj (f := fun (x : Position N a w → F2) j => x (((R.wiring p.1).1, j.1), j.2)) (by fun_prop)
  exact bit

theorem hasDepth_network {r d : ℕ} (rounds : Fin r → Round N a w) {keys : α → Fin (r + 1) → Position N a w → F2}
    {x : α → Position N a w → F2} (given : ∀ i p, IsProj (keys · i p)) (state : ∀ p, HasDepth (x · p) d)
    (p : Position N a w) : HasDepth (fun z => network rounds (keys z) (x z) p) (d + r * (2 * (a * w) + 1) + 1) := by
  induction r generalizing x d with
  | zero => exact (HasDepth.gate (· + ·) (state p) (.of_proj (given 0 p))).mono (by omega)
  | succ r ih =>
    have first (p : Position N a w) : HasDepth (fun z => (rounds 0).apply (x z + keys z 0) p) (d + 1 + 2 * (a * w)) :=
      ((rounds 0).hasDepth p).comp_pi fun p => .gate (· + ·) (state p) (.of_proj (given 0 p))
    exact (ih (Fin.tail rounds) (keys := fun z => Fin.tail (keys z)) (fun i => given i.succ) first).mono (by linarith)

theorem networks_are_shallow : Statements.NetworksAreShallow := by
  rintro E a w ⟨c, isNetwork⟩
  refine ⟨⟨c * (2 * (a * w) + 1) + 1, ?_⟩, fun ε pos => ?_⟩
  · filter_upwards [isNetwork, eventually_ge_atTop 2] with n isNetwork large allowed j
    obtain ⟨N, r, rounds, block, key, few, computes⟩ := isNetwork allowed
    obtain ⟨p, rfl⟩ := block.surjective j
    have depth := hasDepth_network (α := Str (E.keyLength n) × Str n) (d := 0) rounds
      (keys := fun z i p => z.1 (key (i, p))) (x := fun z p => z.2 (block p)) (by fun_prop)
      (fun _ => .of_proj (by fun_prop)) p
    have log : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 large
    exact (depth.mono (by nlinarith [Nat.mul_le_mul_right (2 * (a * w) + 1) few])).congr
      fun z => congrFun (computes z.1 z.2) p
  · have short : ∀ᶠ n : ℕ in atTop, (((c * n.log2 + 1) * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by growth
    filter_upwards [isNetwork, short] with n isNetwork short allowed
    obtain ⟨N, r, -, block, key, few, -⟩ := isNetwork allowed
    have length : (r + 1) * n = E.keyLength n := by
      simpa using Fintype.card_congr (((Equiv.refl _).prodCongr block.symm).trans key)
    exact le_trans (Nat.cast_le.2 (length ▸ Nat.mul_le_mul_right n (by omega))) short

end ShallowCiphers

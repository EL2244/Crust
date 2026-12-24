import PathHiding.Definitions.MachineObfuscators
import PathHiding.Obfuscators.FromMaps
import Shared.Complexity.Machines.Oblivious

/-!
# From a fast machine to a small circuit

A run of `b ^ k` steps has a circuit with `O(b ^ (k + 2))` gates. For large `k`, the obfuscator's run fits with a `b` of about
`2 ^ (l / (k + 3))`. So its circuit has the exponent `(k + 2) / (k + 3)`, which is still below 1.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

@[simp] theorem length_onTape {ι : Type} [Finite ι] [Coded ι] (x : ι → F2) : (onTape x).length = Nat.card ι :=
  (List.length_map _).trans length_allOf

section
variable {α : Type} {e : α → Tree}

@[ptime] theorem ptime_unary {n : α → ℕ} (hn : PTime e n) : PTime e fun a => unary (n a) := by
  unfold unary
  ptime

@[ptime] theorem ptime_onTape {ι : α → Type} [∀ a, Finite (ι a)] [∀ a, Coded (ι a)] {x : ∀ a, ι a → F2} (hx : PTime e x) :
    PTime e fun a => onTape (x a) := by
  have := hx.listed
  unfold onTape
  ptime

end

/-- The number `b`. -/
private def base (k c : ℕ) (a : ℕ × ℕ) : ℕ := 2 ^ (a.1 / (k + 3)) * (2 * (a.1 + a.2 + 2) ^ c)

private theorem time_le_base {γ : ℝ} {k : ℕ} (hk : 0 < k) (close : γ * (k + 3) ≤ k) (c l s : ℕ) :
    (2 : ℝ) ^ (γ * l) * (l + s + 2) ^ c ≤ (base k c (l, s) ^ k : ℕ) := by
  have rounded : (l : ℝ) ≤ (k + 3) * (l / (k + 3) + 1 : ℕ) := by exact_mod_cast (Nat.lt_mul_div_succ l (k + 2).succ_pos).le
  have exponent : γ * l ≤ ((l / (k + 3) + 1) * k : ℕ) := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < k + 3 by positivity)
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right close l.cast_nonneg, mul_le_mul_of_nonneg_right rounded k.cast_nonneg]
  rw [base, ← mul_assoc, ← pow_succ, mul_pow, ← pow_mul, Nat.cast_mul]
  refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le one_le_two exponent).trans ?_) ?_ (by positivity) (by positivity)
  · rw [Real.rpow_natCast]
    exact_mod_cast le_rfl
  · exact_mod_cast Nat.le_self_pow hk.ne' ((l + s + 2) ^ c)

private theorem base_pow_le (k c : ℕ) (a : ℕ × ℕ) : (base k c a ^ (k + 2) : ℕ) ≤
    (2 : ℝ) ^ ((k + 2) / (k + 3) * a.1 : ℝ) * ((2 * (a.1 + a.2 + 2) ^ c) ^ (k + 2) : ℕ) := by
  have exponent : (a.1 / (k + 3) * (k + 2) : ℕ) ≤ ((k + 2) / (k + 3) * a.1 : ℝ) := by
    grw [Nat.cast_mul, Nat.cast_div_le]
    exact le_of_eq (by push_cast; ring)
  grw [← Real.rpow_le_rpow_of_exponent_le one_le_two exponent, base, mul_pow, ← pow_mul]
  norm_cast

namespace MachineObfuscator
variable {O : MachineObfuscator} {b : ℕ × ℕ → ℕ} {k : ℕ} (runs : ∀ a : ℕ × ℕ, O.RunsIn a.1 a.2 (b a ^ k))
  (hb : PTime tableBudget b) (coins : PTime tableBudget fun a => O.coins a.1 a.2)
include runs hb coins

/-- The length of an obfuscated program is found by running the machine once. -/
theorem ptime_length : PTime tableBudget fun a => O.length a.1 a.2 :=
  have := tableBudget_inputs
  have := tableBudget_gates
  (TuringMachine.ptime_of_outputs (by ptime) (hb.powConst k).pbound
    fun a => (runs a).2 (fun _ => 0) fun _ => 0).length.congr fun a => by simp

theorem uCircO_obf (pos : ∀ a, 0 < b a) :
    UCircO tableBudget (fun a (p : Description a.1 a.2 × Str (O.coins a.1 a.2)) => O.obf a.1 a.2 p.1 p.2)
      fun a => b a ^ (k + 2) := by
  have := tableBudget_inputs
  have := tableBudget_gates
  let wires (a : ℕ × ℕ) : List (((Σ _ : Position a.1 a.2, Unit) ⊕ Σ _ : Fin (O.coins a.1 a.2), Unit) ⊕ F2) :=
    (unary a.1 ++ unary a.2).map (fun v => .inr (if v = true then 1 else 0)) ++
      (allOf _).map (fun i => .inl (.inl ⟨i, ()⟩)) ++ (allOf _).map fun i => .inl (.inr ⟨i, ()⟩)
  have written : PTime tableBudget wires := by unfold wires; ptime
  refine O.machine.uCircO k (W := wires) written (.fin (ptime_length runs hb coins)) hb pos fun a p => ?_
  have input : ((wires a).map fun w => decide (wire w p = 1)) = unary a.1 ++ unary a.2 ++ onTape p.1 ++ onTape p.2 := by
    unfold wires
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
    exact congrArg (· ++ onTape p.1 ++ onTape p.2) (List.map_id'' (fun v => by cases v <;> rfl) _)
  exact (congrArg (O.machine.Outputs · _ _) input).mpr ((runs a).2 p.1 p.2)

end MachineObfuscator

theorem MachineSXiOExists.sxioExists {L : Level} [L.IsStandard] (h : MachineSXiOExists L) : SXiOExists L := by
  obtain ⟨γ, lt, c, O, fast, efficient, correct, secure⟩ := h
  obtain ⟨k, large⟩ := exists_nat_gt (3 / (1 - γ))
  rw [div_lt_iff₀ (sub_pos.2 lt)] at large
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at large)
  have runs (a : ℕ × ℕ) : O.RunsIn a.1 a.2 (base k c a ^ k) :=
    let ⟨t, bound, coins, outputs⟩ := fast a.1 a.2
    have le : t ≤ base k c a ^ k := Nat.cast_le.1 (bound.trans (time_le_base hk (by linarith) c a.1 a.2))
    ⟨coins.trans le, fun c ρ => (outputs c ρ).mono le⟩
  have pos (a) : 0 < base k c a := by unfold base; positivity
  have polynomial : PTime enc fun a : ℕ × ℕ => 2 * (a.1 + a.2 + 2) ^ c :=
    (PTime.const 2).mulNat (((PTime.self.fst.addNat PTime.self.snd).addNat (.const 2)).powConst c)
  have hb : PTime tableBudget (base k c) :=
    (PTime.powNat (.const 2) (tableBudget_inputs.divNat (.const (k + 3)))
      (tableBudget_table.pbound.two_pow_of_le fun _ => Nat.div_le_self ..)).mulNat (polynomial.pull id tableBudget_self)
  have coins := efficient.coins.ptime tableBudget_self tableBudget_table.pbound
  obtain ⟨C, circuit⟩ := MachineObfuscator.uCircO_obf runs hb coins pos
  refine ⟨(k + 2) / (k + 3), (div_lt_one (by positivity)).2 (by linarith),
    ObfuscatorWithExponent.intro (by positivity) (fun a => O.obf a.1 a.2) (fun a => O.eval a.1 a.2) (.cube coins)
      (.cube (MachineObfuscator.ptime_length runs hb coins)) circuit
      (efficient.eval.ptime (x := fun p => p) (PTree.node tableBudget_self.weaken PTime.var) tableBudget_table.weaken.pbound)
      ((PBound.const (2 * C + 2)).mul (polynomial.pbound.pow (k + 2))) (fun a => ?_) (fun a => correct a.1 a.2) secure⟩
  have work : len (Str (O.coins a.1 a.2)) + C * (base k c a ^ (k + 2) + 1) + len (Str (O.length a.1 a.2)) ≤
      (2 * C + 2) * base k c a ^ (k + 2) := by
    have := (runs a).1
    have : O.length a.1 a.2 ≤ base k c a ^ k := by simpa using ((runs a).2 0 0).length_le
    have := Nat.pow_le_pow_right (pos a) (k.le_add_right 2)
    have := Nat.le_mul_of_pos_right C (Nat.pow_pos (n := k + 2) (pos a))
    simp only [len_fun, len_F2, Fintype.card_fin, mul_add, add_mul, mul_assoc]
    omega
  refine (Nat.cast_le.2 work).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (base_pow_le k c a) (Nat.cast_nonneg _)

end PathHiding

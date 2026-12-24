import Proof.AdditiveDegrees
import Proof.TextCheck
/-! Words of the inner relations: lists of wires, carries, tables of bits; a node's assignment. -/
set_option linter.deprecated false
namespace ReadStatement.InnerProofs
open List
abbrev Nd := ℕ × ℕ × ℕ × ℕ
variable (g : ℕ → U → U)
def wires (l : List Nd) (a : Array U) : Array U := l.foldl (fun a e => a.push (g e.2.2.2 (a.getD e.2.1 0 ^^^ a.getD e.2.2.1 0))) a
theorem push_get (a : Array U) (x j) : (a.push x).getD j 0 = if j = a.size then x else a.getD j 0 := by simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]; split <;> rfl
variable {g}
theorem wires_sp : ∀ (l : List Nd) (a : Array U), (∀ e ∈ l.zipIdx a.size, e.1.1 = e.2 ∧ e.1.2.1 < e.2 ∧ e.1.2.2.1 < e.2) → let r := ((wires g l a).getD · 0)
    (∀ j < a.size, r j = a.getD j 0) ∧ (∀ e ∈ l, r e.1 = g e.2.2.2 (r e.2.1 ^^^ r e.2.2.1)) ∧ ∀ v : ℕ → U, (∀ j < a.size, a.getD j 0 = v j) → (∀ e ∈ l, v e.1 = g e.2.2.2 (v e.2.1 ^^^ v e.2.2.1)) → ∀ j < a.size + l.length, r j = v j
  | [], _, _ => ⟨fun _ _ => rfl, nofun, fun _ h _ => h⟩
  | e :: l, a, h => by
    obtain ⟨⟨h1, h2, h3⟩, h⟩ := forall_mem_cons.1 h
    obtain ⟨p, q, r⟩ := wires_sp l (a.push (g e.2.2.2 (a.getD e.2.1 0 ^^^ a.getD e.2.2.1 0))) (by rwa [Array.size_push])
    simp only [push_get, Array.size_push] at p r h1 h2 h3
    have u : ∀ j < a.size, _ = a.getD j 0 := fun j m => (p j (by omega)).trans (if_neg (by omega))
    exact ⟨u, forall_mem_cons.2 ⟨(p _ (by omega)).trans ((if_pos h1).trans (congrArg _ (congrArg₂ _ (u _ h2).symm (u _ h3).symm))), q⟩, fun v b c j m => r v (fun j m => by
      rw [b _ h2, b _ h3, ← c e (.head _), h1]; split; exacts [by rw [‹j = _›], b j (by omega)]) (fun e m => c e (.tail _ m)) j (by rw [length_cons] at m; omega)⟩
theorem wires_deg : ∀ (l : List Nd) n (a : (ℕ → U) → Array U), (∀ e ∈ l, Lin (g e.2.2.2)) → (∀ x, (a x).size = n) → (∀ j, Deg 1 fun x => (a x).getD j 0) → ∀ j, Deg 1 fun x => (wires g l (a x)).getD j 0
  | [], _, _, _, _, d => d
  | e :: l, n, a, h, s, d => wires_deg l (n + 1) _ (fun e m => h e (.tail _ m)) (fun x => by rw [Array.size_push, s]) fun j => by simp only [push_get, s]; exact .ite _ (((d _).xor (d _)).map (h e (.head _))) (d _)
theorem lin_32 : Lin (·.toUInt32.toUInt64) := fun a b => by simp
theorem carry (a b : U) : a <<< 1 ||| b >>> 63 = a <<< 1 ^^^ b >>> 63 := UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i h => by
  cases i <;> simp [BitVec.getLsbD_of_ge _ _ (Nat.le_add_right 64 _), ← Nat.add_assoc, Nat.add_right_comm 63])
theorem lin_ror {r : ℕ} (l : 0 < r ∧ r < 32) : Lin fun x => (LedgerRules.ChainCircuits.ByteBridge.ror x.toUInt32 (.ofNat r)).toUInt64 := fun a b => by
  have : ∀ x : UInt32, LedgerRules.ChainCircuits.ByteBridge.ror x (.ofNat r) = ⟨x.toBitVec.rotateRight r⟩ := fun x => by obtain ⟨_, _⟩ := l; interval_cases r <;> rfl
  beta_reduce; rw [← UInt32.toUInt64_xor, this, this, this]; exact congrArg _ (UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i h => by simp; split <;> simp [h]))
theorem T_deg (L : Lv) (κ n a) : Deg 1 fun v => L.T κ v n a := have : ∀ i, Deg 1 fun v => L.sy v i := fun _ => .ite _ (.ite _ ((Deg.proj _).map (lin_and _)) ((Deg.proj _).map (lin_shr _))) (.const _)
  (this _).xor ((this _).map (lin_shl _))
theorem T_bit (L : Lv) (κ v n a) {z} (h : z < 64) : (L.T κ v n a).toNat.testBit z = (L.sy v (TowerProofs.OracleLayers.gath κ ((z + 64 * a) / 2 ^ 5 + 2 ^ 10 * n))).toNat.testBit (z % 32) := by
  have : ∀ i, (L.sy v i).toNat < 2 ^ 32 := fun i => by
    unfold Lv.sy; split; swap; decide
    dsimp only; split; exact Nat.and_lt_two_pow _ (by decide); generalize v _ = x; have := x.toNat_lt; simp [Nat.shiftRight_eq_div_pow]; omega
  by_cases u : z < 32
  · simp [Lv.T, Nat.testBit_mod_two_pow _ 64, show ¬ 32 ≤ z by omega, show (z + 64 * a) / 2 ^ 5 = 2 * a by omega, Nat.mod_eq_of_lt u, -Nat.reducePow]
  · simp [Lv.T, Nat.testBit_mod_two_pow _ 64, show 32 ≤ z by omega, show (z + 64 * a) / 2 ^ 5 = 2 * a + 1 by omega, show z % 32 = z - 32 by omega, h, Nat.testBit_lt_two_pow ((this _).trans_le (Nat.pow_le_pow_right two_pos (show 32 ≤ z by omega))), -Nat.reducePow]
/-- item, table and the Keccak outputs of the lanes l, as rows read them -/
def asg (y v : List U) (l : List (List U)) (j : ℕ) : U := [y, v, l.flatMap (kec 12 · |>.take 4)][j % 3]!.getD (j / 3) 0
theorem asg0 (y v l i) : asg y v l (3 * i) = y.getD i 0 ∧ asg y v l (3 * i + 1) = v.getD i 0 := by simp [asg, Nat.mul_add_div]
theorem asg2 (y v) {k} (h : k < 4) : ∀ (l : List (List U)) p x, l[p]? = some x → asg y v l (3 * (4 * p + k) + 2) = (kec 12 x).getD k 0 := by
  have n : ∀ x, ((kec 12 x).take 4).length = 4 := fun x => by simp [kec, Words.keccakU, Words.length_keccakP]
  simp only [asg, Nat.mul_add_mod, Nat.mul_add_div three_pos]; intro l
  induction l with | nil => nofun | cons a l i => ?_
  rintro (_ | p) x e
  · cases e; exact (getD_append _ _ _ _ (by rw [n]; omega)).trans (by simp [h])
  · exact (getD_append_right _ _ _ _ (by rw [n]; omega)).trans ((congrArg (getD _ · 0) (by rw [n]; omega)).trans (i p x e))
end ReadStatement.InnerProofs

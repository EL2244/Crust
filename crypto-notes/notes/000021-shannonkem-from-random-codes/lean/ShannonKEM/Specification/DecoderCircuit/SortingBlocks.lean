import ShannonKEM.Specification.DecoderCircuit.SortingSymbols
/-! This file gives circuits, with bounds on their cost, for the step in which the message decoder
sorts the inner blocks by reliability. The theorem `sureV` computes the reliability of a block from
the metrics of its symbols, and `order` sorts `n ≤ 32` blocks in decreasing order of a 15-bit value
at a cost of at most `121 * n ^ 2`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting Sum
variable {X : Type} {W : Wires X} {h n M : ℕ}
/-- How many numbers below `n` lie in an interval. -/
theorem between : ∀ n a b : ℕ, (cn fun y : Fin n => a ≤ y ∧ y < b) = min b n - min a n
  | 0, _, _ => by rw [cn_nil]; omega
  | n + 1, a, b => by
    rw [cn_succ, cn_congr (q := fun y : Fin n => a - 1 ≤ y ∧ y < b - 1) fun y => by rw [Fin.val_succ]; omega, between n, Fin.val_zero]
    split <;> omega
/-- The `k`th least metric is at most `y` exactly if at least `k` symbols have a metric of at most
`y`. -/
theorem kth_le (h0 : 0 < h) {s : Symbol h → ℕ} (bd : ∀ a, s a ≤ M) {k : ℕ} (hk : k ≤ 2) (y : ℕ) : kthMetric s k ≤ y ↔ k ≤ cn fun a => s a ≤ y :=
  ⟨fun q => Nat.le_trans (kth_spec (Nat.le_trans hk (cn_two (a := fun _ => 1) (b := 0) (fun e => absurd (congrFun e ⟨0, h0⟩) (by decide : (1 : Bit) ≠ 0)) (bd _) (bd _)))).2
    (cn_inj (fun a => a) (fun _ _ => id) fun _ w => Nat.le_trans w q), fun q => (kth_spec q).1⟩
/-- The cost of a block's reliability. The circuit counts the values `y < s0` for which exactly one
symbol has a metric of at most `y`. -/
theorem sureV {s0 : ℕ} (ok : 0 < h ∧ M < 2 ^ 15 ∧ s0 < 2 ^ 15) {s : X → Symbol h → ℕ} (hs : ∀ a, Num 15 W (s · a)) (bd : ∀ x a, s x a ≤ M) :
    Cost (s0 * (2 ^ h * (h * 2 + 63) + h * 8 + 39)) W (vec (bnum 15 fun x => reliability s0 (s x))) := by
  obtain ⟨_, rfl, e, e', e1, e2⟩ := equiv_fin (Symbol h)
  have i (x y) := cn_bij e e' e1 e2 fun a => s x a ≤ y
  have t : 2 < 2 ^ (h + 1) := Nat.pow_lt_pow_right (a := 2) (m := 1) (by decide) (by omega)
  have lt (p : Fin (Nat.card (Symbol h)) → Prop) : cn p < 2 ^ (h + 1) := Nat.lt_of_le_of_lt (cn_le _) (by rw [size_sy]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  simp only [reliability, ← between]
  refine (cnv s0 _ fun y => Cost.bind (cnv (L := h + 1) _ (fun b x => s x (e b) ≤ y) fun b => (lessv (numc y) (hs (e b)) fun x => ⟨by omega, by have := bd x (e b); omega⟩).not.congr fun x => Nat.not_lt) fun V _ q =>
    (B1.op And (lessv (numc 0) (hasV q) fun x => ⟨by omega, lt _⟩) (lessv (hasV q) (numc 2) fun x => ⟨lt _, t⟩)).congr fun x => ?_).le (Nat.mul_le_mul_left _ ?_)
  · rw [← i, kth_le ok.1 (bd x) (by omega), ← Nat.not_le (a := kthMetric _ 2), kth_le ok.1 (bd x) (by omega)]; omega
  · rw [size_sy, show 15 * 4 + 1 + (h + 1) * 2 = h * 2 + 63 by omega]; omega
/-- A circuit sorts the inner blocks by decreasing `key` and names each of them by a unit vector. -/
theorem order (hn : n ≤ 32) {key : X → Fin n → ℕ} (hk : ∀ i, Num 15 W (key · i)) (bd : ∀ x i, key x i < 2 ^ 15) : ∃ σ : X → Fin n → Fin n,
    (∀ x, (∀ p q, σ x p = σ x q → p = q) ∧ ∀ p q, p < q → key x (σ x q) ≤ key x (σ x p)) ∧ Cost (n * (n * 121)) W (ent fun x i p => bit (σ x p = i)) := by
  have lt {p q : Fin n → Prop} (w : ∀ i, p i → q i) (a) (x : q a) (y : ¬ p a) : cn p < cn q := by
    have u := cn_split q p
    have v : cn p ≤ cn fun j => p j ∧ q j := cn_inj (fun a => a) (fun _ _ => id) fun i z => ⟨z, w i z⟩
    have := cn_one (p := fun j => ¬ p j ∧ q j) ⟨y, x⟩
    omega
  let rk (x) (i : Fin n) : Fin n := ⟨cn fun j => key x i < key x j ∨ key x i = key x j ∧ j < i, Nat.lt_of_lt_of_eq (lt (fun _ _ => trivial) i trivial (by omega)) cn_true⟩
  have mono (x i j) (h : key x i < key x j ∨ key x i = key x j ∧ j < i) : rk x j < rk x i := lt (fun _ _ => by omega) j h (by omega)
  have inj (x i j) (h : rk x i = rk x j) : i = j := by
    have a := mono x i j; have b := mono x j i
    rw [h] at a b; omega
  obtain ⟨σ, e⟩ := axiomOfChoice fun x => axiomOfChoice fun q : Fin n => Finite.surjective_of_injective (f := (rk x)) (inj x) q
  refine ⟨σ, fun x => ⟨fun p q h => (e x p).symm.trans (h ▸ e x q), fun p q h => Nat.le_of_not_lt fun w => ?_⟩, (Cost.all _ fun i =>
    (cnv (L := 6) n _ fun j => ltv 15 _ _ (fun _ => j < i) W (hk i) (hk j) (fun x => ⟨bd .., bd ..⟩) (.const _)).bind fun V _ t => Cost.vec fun p : Fin n =>
      (B1.op (fun u v => ¬ u ∧ ¬ v) (lessv (a := fun x => rk x i) (hasV t) (numc p) fun x => by omega) (lessv (b := fun x => rk x i) (numc p) (hasV t) fun x => by omega)).congr fun x =>
        ⟨fun w => inj x _ _ ((e x p).trans (by omega)), fun w => by rw [← w, e]; omega⟩).le ?_⟩
  · have := mono x _ _ (.inl w)
    rw [e, e] at this; omega
  · rw [Nat.card_fin]; exact Nat.mul_le_mul_left _ (by omega)
end ShannonKEM.ReedSolomon

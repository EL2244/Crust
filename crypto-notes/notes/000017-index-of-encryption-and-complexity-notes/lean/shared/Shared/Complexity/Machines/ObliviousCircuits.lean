import Shared.Complexity.DataMovement.BigO
import Shared.Complexity.Machines.ObliviousWindows

/-!
# The simulation on windows has small circuits

Copying three blocks out of `3 b` costs `O(b)` gates for each cell. With `k` levels of blocks, where `k` is a constant,
`b ^ k` steps therefore cost `O(b ^ (k + 2))` gates.
-/

noncomputable section
namespace Complexity.Oblivious

variable {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] {m n T B b : α → ℕ}

theorem uProj_entry {f : ∀ a, X a → Fin (n a) → F2} {i : α → ℤ} (hn : PTime e n) (hi : PTime e i) (hf : UProj e f) :
    UProj e fun a x => entry (f a x) (i a) := by
  unfold entry
  ptime

theorem uCircO_innerProduct {f g : ∀ a, Fin (n a) → X a → F2} (hn : PTime e n)
    (hf : UProj (ext e fun a => Fin (n a)) fun p x => f p.1 p.2 x)
    (hg : UProj (ext e fun a => Fin (n a)) fun p x => g p.1 p.2 x) : UCircO e (fun a x => ∑ i, f a i x * g a i x) n :=
  (UCirc.sum_univ (Y := fun _ => F2) (s := fun _ => 1) (f := fun a i x => f a i x * g a i x) (.const _) (.fin hn)
    (UProj.op (op := fun _ u v => u * v) (.const _) hf hg)).bigO.of_le_mul 2 fun a => by
      rw [Fintype.card_fin, len_F2]
      omega

variable {Q K Γ : Type} [Fintype Q] [Coded Q] [Fintype K] [Coded K] [Fintype Γ] [Coded Γ]

/-- A window is computed bit by bit. -/
theorem uCircO_window {f : ∀ a, X a → Window Q K Γ (n a)} (hn : PTime e n) (s : α → ℕ)
    (h : UCircO (ext e fun a => K × Track Q Γ × Fin (n a)) (fun p x => f p.1 x p.2.1 p.2.2.1 p.2.2.2) fun p => s p.1) :
    UCircO e f fun a => n a * (s a + 1) :=
  ((UCircO.pi (f := fun a x (j : K × Track Q Γ × Fin (n a)) => f a x j.1 j.2.1 j.2.2) (by ptime) s h).outputs
    (fun a y κ t (i : Fin (n a)) => y (κ, t, i)) (by ptime)).of_le_mul (Fintype.card K * Fintype.card (Track Q Γ))
      fun a => by simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc, le_refl]

theorem uCircO_add (hn : PTime e n) : UCircO e (fun a (x : Window Q K Γ (n a) × Window Q K Γ (n a)) => x.1 + x.2) n := by
  refine (uCircO_window hn (fun _ => 1) ?_).of_le_mul 2 fun a => by omega
  simp only [Pi.add_apply]
  exact (UProj.op (op := fun _ u v => u + v) (.const _) (by ptime) (by ptime)).bigO

theorem uCircO_shift {d : α → ℤ} (hm : PTime e m) (hn : PTime e n) (hB : PTime e B) (hd : PTime e d) :
    UCircO e (fun a (x : (K → Fin (B a) → F2) × Window Q K Γ (n a)) => shift (m a) (d a) x.1 x.2)
      fun a => m a * (B a + 1) := by
  refine uCircO_window hm B ?_
  simp only [shift]
  exact uCircO_innerProduct hB.weaken (by ptime) (by ptime [uProj_entry])

theorem uCircO_locate (hT : PTime e T) (hn : PTime e n) (hB : PTime e B) :
    UCircO e (fun a (x : Window Q K Γ (n a)) => locate (T a) (B a) x) fun a => B a * (n a + 1) := by
  refine ((UCircO.pi (f := fun a (x : Window Q K Γ (n a)) (j : K × Fin (B a)) => locate (T a) (B a) x j.1 j.2)
    (by ptime) n ?_).outputs (fun a y κ (β : Fin (B a)) => y (κ, β)) (by ptime)).of_le_mul (Fintype.card K)
      fun a => by simp only [Fintype.card_prod, Fintype.card_fin, mul_assoc, le_refl]
  simp only [locate]
  exact uCircO_innerProduct hn.weaken (by ptime) (by ptime)

theorem uCircO_advance {F : ∀ a, Window Q K Γ (3 * T a) → Window Q K Γ (3 * T a)} (hT : PTime e T) (hn : PTime e n)
    (hB : PTime e B) (le : ∀ a, 3 * T a ≤ n a) (hF : UCircO e F fun a => (n a + 1) * (B a + 1)) :
    UCircO e (fun a (x : Window Q K Γ (n a)) => advance (T a) (B a) (F a) x) fun a => (n a + 1) * (B a + 1) := by
  have three : PTime e fun a => 3 * T a := by ptime
  have long (a) : n a * (B a + 1) ≤ (n a + 1) * (B a + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have cells (a) : n a ≤ (n a + 1) * (B a + 1) := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (long a)
  have located := (uCircO_locate (Q := Q) (K := K) (Γ := Γ) hT hn hB).mono (t := fun a => (n a + 1) * (B a + 1))
    fun a => (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have copied := ((uCircO_shift (Q := Q) (K := K) (Γ := Γ) three hn hB hT.natCastInt).mono
    fun a => (Nat.mul_le_mul_right _ (le a)).trans (long a)).comp (located.prodMk UProj.id.bigO)
  have changes := ((uCircO_add three).mono fun a => (le a).trans (cells a)).comp ((hF.comp copied).prodMk copied)
  have back := ((uCircO_shift hn three hB hT.natCastInt.negInt).mono long).comp (located.prodMk changes)
  exact (((uCircO_add hn).mono cells).comp (UProj.id.bigO.prodMk back)).congr fun _ _ => rfl

variable [DecidableEq Q] [DecidableEq Γ]

/-- Circuits with `O(s)` gates that make `T` steps are written in polynomial time. -/
def Rule.HasCircuits (R : Rule Q K Γ) (e : α → Tree) (T s : α → ℕ) : Prop :=
  ∃ F : ∀ a, Window Q K Γ (3 * T a) → Window Q K Γ (3 * T a), UCircO e F s ∧ ∀ a, R.Simulates (T a) (F a)

/-- One more level of blocks multiplies the steps and the gates by `b`. -/
theorem Rule.HasCircuits.mul {R : Rule Q K Γ} (h : R.HasCircuits e T fun a => T a * b a * b a) (hT : PTime e T)
    (hb : PTime e b) (posT : ∀ a, 0 < T a) (pos : ∀ a, 0 < b a) :
    R.HasCircuits e (fun a => T a * b a) fun a => T a * b a * b a * b a := by
  obtain ⟨F, circuits, simulates⟩ := h
  have hn : PTime e fun a => 3 * (T a * b a) := by ptime
  have expand (a) : (3 * (T a * b a) + 1) * (3 * b a + 1) = 9 * (T a * b a * b a) + 3 * (T a * b a) + 3 * b a + 1 := by ring
  have step := uCircO_advance (B := fun a => 3 * b a) hT hn (by ptime)
    (fun a => Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right _ (pos a))) (circuits.mono fun a => by rw [expand]; omega)
  refine ⟨fun a => (advance (T a) (3 * b a) (F a))^[b a], ?_, fun a => (simulates a).iterate (b a)⟩
  refine (UCircO.iterate (Y := fun a => Window Q K Γ (3 * (T a * b a))) hb (by ptime)
    (fun a j => (advance (T a) (3 * b a) (F a))^[j]) (fun a => (3 * (T a * b a) + 1) * (3 * b a + 1)) UProj.id
    ((step.pull Sigma.fst ptree_ext).inputs (fun _ x => Prod.snd x) UProj.id.snd)
    fun a j x => Function.iterate_succ_apply' ..).of_le_mul 17 fun a => ?_
  have := pos a
  have := Nat.le_mul_of_pos_left (b a) (posT a)
  have := Nat.le_mul_of_pos_right (T a * b a) (pos a)
  rw [expand, mul_comm (b a), ← mul_assoc 17]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Rule.hasCircuits (R : Rule Q K Γ) (hb : PTime e b) (pos : ∀ a, 0 < b a) (k : ℕ) :
    R.HasCircuits e (fun a => b a ^ k) fun a => b a ^ (k + 2) := by
  simp only [pow_succ]
  induction k with
  | zero =>
    obtain ⟨F, simulates⟩ := R.exists_simulates_one
    simp only [pow_zero]
    exact ⟨fun _ => F, .fixed F, fun _ => simulates⟩
  | succ k ih => simpa only [pow_succ] using ih.mul (hb.powConst k) hb (fun a => Nat.pow_pos (pos a)) pos

end Complexity.Oblivious

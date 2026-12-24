import Vrf.Hash.SelfSalt.Proof.Lists
/-! Honest proofs verify, and the sizes. -/
namespace Vrf.Hash.SelfSalt
open Classical Common
variable {V : Type} {f : ℕ → V → V → V} {x : ℕ → V} {n : ℕ} (h : ∀ t < n, f (t + 1) (x (t + 1)) (x (t + 2)) = x t)
include h
theorem fill_honest (i k) (l : i + k ≤ n) :
    fill (M := Id) f i k (x (i + k)) (x (i + k + 1)) = (List.range' i (k + 2)).map x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fill_succ, show i + (k + 1) = i + k + 1 from rfl, h (i + k) (by omega), ih (by omega),
      show k + 1 + 2 = k + 2 + 1 from rfl, List.range'_concat (n := k + 2), List.map_append]
    exact congrArg (fun s => List.map x (List.range' i (k + 2)) ++ [x s]) (by omega)
theorem follow_honest [DecidableEq V] (l : List ℕ) (i) (a : i + (l.length + l.sum) ≤ n) :
    follow (M := Id) f i (x i) (x (i + 1)) (proofs x i l) = some ((List.range' (i + 2) (l.length + l.sum)).map x) := by
  induction l generalizing i with
  | nil => rfl
  | cons k l ih =>
    simp only [List.length_cons, List.sum_cons] at a ⊢
    cases k with
    | zero =>
      rw [proofs, follow_next, if_pos (h i (by omega)), ih (i + 1) (by omega),
        show l.length + 1 + (0 + l.sum) = l.length + l.sum + 1 by omega, List.range'_succ]; rfl
    | succ k =>
      have := fill_honest h i (k + 2) (by omega)
      rw [proofs, follow_jump, show i + k + 2 = i + (k + 2) from rfl, show i + k + 3 = i + (k + 2) + 1 from rfl, this,
        if_pos (by simp [List.range'_succ]), ih (i + (k + 2)) (by omega),
        show l.length + 1 + (k + 1 + l.sum) = k + 2 + (l.length + l.sum) by omega,
        ← List.range'_append_1 (s := i + 2), List.range'_succ, List.range'_succ, show i + 2 + (k + 2) = i + (k + 2) + 2 by omega,
        List.map_append]
      rfl
omit h
theorem correct : Correct := by
  intro w _ Msg H N ρ y z l
  obtain ⟨u, v, c, e, n, s⟩ := fill_spec (step (M := Id) H ρ) 0 (N + 1) y z
  have k : chain (M := Id) H N ρ y z = u :: v :: c := e
  simp only [k]
  refine ⟨by simp [n], fun a => ?_⟩
  have hh := (history_iff (0 : Str w)).1 (by simpa using (s []).2 trivial : History (step (M := Id) H ρ) 0 u v c)
  simp only [Nat.zero_add, n] at hh
  refine (follow_honest (x := fun s => (u :: v :: c).getD s 0) hh l 0 (by omega)).trans (congrArg some ?_)
  refine List.ext_getElem (by simp; omega) fun i p q => ?_
  have : i < c.length := by simp at q; omega
  simp [Nat.add_comm 2 i, this]

theorem be_length (n a : ℕ) : (be n a).length = n := by simp [be]
theorem be4_inj {a b : Fin (2 ^ 32)} (h : be 4 a = be 4 b) : a = b := by
  have := a.2; have := b.2
  simp [be, List.range_succ, Fin.ext_iff] at h
  omega
theorem bytes_inj {w : ℕ} {k k' : Key w} (h : k.bytes = k'.bytes) : k = k' := by
  obtain ⟨h, c⟩ := List.append_inj h (by simp)
  obtain ⟨a, b⟩ := List.append_inj h (by simp)
  cases k; cases k'; rw [Key.mk.injEq]; exact ⟨List.ofFn_inj.1 a, List.ofFn_inj.1 b, List.ofFn_inj.1 c⟩
theorem sizes : Sizes := by
  refine ⟨fun _ => by simp [Move.bytes], fun _ _ _ => by simp [Move.bytes], fun _ => by simp [Key.bytes], fun w p p' h => ?_⟩
  cases p <;> cases p' <;> simp only [Point.bytes, List.cons.injEq] at h
  · obtain ⟨h, d⟩ := List.append_inj h.2 (by simp [be_length])
    obtain ⟨h, c⟩ := List.append_inj h (by simp [be_length])
    obtain ⟨a, b⟩ := List.append_inj h (by simp)
    rw [List.ofFn_inj.1 a, be4_inj b, List.ofFn_inj.1 c, List.ofFn_inj.1 d]
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · obtain ⟨h, d⟩ := List.append_inj h.2 (by simp [be_length, Key.bytes])
    obtain ⟨h, -⟩ := List.append_inj h (by simp [be_length, Key.bytes])
    obtain ⟨h, c⟩ := List.append_inj h (by simp [be_length, Key.bytes])
    obtain ⟨a, b⟩ := List.append_inj h (by simp [Key.bytes])
    rw [bytes_inj a, be4_inj b, List.ofFn_inj.1 c, d]
end Vrf.Hash.SelfSalt

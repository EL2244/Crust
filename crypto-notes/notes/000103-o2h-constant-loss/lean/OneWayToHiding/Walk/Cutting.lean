import OneWayToHiding.Walk.Blocks

/-! # Cutting her circuit into blocks

Start a new block after each query, and whenever the current one is full. Each new block follows operations of cost at least `h`,
so a circuit of cost less than `n h` needs at most `n` blocks. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Function
variable {a b : ℕ}

namespace Blocks
variable (A : Attacker a b) (h : ℕ)

/-- At most `h` of her gates and accesses. -/
def IsBlock (C : Circuit a b A.Qubit) : Prop :=
  C.length ≤ h ∧ ∀ o ∈ C, o ∈ A.circuit ∧ ((∃ g, o = .gate g) ∨ ∃ m, o = .access m)

/-- The circuit `C` consists of `k` finished blocks, each with the junction after it, and the block `current`. -/
def Cut (C : Circuit a b A.Qubit) (k : ℕ) (current : Circuit a b A.Qubit) : Prop :=
  IsBlock A h current ∧ ∃ (block : ℕ → Circuit a b A.Qubit) (query : ℕ → Junction a b A.Qubit), (∀ i, IsBlock A h (block i)) ∧
    ∀ O side, C.op O side = current.op O side * evolve (fun i => basisMap (Junction.apply O side (query i)) * (block i).op O side) k

theorem isBlock_nil : IsBlock A h [] := by simp [IsBlock]

variable {A h} {C C' current : Circuit a b A.Qubit} {k : ℕ}

theorem isBlock_update {block : ℕ → Circuit a b A.Qubit} (all : ∀ i, IsBlock A h (block i)) (last : IsBlock A h current) (i : ℕ) :
    IsBlock A h (update block k current i) := by
  rw [update_apply]; split_ifs; exacts [last, all i]

theorem Cut.close (cut : Cut A h C k current) (j : Junction a b A.Qubit)
    (next : ∀ O side, C'.op O side = basisMap (Junction.apply O side j) * C.op O side) : Cut A h C' (k + 1) [] := by
  obtain ⟨last, block, query, all, op⟩ := cut
  refine ⟨isBlock_nil A h, update block k current, update query k j, isBlock_update all last, fun O side => ?_⟩
  rw [next, op, Circuit.op_nil, Matrix.one_mul, evolve_succ, update_self, update_self, Matrix.mul_assoc]
  congr 2
  exact evolve_congr fun i hi => by rw [update_of_ne hi.ne, update_of_ne hi.ne]

theorem Cut.pause (cut : Cut A h C k current) : Cut A h C (k + 1) [] := cut.close none (by simp [Junction.apply])

theorem Cut.extend (cut : Cut A h C k current) (room : current.length < h) {o : Operation a b A.Qubit}
    (ho : o ∈ A.circuit ∧ ((∃ g, o = .gate g) ∨ ∃ m, o = .access m)) : Cut A h (C ++ [o]) k (current ++ [o]) := by
  obtain ⟨last, block, query, all, op⟩ := cut
  refine ⟨⟨by rwa [List.length_append], fun o' mem => ?_⟩, block, query, all, fun O side => ?_⟩
  · exact (List.mem_append.1 mem).elim (last.2 o') fun e => List.mem_singleton.1 e ▸ ho
  · rw [Circuit.op_append, Circuit.op_append, op, Matrix.mul_assoc]

theorem exists_cut (pos : 0 < h) (sub : C ⊆ A.circuit) :
    ∃ k current, Cut A h C k current ∧ k * h + current.length ≤ C.cost ⟨h, h, h⟩ := by
  induction C using List.reverseRecOn with
  | nil => exact ⟨0, [], ⟨isBlock_nil A h, fun _ => [], fun _ => none, fun _ => isBlock_nil A h, by simp⟩, by simp⟩
  | append_singleton C o ih =>
    obtain ⟨k, current, cut, cost⟩ := ih fun _ mem => sub (List.mem_append_left _ mem)
    have gate (ho : (∃ g, o = .gate g) ∨ ∃ m, o = .access m) :
        ∃ k current, Cut A h (C ++ [o]) k current ∧ k * h + current.length ≤ Circuit.cost ⟨h, h, h⟩ C + 1 := by
      by_cases room : current.length < h
      · exact ⟨_, _, cut.extend room ⟨sub (by simp), ho⟩, by simp; omega⟩
      · exact ⟨_, _, cut.pause.extend pos ⟨sub (by simp), ho⟩, by simp [add_mul]; omega⟩
    have query (j) (ho : ∀ O side, o.op O side = basisMap (Junction.apply O side j)) :
        ∃ k current, Cut A h (C ++ [o]) k current ∧ k * h + current.length ≤ Circuit.cost ⟨h, h, h⟩ C + h :=
      ⟨_, _, cut.close j (by simp [Circuit.op_append, Circuit.op_cons, ho]), by simp [add_mul]; omega⟩
    rw [Circuit.cost_append]
    cases o with
    | gate g => exact gate (.inl ⟨g, rfl⟩)
    | access m => exact gate (.inr ⟨m, rfl⟩)
    | query w => exact query (some (false, w)) (Operation.op_query · · w)
    | sideQuery w => exact query (some (true, w)) (Operation.op_sideQuery · · w)

end Blocks

theorem Attacker.Fits.nonempty_blocks {A : Attacker a b} {k h n : ℕ} (fits : A.Fits k h n) : Nonempty (Blocks A h n) := by
  have cheap := fits.cost
  obtain ⟨k, current, cut, cost⟩ :=
    Blocks.exists_cut (A := A) (h := h) (Nat.pos_of_ne_zero fun e => by simp [e] at cheap) fun _ => id
  have few : k < n := Nat.lt_of_mul_lt_mul_right (a := h) (by omega)
  have pad (j : ℕ) : ∃ current, Blocks.Cut A h A.circuit (k + j) current := by
    induction j with
    | zero => exact ⟨_, cut⟩
    | succ j ih => exact ⟨_, ih.choose_spec.pause⟩
  obtain ⟨current, last, block, query, all, op⟩ := (by omega : k + (n - 1 - k) = n - 1) ▸ pad (n - 1 - k)
  refine ⟨update block (n - 1) current, query, by omega, fun i => (Blocks.isBlock_update all last i).1,
    fun i => (Blocks.isBlock_update all last i).2, fun O side => ?_⟩
  rw [op, update_self]
  congr 1
  exact evolve_congr fun i hi => by rw [update_of_ne hi.ne]

end OneWayToHiding

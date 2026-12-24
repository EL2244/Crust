import SizeDepth.Speedup.Words

/-!
# Machines with memory

A machine's memory need not be part of the sequence to which the main theorem is applied. A cell holds a word if the word
was put there, initially or by some step, and no later step wrote to the cell. That is a shallow formula in the earlier
contents of the registers (the polynomial `Mem` of Section 10.3), so the registers of each step follow from those of the
earlier steps.
-/

noncomputable section

namespace SizeDepth

open Complexity

/-- The registers of a processor that has one memory for each element of `μ`. -/
inductive Register (μ : Type)
  | state | readAddress (j : μ) | writeAddress (j : μ) | writeData (j : μ)
deriving Fintype

variable {Ω Ω' ι κ ν μ : Type} [Coded ι] [Coded κ] [Coded ν] [DecidableEq ν]

instance [Finite μ] : Finite (Register μ) := have := Fintype.ofFinite μ; inferInstance
instance [Finite μ] : Coded (Register μ) := .ofFinite _

/-- A computation. In each step the processor reads one cell of each memory, renews its registers, and writes one cell of
each memory. -/
structure Computation (μ : Type) where
  /-- `register r k` is the content of the register `r` after `k` steps. -/
  register : Register μ → ℕ → ℕ
  /-- `memory j k a` is the content of the cell `a` of the memory `j` after `k` steps. -/
  memory : μ → ℕ → ℕ → ℕ
  /-- The new registers, given the old ones and the words that were read. -/
  next : (Register μ ⊕ μ → ℕ) → Register μ → ℕ
  register_succ (r k) :
    register r (k + 1) = next (Sum.elim (register · k) fun j => memory j k (register (.readAddress j) k)) r
  memory_succ (j k) :
    memory j (k + 1) = Function.update (memory j k) (register (.writeAddress j) (k + 1)) (register (.writeData j) (k + 1))

/-- **The last write counts.** Here "step 0" stands for the initial content. -/
theorem content_eq_iff {memory : ℕ → ℕ → ℕ} {address data : ℕ → ℕ} {k : ℕ}
    (succ : ∀ i < k, memory (i + 1) = Function.update (memory i) (address (i + 1)) (data (i + 1))) (a v : ℕ) :
    memory k a = v ↔ ∃ i < k + 1, (i = 0 ∧ memory 0 a = v ∨ 0 < i ∧ address i = a ∧ data i = v) ∧
      ∀ later < k + 1, i < later → ¬address later = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ k k.lt_succ_self, Function.update_apply]
    split
    · refine ⟨fun _ => ⟨k + 1, by omega, by omega, by omega⟩, fun ⟨i, _, wrote, last⟩ => ?_⟩
      obtain rfl : i = k + 1 := by have := last (k + 1); omega
      omega
    · rw [ih fun i _ => succ i (by omega)]
      exact exists_congr fun i => ⟨fun ⟨_, wrote, last⟩ => ⟨by omega, wrote, by grind⟩,
        fun ⟨_, wrote, last⟩ => ⟨by grind, wrote, fun later _ => last later (by omega)⟩⟩

namespace Computation

/-- What the processor sees after `k` steps: its registers and the words that it reads. -/
def seen (c : Computation μ) (k : ℕ) : Register μ ⊕ μ → ℕ :=
  Sum.elim (c.register · k) fun j => c.memory j k (c.register (.readAddress j) k)

variable {e : Ω → Tree} {e' : Ω' → Tree} {c : Ω → Computation μ} {x : Ω → ι → Bool} {d g k t H : Ω → ℕ}

/-- The memory is checked from its initial content and the registers of the steps so far. -/
theorem checkable_memory {j : μ} (init : CheckableSeq e (fun ω => (c ω).memory j 0) ν x d g)
    (past : ∀ r, CheckableSeq e (fun ω => upTo (t ω) ((c ω).register r)) ν x d g)
    (hk : BTime e k) (short : HasBits k d) (lt : ∀ ω, k ω < t ω) :
    CheckableSeq e (fun ω => (c ω).memory j (k ω)) ν x d g := by
  refine Definable.congr ?_ fun p => content_eq_iff (address := upTo (t p.1.1) ((c p.1.1).register (.writeAddress j)))
    (data := upTo (t p.1.1) ((c p.1.1).register (.writeData j)))
    (fun i hi => by simp [upTo, Nat.lt_of_le_of_lt hi (lt _), memory_succ]) _ _
  refine .exists_lt (by polytime) (short.succ.comp _) (.and (.or ?_ ?_) (.forall_lt (by polytime) (short.succ.comp _) ?_))
  · exact .and (.of_pdec (by polytime)) init.eq
  · exact .and (.of_pdec (by polytime)) (.and (past _).eq (past _).eq)
  · exact .imp (.of_pdec (by polytime)) (.not (past _).eq)

variable [Finite μ] [Coded μ]

/-- Formulas of depth `O(d)` check the first configuration and the rule for a step. -/
structure IsShallow (e : Ω → Tree) (c : Ω → Computation μ) (x : Ω → ι → Bool) (d : Ω → ℕ) : Prop where
  start (r) : Checkable e (fun ω => (c ω).register r 0) Empty x d fun _ => 0
  init (j) : CheckableSeq e (fun ω => (c ω).memory j 0) Empty x d fun _ => 0
  next (r) : Checkable (ext e fun _ => Register μ ⊕ μ → Binary ℕ) (fun p => (c p.1).next (fun q => (p.2 q).val) r) Empty
    (fun p => x p.1) (fun p => d p.1) fun _ => 0

namespace IsShallow

theorem pull (h : IsShallow e c x d) (φ : Ω' → Ω) (hφ : PTree e' fun ω => e (φ ω)) :
    IsShallow e' (fun ω => c (φ ω)) (fun ω => x (φ ω)) fun ω => d (φ ω) :=
  ⟨fun r => (h.start r).pull φ hφ, fun j => (h.init j).pull φ hφ,
    fun r => (h.next r).pull (fun p : Σ _ : Ω', _ => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => Register μ ⊕ μ → Binary ℕ)⟩

theorem inl (h : IsShallow e c x d) (y : Ω → κ → Bool) : IsShallow e c (fun ω => Sum.elim (x ω) (y ω)) d :=
  ⟨fun r => (h.start r).inl, fun j => Checkable.inl (h.init j), fun r => (h.next r).inl⟩

/-- The registers after `k > 0` steps are checked from the earlier ones: guess what the last step saw, and check each guess
(Lemma 10.5). -/
theorem checkable_step (h : IsShallow e c x d) (hd : PTime e d) (hk : BTime e k) (short : HasBits k d)
    (pos : ∀ ω, ¬k ω = 0) (small : ∀ ω q, (c ω).seen (k ω - 1) q < 2 ^ d ω)
    (past : ∀ r, CheckableSeq e (fun ω => upTo (k ω) ((c ω).register r)) Empty x d fun _ => 0) (r : Register μ) :
    Checkable e (fun ω => (c ω).register r (k ω)) Empty x d fun _ => 0 := by
  have hk' : BTime e fun ω => k ω - 1 := by polytime
  have bound : BTime e fun ω => 2 ^ d ω := by polytime
  have bits : HasBits (fun ω => 2 ^ d ω) d := .of_le_two_pow fun _ => le_rfl
  have earlier (ω) : k ω - 1 < k ω := Nat.sub_one_lt (pos ω)
  have register (r) : Checkable e (fun ω => (c ω).register r (k ω - 1)) Empty x d fun _ => 0 :=
    (Checkable.pull (past r) (fun ω => ⟨ω, ⟨k ω - 1⟩⟩) (PTime.ptree_ext hk')).congr fun ω => (ite_eq_left (earlier ω)).symm
  have read (j) : Checkable e (fun ω => (c ω).seen (k ω - 1) (.inr j)) Empty x d fun _ => 0 :=
    (checkable_memory (h.init j) past hk' (short.of_le fun ω => (earlier ω).le) earlier).comp (register (.readAddress j))
      bound bits fun ω => small ω (.inl _)
  refine (Checkable.comp_all (F := fun ω seen => (c ω).next seen r) (f := fun ω => (c ω).seen (k ω - 1)) (h.next r)
    (Sum.rec register read) bound bits small).congr fun ω => ?_
  rw [seen, ← register_succ, Nat.sub_one_add_one (pos ω)]

/-- **The speedup for a machine with memory.** If the words have `d ≥ log H` bits, then the registers during the first `H⁴`
steps are checked by formulas in which a path passes `O(H d²)` nodes and sums over `O(H³ d³)` bits. -/
theorem speedup (h : IsShallow e c x d) (hH : BTime e H) (hd : PTime e d) (pos : ∀ ω, 0 < H ω) (log : ∀ ω, H ω ≤ 2 ^ d ω)
    (small : ∀ ω q, ∀ k < H ω ^ 4, (c ω).seen k q < 2 ^ d ω) (r : Register μ) :
    CheckableSeq e (fun ω => upTo (H ω ^ 4) ((c ω).register r)) SumVariable x (fun ω => H ω * (d ω + 1) ^ 2)
      fun ω => H ω ^ 3 * (d ω + 1) ^ 3 := by
  refine Checkable.recursion (v := fun ω => (c ω).register) hH hd pos log (fun ω r => small ω (.inl r)) (fun r => ?_) r
  refine .branch (Q := fun p => p.1.2.val = 0) (by polytime) ?_ ?_
  · have first := (h.start r).pull (e' := sub (sub (ext e fun _ => Binary ℕ) fun p => p.2.val < H p.1 ^ 4) (·.1.2.val = 0))
      (fun p => p.1.1.1) (by ptree)
    exact (first.inl (y := fun p => history (c p.1.1.1).register p.1.1.2.val)).congr fun p =>
      congrArg ((c p.1.1.1).register r) p.2
  · have later := h.pull (e' := sub (sub (ext e fun _ => Binary ℕ) fun p => p.2.val < H p.1 ^ 4) fun p => ¬p.1.2.val = 0)
      (fun p => p.1.1.1) (by ptree)
    exact (later.inl fun p => history (c p.1.1.1).register p.1.1.2.val).checkable_step (k := fun p => p.1.1.2.val)
      (by polytime) (by polytime) ((((HasBits.of_le_two_pow log).pow 4).comp _).of_le fun p => p.1.2.le) (fun p => p.2)
      (fun p q => small _ q _ ((Nat.sub_le ..).trans_lt p.1.2)) checkable_history r

end IsShallow

end Computation

end SizeDepth

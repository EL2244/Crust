import EKEX.Processor.Selector

/-! # Writing a classical machine from the back to the front

Every operation writes to new wires, so the number of wires grows no faster than the number of gates. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
variable {n k a q g a' q' g' s : ℕ} {α β σ μ ι : Type}

/-- At most `a` accesses, `q` queries, and `g` operations in all. A request for a key counts as 2²⁶ more. -/
def AtMost (ops : List (ClassicalOperation n k ι)) (a q g : ℕ) : Prop :=
  (ops.countP fun | .access .. => true | _ => false) ≤ a ∧ (ops.countP fun | .step (.hash ..) => true | _ => false) ≤ q ∧
    ops.length + 2 ^ 26 * (ops.countP fun | .step (.key ..) => true | _ => false) ≤ g

theorem AtMost.append {ops ops' : List (ClassicalOperation n k ι)} (h : AtMost ops a q g) (h' : AtMost ops' a' q' g') :
    AtMost (ops ++ ops') (a' + a) (q' + q) (g' + g) := by
  simp only [AtMost, List.countP_append, List.length_append] at *; omega

/-- The rest of a machine computes `r` from the bits `A` of some data `x`, with `g` operations and new wires. The relation `P` says which wires go with
which data. Each bit in `A` is on one of the first `m` wires. -/
def DecidesFrom (A : Set (α → F2)) (a q g : ℕ) (r : Hash → Keys n → Memory k → α → Bool) : Prop :=
  ∀ (N m : ℕ) (P : (Fin N → Bool) → α → Prop), (∀ f ∈ A, ∃ i : Fin N, i.val < m ∧ ∀ z x, P z x → z i = F2.toBool (f x)) → m + g ≤ N →
    ∃ (ops : List (ClassicalOperation n k (Fin N))) (out : Fin N), AtMost ops a q g ∧
      ∀ H keys memory z x, P z x → ClassicalOperation.run H ops keys memory z out = r H keys memory x

theorem DecidesFrom.gates {A B : Set (α → F2)} {r : Hash → Keys n → Memory k → α → Bool} (h : DecidesFrom B a q g r) (gates : AddGates A s B) :
    DecidesFrom A a q (g + s) r := by
  induction gates generalizing g with
  | start => exact h
  | @gate s B f f' op _ hf hf' ih =>
    rw [add_comm s, ← add_assoc]
    refine ih fun N m P held room => ?_
    obtain ⟨i, -, hi⟩ := held f hf
    obtain ⟨j, -, hj⟩ := held f' hf'
    let gate (x y : Bool) := F2.toBool (op (F2.ofBool x) (F2.ofBool y))
    let new : Fin N := ⟨m, by omega⟩
    obtain ⟨ops, out, few, runs⟩ := h N (m + 1) (fun z' x => ∃ z, P z x ∧ z' = update z new (gate (z i) (z j))) (by
      rintro f (rfl | old)
      · exact ⟨new, m.lt_succ_self, fun _ x ⟨z, p, e⟩ => by simp [e, gate, hi z x p, hj z x p]⟩
      · obtain ⟨l, early, hl⟩ := held f old
        exact ⟨l, by omega, fun _ x ⟨z, p, e⟩ => by rw [e, update_of_ne (Fin.ne_of_lt early), hl z x p]⟩) (by omega)
    refine ⟨[ClassicalOperation.step (.gate gate i j new)] ++ ops, out, AtMost.append (a := 0) (q := 0) (by simp [AtMost]) few, ?_⟩
    exact fun H keys memory z x p => runs H keys memory _ x ⟨z, p, rfl⟩

variable [Bits α] [Bits β]

/-- The same from all bits of the data. -/
def Decides (a q g : ℕ) (r : Hash → Keys n → Memory k → α → Bool) : Prop := DecidesFrom (inputs α) a q g r

namespace Decides
variable {r : Hash → Keys n → Memory k → α → Bool}

theorem mono (h : Decides a q g r) (le : a ≤ a' ∧ q ≤ q' ∧ g ≤ g') : Decides a' q' g' r :=
  fun N m P held room => let ⟨ops, out, few, runs⟩ := h N m P held (by omega); ⟨ops, out, by unfold AtMost at *; omega, runs⟩

theorem congr {r' : Hash → Keys n → Memory k → α → Bool} (h : Decides a q g r) (same : ∀ H keys m x, r H keys m x = r' H keys m x) : Decides a q g r' :=
  (funext₂ fun H keys => funext₂ (same H keys)) ▸ h

theorem output {f : α → Bool} (wire : IsProj f) : Decides (n := n) (k := k) 0 0 0 fun _ _ _ => f := fun _ _ _ held _ =>
  let ⟨i, _, hi⟩ := held _ (wire ())
  ⟨[], i, by simp [AtMost], fun _ _ _ z x p => (hi z x p).trans (F2.toBool_ofBool _)⟩

theorem circuit (h : Decides a q g r) {F : β → α} (hF : HasCirc F s) : Decides a q (g + s) fun H keys m x => r H keys m (F x) := by
  obtain ⟨s', le, B, gates, outputs⟩ := hF
  refine mono (DecidesFrom.gates (g := g) (fun N m P held room => ?_) gates) ⟨le_rfl, le_rfl, by omega⟩
  obtain ⟨ops, out, few, runs⟩ := h N m (fun z y => ∃ x, P z x ∧ y = F x) (fun f hf => by
    obtain ⟨i, early, hi⟩ := held (fun x => f (F x)) (by
      obtain ⟨j, rfl⟩ | ⟨c, rfl⟩ := hf
      exacts [outputs j, gates.subset (.inr ⟨c, rfl⟩)])
    exact ⟨i, early, fun z _ ⟨x, p, e⟩ => e ▸ hi z x p⟩) room
  exact ⟨ops, out, few, fun H keys memory z x p => runs H keys memory z _ ⟨x, p, rfl⟩⟩

/-- An operation that reads some bits of the data, and writes its result to new wires. -/
theorem operation [Fintype σ] [Fintype μ] {r : Hash → Keys n → Memory k → α × (μ → Bool) → Bool} (h : Decides a q g r)
    {source : α → σ → Bool} (reads : IsProj source) (op : ∀ {N}, (σ → Fin N) → (μ ↪ Fin N) → ClassicalOperation n k (Fin N))
    (effect : Hash → Keys n → Memory k → (σ → Bool) → Keys n × Memory k × (μ → Bool)) (counts : ∀ {N} i o, AtMost [@op N i o] a' q' g')
    (wide : Fintype.card μ ≤ g')
    (does : ∀ {N} i o H rest keys m z, ClassicalOperation.run H (@op N i o :: rest) keys m z =
      ClassicalOperation.run H rest (effect H keys m (z ∘ i)).1 (effect H keys m (z ∘ i)).2.1 (extend o (effect H keys m (z ∘ i)).2.2 z)) :
    Decides (a + a') (q + q') (g + g') fun H keys m x =>
      r H (effect H keys m (source x)).1 (effect H keys m (source x)).2.1 (x, (effect H keys m (source x)).2.2) := by
  intro N m P held room
  choose i _ hi using fun j : σ => held _ (reads ⟨j, ()⟩)
  let o : μ ↪ Fin N := ⟨fun j => ⟨m + Fintype.equivFin μ j, by omega⟩, fun _ _ e => (Fintype.equivFin μ).injective (Fin.ext (by simpa using e))⟩
  obtain ⟨ops, out, few, runs⟩ := h N (m + Fintype.card μ) (fun z' y => ∃ z, P z y.1 ∧ z' = overwrite o y.2 z) (by
    have old (f) (hf : f ∈ inputs α) : ∃ l : Fin N, l.val < m + Fintype.card μ ∧
        ∀ z' (y : α × (μ → Bool)), (∃ z, P z y.1 ∧ z' = overwrite o y.2 z) → z' l = F2.toBool (f y.1) := by
      obtain ⟨l, early, hl⟩ := held f hf
      exact ⟨l, by omega, fun _ y ⟨z, p, e⟩ => by
        rw [e, overwrite_of_notMem _ _ _ (by rintro ⟨j, rfl⟩; exact Nat.not_lt.2 (Nat.le_add_right _ _) early), hl z _ p]⟩
    rintro f (⟨j | ⟨j, ⟨⟩⟩, rfl⟩ | ⟨c, rfl⟩)
    · exact old _ (.inl ⟨j, rfl⟩)
    · exact ⟨o j, Nat.add_lt_add_left (Fin.is_lt _) m, fun _ y ⟨z, _, e⟩ => e ▸ (overwrite_apply ..).trans (F2.toBool_ofBool _).symm⟩
    · exact old _ (.inr ⟨c, rfl⟩)) (by omega)
  refine ⟨[op i o] ++ ops, out, (counts i o).append few, fun H keys memory z x p => ?_⟩
  rw [List.singleton_append, does, show z ∘ i = source x from funext fun j => (hi j z x p).trans (F2.toBool_ofBool _)]
  exact runs _ _ _ _ _ ⟨z, p, rfl⟩

theorem access {r : Hash → Keys n → Memory k → α × Cell → Bool} (h : Decides a q g r) {port : α → Port k → Bool} (reads : IsProj port) :
    Decides (a + 1) q (g + 64) fun H keys m x => r H keys (m.access (port x)).2 (x, (m.access (port x)).1) :=
  (h.operation (a' := 1) (q' := 0) (g' := 64) reads .access (fun _ keys m y => (keys, (m.access y).2, (m.access y).1)) (by simp [AtMost])
    (by simp) fun _ _ _ _ _ _ _ => rfl).mono (by simp)

theorem query {r : Hash → Keys n → Memory k → α × Block → Bool} (h : Decides a q g r) {input : α → Block} (reads : IsProj input) :
    Decides a (q + 1) (g + 1088) fun H keys m x => r H keys m (x, H (input x)) :=
  (h.operation (a' := 0) (q' := 1) (g' := 1088) reads (fun i o => .step (.hash i o)) (fun H keys m y => (keys, m, H y)) (by simp [AtMost])
    (by simp) fun _ _ _ _ _ _ _ => rfl).mono (by simp)

theorem test {r : Hash → Keys n → Memory k → α × (Option (Fin 512) → Bool) → Bool} (h : Decides a q g r) (j : Fin n) :
    Decides a q (g + 2 ^ 27) fun H keys m x => r H (keys.after j fun _ => true) m (x, keys.answer j fun _ => true) :=
  (h.operation (a' := 0) (q' := 0) (g' := 2 ^ 27) (.const fun _ : Fin 2 => true) (fun i o => .step (.key j i o))
    (fun _ keys m y => (keys.after j y, m, keys.answer j y))
    (by simp [AtMost]) (by simp) fun _ _ _ _ _ _ _ => rfl).mono (by simp)

/-- At most `a` accesses, `q` queries, `g` operations and `w` wires. -/
def _root_.EKEX.ClassicalMachine.Bounded (M : ClassicalMachine k α n) (a q g w : ℕ) : Prop :=
  M.accesses ≤ a ∧ M.queries ≤ q ∧ M.steps.length + 2 ^ 26 * M.requests ≤ g ∧ M.wires ≤ w

/-- A machine from the rules. Two extra wires hold the constants. -/
theorem machine (h : Decides a q g r) (table : Memory k) : ∃ M : ClassicalMachine k α n, M.table = table ∧
    M.Bounded a q (g + 1) (2 + len α + g) ∧ ∀ H x keys, M.strategy H x keys = if r H keys table x then 1 else 0 := by
  obtain ⟨e⟩ : Nonempty (Bool ⊕ Idx α ↪ Fin (2 + len α)) := Embedding.nonempty_of_card_le (by simp [card_idx])
  obtain ⟨u, early⟩ : ∃ u : Bool ⊕ Idx α ↪ Fin (2 + len α + g), ∀ j, (u j).val < 2 + len α := ⟨e.trans (Fin.castAddEmb g), fun j => (e j).2⟩
  obtain ⟨ops, out, few, runs⟩ := h _ (2 + len α) (fun z x => ∀ j, z (u j) = Sum.elim id (qubits x) j) (by
    rintro f (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨u (.inr j), early _, fun _ _ p => p _⟩, ⟨u (.inl (F2.toBool c)), early _, fun _ _ p => p _⟩]) le_rfl
  let one : ClassicalOperation n k _ := .step (.gate (fun _ _ => true) out out (u (.inl true)))
  have few := AtMost.append (ops := [one]) (a := 0) (q := 0) (g := 1) (by simp [AtMost, one]) few
  refine ⟨⟨⟨_, extend u Sum.getRight? fun _ => none, [one] ++ ops, out⟩, table⟩, rfl,
    ⟨(List.countP_congr fun op _ => by cases op <;> rfl).trans_le few.1,
      (List.countP_congr fun op _ => by rcases op with (_ | _ | _) | _ <;> rfl).trans_le few.2.1,
      (congrArg (_ + 2 ^ 26 * ·) (List.countP_congr fun op _ => by rcases op with (_ | _ | _) | _ <;> rfl)).trans_le few.2.2, le_rfl⟩,
    fun H x keys => congrArg (fun b : Bool => if b then (1 : ℝ) else 0) (runs H keys table _ x ?_)⟩
  rintro ((_ | _) | j) <;> simp [Eve.start, u.injective.extend_apply]
  rfl

end Decides
end EKEX.Unrolling

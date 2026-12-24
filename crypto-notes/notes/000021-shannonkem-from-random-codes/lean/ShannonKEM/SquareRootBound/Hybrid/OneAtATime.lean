import ShannonKEM.SquareRootBound.Trial.OneInstance
/-!
# One syndrome at a time

Beside a uniform matrix stand `l` uniform columns. We turn them into syndromes one after the other. In
each step the other columns can be computed from the matrix, so a distinguisher for all `l` syndromes
gives one for a single syndrome.
-/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {B Ω X α α' β : Type} {t l G G0 : ℕ} {bx : Ω → (B → Bit) → Prop} [Fintype α] [Fintype α']
  [Fintype β] {v : ℕ → ℚ}

/-- The syndrome `(u, 0) + C v` of the vector `e = (u, v)`. -/
def syndromeUnder (C : Table (α ⊕ α') β) (e : OfWeight (α ⊕ β) t) : α ⊕ α' → Bit :=
  fun i => Sum.elim (e.1 ∘ inl) (fun _ => 0) i + C i ⬝ᵥ (e.1 ∘ inr)

/-- The matrix `C` with the further columns `U`. -/
def appendColumns (C : Table (α ⊕ α') β) (U : Fin l → α ⊕ α' → Bit) : Table (α ⊕ α') (β ⊕ Fin l) :=
  fun i => Sum.elim (C i) fun n => U n i

/-- For every `j`, a distinguisher of cost at most `G` that accepts a uniform input with probability
at most `u j` accepts with probability at most `u (j + 1)` when the extra column is instead the
syndrome of a uniform vector of weight `t`. -/
def NoDistinguisherGains (bx : Ω → (B → Bit) → Prop) (α α' β : Type) [Fintype β] (t G : ℕ)
    (u : ℕ → ℚ) : Prop :=
  ∀ G' ≤ G, ∀ g : Augmented (α ⊕ α') β → ℚ, Distinguisher bx G' g →
    ∀ j, avg g ≤ u j → acceptsSyndrome t g ≤ u (j + 1)

theorem avg_appendColumns (w : Table (α ⊕ α') (β ⊕ Fin l) → ℚ) :
    avg w = avg fun C => avg fun u => w (appendColumns C u) := by
  rw [← avg_prod fun p : _ × _ => w (appendColumns p.1 p.2)]
  exact (avg_inv (fun p : _ × _ => appendColumns p.1 p.2) (fun M => (fun i => M i ∘ inl, fun n i => M i (inr n)))
    (fun _ => rfl) (fun M => funext₂ fun i x => by cases x <;> rfl) w).symm

namespace OneAtATime

/-- The cost of appending columns, each of which is on the wires or is the syndrome of a fixed vector. -/
theorem cost_columns {W : Wires X} {C : X → Table (α ⊕ α') β} (matrix : HasM W C)
    (U : X → Fin l → α ⊕ α' → Bit)
    (known : ∀ n, HasV W (fun x => U x n) ∨ ∃ e : OfWeight (α ⊕ β) t, ∀ x, U x n = syndromeUnder (C x) e) :
    Cost (l * ((Nat.card α + Nat.card α') * (Nat.card β * 2 + 1))) W (ent fun x => appendColumns (C x) (U x)) := by
  have entry (n i) : C1 (Nat.card β * 2 + 1) W fun x => U x n i := by
    rcases known n with given | ⟨e, same⟩
    · exact (given i).c1
    · exact (C1.un (Sum.elim (e.1 ∘ inl) (fun _ => 0) i + ·)
        (C1.dot (matrix i) (y := fun _ => e.1 ∘ inr) fun _ => .const _)).congr
          fun x => (congrFun (same x) i).symm
  have columns := Cost.ent (M := U) entry
  rw [Nat.card_fin, Nat.card_sum] at columns
  exact columns.bind (m := 0) fun V old new => .done <| HasM.ent fun
    | i, inl j => old (matrix i j)
    | i, inr n => hasM new n i

variable (t) (w : Table (α ⊕ α') (β ⊕ Fin l) → ℚ)

/-- The mean of `w` when the first `j` columns are syndromes and the others are uniform. -/
def hybrid (j : ℕ) : ℚ :=
  avg fun C => avg fun e : Fin l → OfWeight (α ⊕ β) t => avg fun u : Fin l → α ⊕ α' → Bit =>
    w (appendColumns C fun n => if n.1 < j then syndromeUnder C (e n) else u n)

/-- The distinguisher for step `j` puts its own extra column in place `j`, syndromes before it and uniform
columns after it. -/
def stepTest (j : Fin l) (M : Augmented (α ⊕ α') β) : ℚ :=
  avg fun coins : (Fin l → OfWeight (α ⊕ β) t) × (Fin l → α ⊕ α' → Bit) =>
    w (appendColumns (fun i => M i ∘ some) (Function.update
      (fun n => if n.1 < j.1 then syndromeUnder (fun i => M i ∘ some) (coins.1 n) else coins.2 n)
      j fun i => M i none))

theorem avg_stepTest (j : Fin l) : avg (stepTest t w j) = hybrid t w j := by
  rw [← avg_inv (fun (p : Table (α ⊕ α') β × (α ⊕ α' → Bit)) i (o : Option β) => o.elim (p.2 i) (p.1 i))
    (fun M => (fun i => M i ∘ some, fun i => M i none)) (fun _ => rfl)
    (fun M => funext₂ fun i x => by cases x <;> rfl), avg_prod]
  refine avg_congr fun C => ?_
  unfold stepTest
  rw [avg_comm, avg_prod]
  refine avg_congr fun e => Eq.symm ((avg_set j _).trans ?_)
  refine avg_congr fun u => avg_congr fun y => congrArg (fun z => w (appendColumns C z)) (funext fun n => ?_)
  by_cases here : n = j <;> simp only [Function.update_apply, here, lt_irrefl, ite_true, ite_false] <;> rfl

variable [Nonempty (OfWeight (α ⊕ β) t)]

theorem acceptsSyndrome_stepTest (j : Fin l) :
    hybrid t w (j + 1) = acceptsSyndrome t (stepTest t w j) := by
  rw [acceptsSyndrome, avg_comm]
  refine avg_congr fun C => ?_
  simp only [stepTest, avg_prod]
  rw [avg_set j, avg_comm]
  refine avg_congr fun own => avg_congr fun e => avg_congr fun u =>
    congrArg (fun z => w (appendColumns C z)) (funext fun n => ?_)
  by_cases here : n = j
  · simp only [Function.update_apply, here, ite_true, Nat.lt_succ_self]
    rfl
  · simp only [Function.update_apply, here, ite_false, show n.1 < j + 1 ↔ n.1 < j.1 by omega]
    rfl

theorem stepTest_distinguisher (distinguisher : Distinguisher bx G w) (j : Fin l) :
    Distinguisher bx (l * ((Nat.card α + Nat.card α') * (Nat.card β * 2 + 1)) + G) (stepTest t w j) := by
  refine distinguisher.comp _ fun coins => cost_columns (t := t) (fun i b => .inl ⟨i, some b, rfl⟩) _
    fun n => ?_
  by_cases here : n = j
  · simp only [Function.update_apply, here, ite_true]
    exact .inl fun i => .inl ⟨i, none, rfl⟩
  by_cases before : n.1 < j.1 <;> simp only [Function.update_apply, here, before, ite_true, ite_false]
  · exact .inr ⟨_, fun _ => rfl⟩
  · exact .inl fun i => .const _

end OneAtATime

open OneAtATime in
/-- **The hybrid argument.** If no single syndrome gains more than one step of the sequence `v`, then
`l` syndromes gain at most `l` steps. -/
theorem hybrid_over_syndromes [Nonempty (OfWeight (α ⊕ β) t)] (H : NoDistinguisherGains bx α α' β t G0 v)
    {w : Table (α ⊕ α') (β ⊕ Fin l) → ℚ} (h : Distinguisher bx G w)
    (hG : l * ((Nat.card α + Nat.card α') * (Nat.card β * 2 + 1)) + G ≤ G0) {s : ℕ} (h0 : avg w ≤ v s) :
    (avg fun C => avg fun e : Fin l → OfWeight (α ⊕ β) t => w (appendColumns C fun n => syndromeUnder C (e n))) ≤
      v (s + l) := by
  have step (j : ℕ) (le : j ≤ l) : OneAtATime.hybrid t w j ≤ v (s + j) := by
    induction j with
    | zero =>
      simpa only [OneAtATime.hybrid, Nat.not_lt_zero, ite_false, avg_const, ← avg_appendColumns, Nat.add_zero]
        using h0
    | succ j ih =>
      exact (acceptsSyndrome_stepTest t w ⟨j, le⟩).trans_le
        (H _ hG _ (stepTest_distinguisher t w h ⟨j, le⟩) (s + j)
          ((avg_stepTest t w ⟨j, le⟩).trans_le (ih (by omega))))
  simpa only [OneAtATime.hybrid, Fin.is_lt, ite_true, avg_const] using step l le_rfl

end ShannonKEM

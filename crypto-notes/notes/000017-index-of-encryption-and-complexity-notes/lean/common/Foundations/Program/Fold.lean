import Foundations.Program.Closure

/-! Finite-state computations as programs. -/

noncomputable section

namespace Pke

open Submodule

variable {α : Type} [Bits α] {S T : ℕ}

/-- A function with values in a finite set of states such that each level set has a program of size `S`. -/
def HasStateProg {Q : Type} [DecidableEq Q] (f : α → Q) (S : ℕ) : Prop :=
  ∀ q, HasProg (fun x => if f x = q then 1 else 0) S

/-- The bit-valued functions of the input that factor through the state `st`. -/
private def readouts {X Q : Type} (st : X → Q) : Set (X → F2) := Set.range fun (φ : Q → F2) x => φ (st x)

private theorem spans_readouts_const {Q : Type} {st : α → Q} {q₀ : Q} (h : ∀ x, st x = q₀) : Spans (readouts st) S :=
  Spans.one.of_subset_affSpan (by rintro _ ⟨φ, rfl⟩; simpa [h] using const_mem_affSpan (φ q₀))

private theorem Spans.hasProg_readout {Q : Type} {st : α → Q} (h : Spans (readouts st) S) (φ : Q → F2) :
    HasProg (fun x => φ (st x)) (S + 1) := (h.subset (Set.singleton_subset_iff.2 ⟨φ, rfl⟩)).hasProg

/-- A single step, using the indicator of every pair consisting of an old and a new state. -/
private theorem Spans.step {Q : Type} [Fintype Q] [DecidableEq Q] {st : α → Q} {step : Q → α → Q}
    (h : Spans (readouts st) S) (hs : ∀ q, HasStateProg (step q) T) :
    Spans (readouts fun x => step (st x) x) (S + Fintype.card Q * (Fintype.card Q * T)) := by
  have := h.union_mul (Finset.univ : Finset (Q × Q)) (p := fun q x => if st x = q.1 then 1 else 0)
    (fun q _ => subset_affSpan ⟨fun r => if r = q.1 then 1 else 0, rfl⟩) fun q _ => (hs q.1 q.2).spans
  refine (this.of_subset_affSpan ?_).mono (by simp [mul_assoc])
  rintro _ ⟨φ, rfl⟩
  have e : (fun x => φ (step (st x) x)) = ∑ q : Q × Q,
      φ q.2 • ((fun x => if st x = q.1 then 1 else 0) * fun x => if step q.1 x = q.2 then (1 : F2) else 0) := by
    ext x
    simp [Fintype.sum_prod_type]
  beta_reduce
  exact e ▸ sum_mem fun q _ => smul_mem _ _ (subset_affSpan (Or.inr ⟨q, by simp, rfl⟩))

/-- A single transition depending on a bit: for each state, its indicator is multiplied by the bit. -/
private theorem Spans.step_bit {Q : Type} [Fintype Q] {st : α → Q} {b : α → F2} (δ : Q → F2 → Q)
    (h : Spans (readouts st) S) (hb : HasProg b T) :
    Spans (readouts fun x => δ (st x) (b x)) (S + Fintype.card Q * T) := by
  classical
  have := h.union_mul (Finset.univ : Finset Q) (p := fun q x => if st x = q then 1 else 0)
    (fun q _ => subset_affSpan ⟨fun r => if r = q then 1 else 0, rfl⟩) fun q _ => hb.spans
  refine (this.of_subset_affSpan ?_).mono (by simp)
  rintro _ ⟨φ, rfl⟩
  have e : (fun x => φ (δ (st x) (b x))) = (fun x => φ (δ (st x) 0)) +
      ∑ q, (φ (δ q 0) + φ (δ q 1)) • ((fun x => if st x = q then 1 else 0) * b) := by
    ext x
    simpa using F2.apply_eq (fun c => φ (δ (st x) c)) (b x)
  beta_reduce
  exact e ▸ add_mem (subset_affSpan (Or.inl ⟨fun q => φ (δ q 0), rfl⟩))
    (sum_mem fun q _ => smul_mem _ _ (subset_affSpan (Or.inr ⟨q, by simp, rfl⟩)))

/-- Iteration of steps, each of which costs `c` nodes. -/
private theorem spans_readouts_iterate {Q : Type} {st : ℕ → α → Q} {n c : ℕ} {q₀ : Q} (h0 : ∀ x, st 0 x = q₀)
    (step : ∀ i < n, Spans (readouts (st i)) (i * c) → Spans (readouts (st (i + 1))) (i * c + c)) :
    Spans (readouts (st n)) (n * c) := by
  induction n with
  | zero => exact spans_readouts_const h0
  | succ n ih => exact Nat.succ_mul n c ▸ step n n.lt_succ_self (ih fun i hi => step i (hi.trans n.lt_succ_self))

/-- A program for an arbitrary function of the final state of an `n`-step finite-state computation. -/
theorem HasProg.fold {Q : Type} [Fintype Q] [DecidableEq Q] {st : ℕ → α → Q} {step : ℕ → Q → α → Q} {n : ℕ} {q₀ : Q}
    (h0 : ∀ x, st 0 x = q₀) (hs : ∀ i < n, ∀ q, HasStateProg (step i q) T)
    (e : ∀ i < n, ∀ x, st (i + 1) x = step i (st i x) x) (φ : Q → F2) :
    HasProg (fun x => φ (st n x)) (n * Fintype.card Q * (Fintype.card Q * T + 1) + 1) :=
  ((spans_readouts_iterate h0 fun i hi h => funext (e i hi) ▸ h.step (hs i hi)).hasProg_readout φ).mono
    (by rw [mul_assoc]; gcongr; omega)
/-- The same statement when each step branches on a single bit. -/
theorem HasProg.fold_bit {Q : Type} [Fintype Q] {st : ℕ → α → Q} {δ : ℕ → Q → F2 → Q} {b : ℕ → α → F2} {n : ℕ} {q₀ : Q}
    (h0 : ∀ x, st 0 x = q₀) (hb : ∀ i < n, HasProg (b i) T)
    (e : ∀ i < n, ∀ x, st (i + 1) x = δ i (st i x) (b i x)) (φ : Q → F2) :
    HasProg (fun x => φ (st n x)) (n * Fintype.card Q * (T + 1) + 1) :=
  ((spans_readouts_iterate h0 fun i hi h => funext (e i hi) ▸ h.step_bit _ (hb i hi)).hasProg_readout φ).mono
    (by rw [mul_assoc]; gcongr; omega)
/-- Definition by cases on the value of a state. -/
theorem HasStateProg.cases {Q : Type} [Fintype Q] [DecidableEq Q] {a : α → Q} {f : Q → α → F2}
    (ha : HasStateProg a T) (h : ∀ q, HasProg (f q) S) :
    HasProg (fun x => f (a x) x) (Fintype.card Q * (T + S) + 1) := HasProg.cases_of_indicator ha h
/-- A program for any function of a sum, in a finite commutative monoid, of constants chosen by bits. -/
theorem HasProg.weightedSum {ι G : Type} [AddCommMonoid G] [Fintype G] (s : Finset ι) {b : ι → α → F2} (w : ι → G)
    (h : ∀ i ∈ s, HasProg (b i) T) (φ : G → F2) :
    HasProg (fun x => φ (∑ i ∈ s.filter fun i => b i x = 1, w i)) (s.card * Fintype.card G * (T + 1) + 1) := by
  classical
  have key : Spans (readouts fun x => ∑ i ∈ s.filter fun i => b i x = 1, w i) (s.card * (Fintype.card G * T)) := by
    simp only [Finset.sum_filter]
    induction s using Finset.induction_on with
    | empty => exact spans_readouts_const (q₀ := 0) fun _ => rfl
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
      exact (ih fun j hj => h j (by simp [hj])).step_bit (fun g c => (if c = 1 then w i else 0) + g) (h i (by simp))
  exact (key.hasProg_readout φ).mono (by nlinarith [Nat.zero_le (s.card * Fintype.card G)])
/-- Counting: a program for an arbitrary function of the number of bits equal to one. -/
theorem HasProg.count {ι : Type} (s : Finset ι) {b : ι → α → F2} (h : ∀ i ∈ s, HasProg (b i) T) (φ : ℕ → F2) :
    HasProg (fun x => φ (s.filter fun i => b i x = 1).card) (s.card * (s.card + 1) * (T + 1) + 1) := by
  have := HasProg.weightedSum s (fun _ => (1 : ZMod (s.card + 1))) h fun g => φ g.val
  rw [ZMod.card] at this
  refine this.congr fun x => ?_
  rw [Finset.sum_const, nsmul_one, ZMod.val_natCast_of_lt (Nat.lt_succ_of_le (Finset.card_filter_le _ _))]

end Pke

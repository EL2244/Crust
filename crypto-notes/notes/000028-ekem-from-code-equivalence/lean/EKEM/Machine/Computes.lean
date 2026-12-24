import EKEM.Straight.Basic
import EKEM.Definitions.Assumption
import Shared.Complexity.Circuit.Bool

/-! # Straight-line computations that hash and read tables

A computation takes place in a *situation* `x : X`, which determines the hash function, some large read-only tables and
the bits that are already stored. A value is a function of the situation. `Computes Γ S v t` says that `t` instructions
store the value `v`, starting from the bits `S`.

The rules are justified twice: for classical memory in `Classical`, and for qubits in `Reversible`. In superposition
there are no tables. -/

noncomputable section
namespace EKEM
open Complexity

inductive Mode
  | classical
  | reversible

/-- What a computation can use besides its stored bits. -/
structure Access (X : Type) where
  mode : Mode
  hash : X → Hash
  tables : Set (X → ℕ → Bool)

variable {X α β γ ι : Type} [Bits α] [Bits β] [Bits γ]

/-- The bits of a value. -/
def wires (v : X → β) : Set (X → F2) := Set.range fun j x => bit j (v x)

theorem wires_subset {v : X → β} {S : Set (X → F2)} : wires v ⊆ S ↔ ∀ j, (fun x => bit j (v x)) ∈ S :=
  Set.range_subset_iff

/-- A hash query, with the copying of its question and answer. -/
def hashCost (a b : ℕ) : ℕ := a + solverSteps (.query false a b) + 2 * b

inductive Computes (Γ : Access X) : Set (X → F2) → ∀ {β : Type} [Bits β], (X → β) → ℕ → Prop
  | stored {S} {β : Type} [Bits β] {v : X → β} : wires v ⊆ S → Computes Γ S v 0
  | mono {S s t} {β : Type} [Bits β] {v : X → β} : Computes Γ S v s → s ≤ t → Computes Γ S v t
  | bind {S s t} {α β : Type} [Bits α] [Bits β] {u : X → α} {v : X → β} :
      Computes Γ S u s → Computes Γ (S ∪ wires u) v t → Computes Γ S v (s + t)
  | gates {S t} {α β : Type} [Bits α] [Bits β] {u : X → α} {g : α → β} :
      wires u ⊆ S → HasCirc g t → Computes Γ S (fun x => g (u x)) (5 * t)
  | line {S t} {α β : Type} [Bits α] [Bits β] {u : X → α} {g : α → β} :
      Γ.mode = .classical → wires u ⊆ S → Straight g t → Computes Γ S (fun x => g (u x)) t
  | query {S a} {q : X → Fin a → Bool} (b : ℕ) : a ≤ 2 * maxQuery → b ≤ 2 * maxQuery → wires q ⊆ S →
      Computes Γ S (fun x (j : Fin b) => Γ.hash x (.ofFn (q x)) j) (hashCost a b)
  | entry {S a T} {q : X → Fin a → Bool} : Γ.mode = .classical → a ≤ 1024 → T ∈ Γ.tables → wires q ⊆ S →
      Computes Γ S (fun x => T x (number (.ofFn (q x)))) (a + 1)

namespace Computes
variable {Γ : Access X} {S S' : Set (X → F2)} {u : X → α} {v v' : X → β} {s t : ℕ}

theorem congr (h : Computes Γ S v t) (eq : ∀ x, v x = v' x) : Computes Γ S v' t := funext eq ▸ h

theorem weaken (h : Computes Γ S v t) (sub : S ⊆ S') : Computes Γ S' v t := by
  induction h generalizing S' with
  | stored h => exact .stored (h.trans sub)
  | mono _ le ih => exact (ih sub).mono le
  | bind _ _ ih ih' => exact (ih sub).bind (ih' (Set.union_subset_union_left _ sub))
  | gates h hg => exact .gates (h.trans sub) hg
  | line mode h hg => exact .line mode (h.trans sub) hg
  | query b ha hb h => exact .query b ha hb (h.trans sub)
  | entry mode short hT h => exact .entry mode short hT (h.trans sub)

/-- Compute `u` once. After that it costs nothing. -/
theorem share (hu : Computes Γ S u s) (hv : ∀ S', S ⊆ S' → Computes Γ S' u 0 → Computes Γ S' v t) :
    Computes Γ S v (s + t) :=
  hu.bind (hv _ Set.subset_union_left (.stored Set.subset_union_right))

theorem circuit {g : α → β} (hu : Computes Γ S u s) (hg : HasCirc g t) : Computes Γ S (fun x => g (u x)) (s + 5 * t) :=
  hu.bind (.gates Set.subset_union_right hg)

theorem straight {g : α → β} (hu : Computes Γ S u s) (hg : Straight g t)
    (mode : Γ.mode = .classical := by first | assumption | rfl) : Computes Γ S (fun x => g (u x)) (s + t) :=
  hu.bind (.line mode Set.subset_union_right hg)

theorem free (hu : Computes Γ S u s) (g : α → β) (hg : IsProj g := by fun_prop) : Computes Γ S (fun x => g (u x)) s :=
  hu.circuit (hg.hasCirc (s := 0))

theorem const (c : β) : Computes Γ S (fun _ => c) 0 :=
  (stored (v := fun _ => ()) fun _ ⟨j, _⟩ => Empty.elim j).free fun _ => c

theorem pair (hu : Computes Γ S u s) (hv : Computes Γ S v t) : Computes Γ S (fun x => (u x, v x)) (s + t) :=
  hu.bind <| (hv.weaken Set.subset_union_left).bind (t := 0) <| .stored <|
    wires_subset.2 (Sum.rec (fun j => .inl (.inr ⟨j, rfl⟩)) fun j => .inr ⟨j, rfl⟩)

theorem vector {m : ℕ} {v : X → Fin m → β} (h : ∀ i, Computes Γ S (fun x => v x i) t) : Computes Γ S v (m * t) := by
  induction m with
  | zero => exact ((const Fin.elim0).congr fun _ => Subsingleton.elim _ _).mono (Nat.zero_le _)
  | succ m ih =>
    exact ((((h 0).pair (ih fun i => h i.succ)).free fun p => (Fin.cons p.1 p.2 : Fin (m + 1) → β)).congr
      fun x => Fin.cons_self_tail (v x)).mono (by rw [Nat.succ_mul, Nat.add_comm])

theorem pi [Fintype ι] {v : X → ι → β} (h : ∀ i, Computes Γ S (fun x => v x i) t) :
    Computes Γ S v (Fintype.card ι * t) :=
  ((vector fun i => h ((Fintype.equivFin ι).symm i)).free fun v i => v (Fintype.equivFin ι i)).congr (by simp)

end Computes

/-! ## What a justification of the rules has to supply -/

/-- In the state `m` a machine holds the bits `Has m`, and `Step t m m'` says that `t` instructions lead to `m'`. -/
structure Carries (Γ : Access X) {State : Type} (Has : State → Set (X → F2)) (Step : ℕ → State → State → Prop) :
    Prop where
  refl : ∀ m, Step 0 m m
  trans : ∀ {s t u m m' m''}, Step s m m' → Step t m' m'' → s + t ≤ u → Step u m m''
  keep : ∀ {t m m'}, Step t m m' → Has m ⊆ Has m'
  gate : Γ.mode = .reversible → ∀ {m a b} (op : F2 → F2 → F2), a ∈ Has m → b ∈ Has m →
    ∃ m', Step 5 m m' ∧ (fun x => op (a x) (b x)) ∈ Has m'
  stores : Γ.mode = .classical → ∀ {m t T}, Stores (Has m) t T → ∃ m', Step t m m' ∧ T ⊆ Has m'
  query : ∀ {m a} {q : X → Fin a → Bool} (b : ℕ), a ≤ 2 * maxQuery → b ≤ 2 * maxQuery → wires q ⊆ Has m →
    ∃ m', Step (hashCost a b) m m' ∧ (wires fun x (j : Fin b) => Γ.hash x (.ofFn (q x)) j) ⊆ Has m'
  entry : Γ.mode = .classical → ∀ {m a T} {q : X → Fin a → Bool}, a ≤ 1024 → T ∈ Γ.tables → wires q ⊆ Has m →
    ∃ m', Step (a + 1) m m' ∧ (wires fun x => T x (number (.ofFn (q x)))) ⊆ Has m'

namespace Carries
variable {Γ : Access X} {State : Type} {Has : State → Set (X → F2)} {Step : ℕ → State → State → Prop} {m : State}
  {t : ℕ} {u : X → α} {g : α → β}

theorem line (C : Carries Γ Has Step) (mode : Γ.mode = .classical) (hg : Straight g t) (hu : wires u ⊆ Has m)
    (const : ∀ c, (fun _ => c) ∈ Has m) : ∃ m', Step t m m' ∧ (wires fun x => g (u x)) ⊆ Has m' := by
  obtain ⟨s, le, T, hT, out⟩ := hg
  obtain ⟨T', hT', mem⟩ := hT.substitute u fun _ => comp_mem_of_mem_inputs (wires_subset.1 hu) const
  obtain ⟨m', step, has⟩ := C.stores mode hT'
  exact ⟨m', C.trans step (C.refl _) le, wires_subset.2 fun j => has (mem _ (out j))⟩

theorem gates (C : Carries Γ Has Step) (hg : HasCirc g t) (hu : wires u ⊆ Has m) (const : ∀ c, (fun _ => c) ∈ Has m) :
    ∃ m', Step (5 * t) m m' ∧ (wires fun x => g (u x)) ⊆ Has m' := by
  cases mode : Γ.mode
  · exact C.line mode (.of_circuit hg) hu const
  obtain ⟨s, le, T, hT, out⟩ := hg
  suffices ∃ m', Step (5 * s) m m' ∧ ∀ a ∈ T, (fun x => a (u x)) ∈ Has m' from
    let ⟨m', step, has⟩ := this
    ⟨m', C.trans step (C.refl _) (by omega), wires_subset.2 fun j => has _ (out j)⟩
  clear out le
  induction hT with
  | start => exact ⟨m, C.refl m, fun _ => comp_mem_of_mem_inputs (wires_subset.1 hu) const⟩
  | gate op _ ha hb ih =>
    obtain ⟨m', step, has⟩ := ih
    obtain ⟨m'', step', new⟩ := C.gate mode op (has _ ha) (has _ hb)
    refine ⟨m'', C.trans step step' (by omega), ?_⟩
    rintro c (rfl | hc)
    exacts [new, C.keep step' (has c hc)]

/-- The rules are sound for every machine that carries out the basic steps. -/
theorem computes (C : Carries Γ Has Step) {S : Set (X → F2)} {v : X → β} (h : Computes Γ S v t) (hS : S ⊆ Has m)
    (const : ∀ c, (fun _ => c) ∈ Has m) : ∃ m', Step t m m' ∧ wires v ⊆ Has m' := by
  induction h generalizing m with
  | stored h => exact ⟨m, C.refl m, h.trans hS⟩
  | mono _ le ih => exact (ih hS const).imp fun _ h => ⟨C.trans h.1 (C.refl _) le, h.2⟩
  | bind _ _ ih ih' =>
    obtain ⟨m', step, has⟩ := ih hS const
    exact (ih' (Set.union_subset (hS.trans (C.keep step)) has) fun c => C.keep step (const c)).imp
      fun _ h => ⟨C.trans step h.1 le_rfl, h.2⟩
  | gates h hg => exact C.gates hg (h.trans hS) const
  | line mode h hg => exact C.line mode hg (h.trans hS) const
  | query b ha hb h => exact C.query b ha hb (h.trans hS)
  | entry mode short hT h => exact C.entry mode short hT (h.trans hS)

end Carries

end EKEM

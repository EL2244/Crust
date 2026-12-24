import Shared.Complexity.PolyTime.Calculus.Matrix
import Choiceless.Tests.Programming.Loops
import Choiceless.Tests.Ordered.Configurations
/-! A choiceless program can run a polynomial-time Turing machine on any string that terms can describe. It keeps the
configuration as one set of small numbers, so each step adds only one active object. -/
namespace Choiceless.Tests
open Finset HF
open Complexity (TuringMachine PolyDecidable)
open Complexity.TuringMachine (inputCell)
noncomputable section

variable {τ : Vocabulary} {V A ι : Type} [Finite ι]

/-! ## Keeping finitely many sets of numbers in one -/

/-- The number that stands for the pair `(f, i)`. -/
def slot (f : ι) (i : ℕ) : ℕ := Finite.equivFin ι f + Nat.card ι * i

theorem slot_lt {f : ι} {i B : ℕ} (h : i < B) : slot f i < Nat.card ι * B :=
  (finProdFinEquiv (⟨i, h⟩, Finite.equivFin ι f)).2.trans_eq (mul_comm ..)

theorem slot_inj {f g : ι} {i j : ℕ} (h : slot f i = slot g j) : f = g ∧ i = j := by
  have le {f g : ι} {i j : ℕ} (h : slot f i = slot g j) : j ≤ i :=
    not_lt.1 fun lt => (slot_lt (f := f) lt).not_ge (h ▸ Nat.le_add_left ..)
  obtain rfl := (le h).antisymm (le h.symm)
  exact ⟨(Finite.equivFin ι).injective (Fin.ext (Nat.add_right_cancel h)), rfl⟩

theorem ExpressibleNat.slot {i : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → ℕ} (f : ι) (hi : ExpressibleNat i) :
    ExpressibleNat fun 𝔄 α => slot f (i 𝔄 α) := .add (.const _) (.mul (.const _) hi)

open Classical in
def store (B : ℕ) (C : ι → ℕ → Prop) : HF A :=
  set (((range (Nat.card ι * B)).filter fun j => ∃ f, ∃ i < B, j = slot f i ∧ C f i).image num)

def Stored (X : HF A) (f : ι) (i : ℕ) : Prop := num (slot f i) ∈ X.elems

theorem stored_store {B i : ℕ} {C : ι → ℕ → Prop} {f : ι} (lt : i < B) : Stored (store B C : HF A) f i ↔ C f i := by
  simp only [Stored, store, elems_set, mem_image, num_inj, exists_eq_right, mem_filter, mem_range]
  refine ⟨fun ⟨_, g, j, _, e, h⟩ => ?_, fun h => ⟨slot_lt lt, f, i, lt, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := slot_inj e
  exact h

theorem elems_store (B : ℕ) (C : ι → ℕ → Prop) : (store B C : HF A).elems ⊆ (num (Nat.card ι * B)).elems := by
  rw [store, elems_set, elems_num]
  exact image_subset_image (@filter_subset _ _ (_) _)

/-- The atoms, the numbers up to `N` and `n` sets of smaller numbers lie in a small transitive set. -/
theorem exists_small_domain [Fintype A] {N : ℕ} (X : ℕ → HF A) (hX : ∀ j, (X j).elems ⊆ (num N).elems) (n : ℕ) :
    ∃ D : Set (HF A), IsDomain D ∧ (∀ j < n, X j ∈ D) ∧ D.ncard ≤ Fintype.card A + (N + 2) + n := by
  let D : Finset (HF A) := univ.image atom ∪ (range (N + 2)).image num ∪ (range n).image X
  have mem (x) : x ∈ (D : Set (HF A)) ↔ (∃ a, atom a = x) ∨ (∃ i < N + 2, num i = x) ∨ ∃ j < n, X j = x := by
    simp only [mem_coe, D, mem_union, mem_image, mem_range, mem_univ, true_and, or_assoc]
  have number (i) (lt : i < N + 2) : num i ∈ (D : Set (HF A)) := (mem _).2 (.inr (.inl ⟨i, lt, rfl⟩))
  refine ⟨D, ⟨D.finite_toSet, fun y hy x hx => ?_, fun a => (mem _).2 (.inl ⟨a, rfl⟩), number 1 (by omega)⟩,
    fun j lt => (mem _).2 (.inr (.inr ⟨j, lt, rfl⟩)), ?_⟩
  · obtain ⟨a, rfl⟩ | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ := (mem y).1 hy
    · simp at hx
    · obtain ⟨i, _, rfl⟩ := mem_num.1 hx; exact number i (by omega)
    · obtain ⟨i, _, rfl⟩ := mem_num.1 (hX j hx); exact number i (by omega)
  · unfold D
    grw [Set.ncard_coe_finset, card_union_le, card_union_le, card_image_le, card_image_le, card_image_le]
    simp

/-! ## The simulation -/

/-- One round: start the machine on `x`, or take a step. The bound on its time is `T`. -/
def simulate (M : TuringMachine) (x : List Bool) (T : ℕ) (X : HF A) : HF A :=
  store (x.length + 2 * T + 2) fun (f : Feature M) i =>
    X = 0 ∧ Initial T f i ∨ Next x (x.length + 2 * T + 2) (Stored X) f i

theorem stored_simulate (M : TuringMachine) (x : List Bool) {T t : ℕ} (le : t ≤ T) (f : Feature M) (i : ℕ)
    (lt : i < x.length + 2 * T + 2) :
    Stored ((simulate M x T)^[t + 1] (0 : HF A)) f i ↔ features T (M.run x t) f i := by
  induction t generalizing f i with
  | zero =>
    have empty (f : Feature M) (i : ℕ) : ¬Stored (0 : HF A) f i := by simp [Stored]
    simpa [simulate, stored_store lt, Next, Reads, empty] using initial_iff x T f i
  | succ t ih =>
    specialize ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize (simulate M x T)^[t + 1] (0 : HF A) = X at ih
    have started : X ≠ 0 := fun e => by simpa [Stored, e] using (ih (.state _) 0 (by omega)).2 rfl
    have input := M.inputHead_le x t
    have heads := M.natAbs_head_le x t
    rw [simulate, stored_store lt, or_iff_right fun h => started h.1]
    exact next_iff ih (by omega) (fun k => ⟨((M.run x t).head k + T).toNat, by have := heads k; omega⟩) f lt

/-- Terms give the length and the bits of the string `w 𝔄`. -/
structure ExpressibleString (w : FinStructure τ → List Bool) : Prop where
  length {V : Type} : ExpressibleNat fun 𝔄 (_ : V → HF 𝔄.Elem) => (w 𝔄).length
  bit {V : Type} (v : V) : ExpressibleProp fun 𝔄 α => (w 𝔄).getD (α v).elems.card false = true

theorem inputCell_eq_iff (x : List Bool) (i : ℕ) (b : Option Bool) :
    inputCell x i = b ↔ b = none ∧ (i = 0 ∨ x.length < i) ∨
      ∃ j < x.length, i = j + 1 ∧ b ≠ none ∧ (x.getD j false = true ↔ b = some true) := by
  obtain _ | j := i
  · cases b <;> simp [inputCell]
  by_cases h : j < x.length
  · obtain _ | _ | _ := b <;> grind [inputCell]
  · grind [inputCell]

variable {w : FinStructure τ → List Bool}

theorem expressible_simulate (M : TuringMachine) (hw : ExpressibleString w) (c : ℕ) :
    Expressible fun 𝔄 α => simulate M (w 𝔄) (((w 𝔄).length + 2) ^ c) (α ()) := by
  unfold simulate store
  express [hw.length, ExpressibleNat.slot, ExpressibleProp.eq]
  all_goals
    cases ‹Feature M› <;> simp only [Initial, Next, Reads, After, Stored, inputCell_eq_iff] <;>
      express [hw.length, hw.bit, ExpressibleNat.slot]

/-- **A polynomial-time property of a string that terms can describe is definable in CPT.** -/
theorem definable_of_string (hw : ExpressibleString w) (short : ∃ q : Polynomial ℕ, ∀ 𝔄, (w 𝔄).length = q.eval 𝔄.size)
    {L : Set (List Bool)} (hL : PolyDecidable L) : Definable {𝔄 | w 𝔄 ∈ L} := by
  classical
  obtain ⟨M, c, hM⟩ := (Complexity.polyTime_iff_outputs (g := fun x => [decide (x ∈ L)])).1 (by polytime)
  obtain ⟨P, hP⟩ := exists_loop (next := fun 𝔄 => simulate M (w 𝔄) (((w 𝔄).length + 2) ^ c))
    (done := fun _ X => Stored X (.state none : Feature M) 0) (yes := fun _ X => Stored X (.printed : Feature M) 0)
    (expressible_simulate M hw c) (by unfold Stored; express []) (by unfold Stored; express [])
  obtain ⟨q, short⟩ := short
  obtain ⟨r, bound⟩ : ∃ r : Polynomial ℕ, ∀ 𝔄, let T := ((w 𝔄).length + 2) ^ c
      𝔄.size + (Nat.card (Feature M) * ((w 𝔄).length + 2 * T + 2) + 2) + (T + 3) ≤ r.eval 𝔄.size :=
    ⟨.X + (Nat.card (Feature M) * (q + 2 * (q + 2) ^ c + 2) + 2) + ((q + 2) ^ c + 3), by simp [short]⟩
  refine ⟨P, r, fun 𝔄 => ?_⟩
  specialize hM (w 𝔄); specialize hP 𝔄; specialize bound 𝔄
  dsimp only at bound
  generalize ((w 𝔄).length + 2) ^ c = T at hM hP bound
  -- The loop ends when the machine has halted, after some `t ≤ T` steps.
  obtain ⟨_ | t, le, done, halts, accepts, few⟩ := hP (T + 1) ((stored_simulate M _ le_rfl _ 0 (by omega)).2 hM.1)
  · simp [Stored] at done
  have describes := stored_simulate (A := 𝔄.Elem) M (w 𝔄) (show t ≤ T by omega)
  have output := TuringMachine.Outputs.unique (M := M) (t := t) ⟨(describes _ 0 (by omega)).1 done, rfl⟩ hM
  -- Until then the register holds sets of small numbers.
  obtain ⟨D, hD, values, small⟩ := exists_small_domain (N := Nat.card (Feature M) * ((w 𝔄).length + 2 * T + 2))
    (fun j => (simulate M (w 𝔄) T)^[j] (0 : HF 𝔄.Elem))
    (by rintro (_ | j); exacts [by simp, by rw [Function.iterate_succ_apply']; exact elems_store ..]) (T + 3)
  refine ⟨⟨⟨_, by omega, halts⟩, ?_⟩, ?_⟩
  · exact (Set.ncard_le_ncard (few D hD fun j _ => values j (by omega)) hD.finite).trans (small.trans bound)
  · rw [accepts, describes _ 0 (by omega)]
    simp [features, output]

end
end Choiceless.Tests

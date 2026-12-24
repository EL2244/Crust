import PolynomialFactoring.Algorithm.Keys

/-!
# Parts of tuples

The length and the entries of a tuple are implicit functions, and so is the key of each of its parts.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Classical

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {F : ∀ a, Family (K a)}
  {W i j m n : α → ℕ} {f : ∀ a, List (K a) → List (K a)} {P : ∀ a, List (K a) → Prop}

/-- An implicit function of the tuples of a family. -/
abbrev TupleFun (e : α → Tree) (F : ∀ a, Family (K a)) (W : α → ℕ) (φ : ∀ a, List (K a) → K a) : Prop :=
  ImplicitFun e (fun a => (F a).tuples (W a)) (fun a => (F a).key (W a)) φ

/-- An implicit property of the tuples of a family. -/
abbrev TuplePred (e : α → Tree) (F : ∀ a, Family (K a)) (W : α → ℕ) (P : ∀ a, List (K a) → Prop) : Prop :=
  ImplicitPred e (fun a => (F a).tuples (W a)) (fun a => (F a).key (W a)) P

/-- An implicit map from tuples to tuples. -/
structure TupleMap (e : α → Tree) (F : ∀ a, Family (K a)) (W : α → ℕ) (f : ∀ a, List (K a) → List (K a)) : Prop where
  mem : ∀ a, ∀ u ∈ (F a).tuples (W a), f a u ∈ (F a).tuples (W a)
  key : TupleFun e F W fun a u => (F a).key (W a) (f a u)

namespace TupleMap

variable (h : TupleMap e F W f)
include h

theorem key_eq {a : α} {u v : List (K a)} (hu : u ∈ (F a).tuples (W a)) (hv : v ∈ (F a).tuples (W a)) :
    (F a).key (W a) (f a u) = (F a).key (W a) v ↔ f a u = v := (h.key.set.injOn a).eq_iff (h.mem a u hu) hv

theorem comp {φ : ∀ a, List (K a) → K a} (hφ : TupleFun e F W φ) : TupleFun e F W fun a u => φ a (f a u) :=
  let ⟨_, _, hg, value⟩ := hφ
  (h.key.eval hg).congr fun a u hu => value a _ (h.mem a u hu)

theorem preimage (hP : TuplePred e F W P) : TuplePred e F W fun a u => P a (f a u) := ⟨h.comp hP.indicator⟩

theorem image (hP : TuplePred e F W P) : TuplePred e F W fun a u => ∃ v ∈ (F a).tuples (W a), P a v ∧ f a v = u :=
  (hP.exists_eq h.key hP.set.self).congr fun _ _ hu =>
    exists_congr fun _ => and_congr_right fun hv => and_congr_right' (h.key_eq hv hu)

/-- The number of tuples with the property `P` that `f` takes to `u`. -/
theorem count [∀ a, DecidablePred (P a)] (hP : TuplePred e F W P) :
    TupleFun e F W fun a u => (#(((F a).tuples (W a)).filter fun v => P a v ∧ f a v = u) : K a) :=
  ((h.key.restrict hP).fiberCard hP.set.self).congr fun a u hu => by
    rw [filter_filter, filter_congr fun v hv => and_congr_right' (h.key_eq hv hu)]

end TupleMap

namespace ImplicitFamily

variable (h : ImplicitFamily e F W)
include h

/-- Any computable function of the length. -/
theorem of_length {c : ∀ p : Σ _ : α, ℕ, K p.1} (hc : PTime (ext e fun _ => ℕ) c) :
    TupleFun e F W fun a u => c ⟨a, u.length⟩ :=
  (ImplicitFun.sum_range h.tuples h.width.succ
    ((h.weaken.tuples.const hc).mul (h.weaken.entry_of_length PTime.var PTime.var))).congr fun a u hu => by
    simp [Nat.lt_succ_of_le (Family.length_le hu)]

theorem length : TupleFun e F W fun a u => (u.length : K a) :=
  h.of_length (PTime.natCast h.weaken.field.add h.weaken.field.mul PTime.var)

theorem length_eq (hn : PTime e n) : TuplePred e F W fun a u => u.length = n a :=
  h.length.test (c := fun a l => l = n a) (fun _ _ => Family.length_le_card) (PDec.eq PTime.var hn.weaken)

theorem entry (hi : PTime e i) : TupleFun e F W fun a u => u.getD (i a) 0 := by
  have inside :=
    h.length.test (c := fun a l => i a < l) (fun _ _ => Family.length_le_card) (PDec.ltNat hi.weaken PTime.var)
  refine (inside.ite (ImplicitFun.sum_range h.tuples h.width.succ (h.weaken.entry_of_length hi.weaken PTime.var))
    h.tuples.zero).congr fun a u hu => ?_
  by_cases lt : i a < u.length <;> simp [lt, Nat.lt_succ_of_le (Family.length_le hu)]

/-- The `n` entries from the place `i` on. -/
theorem segment (hi : PTime e i) (hn : PTime e n) : TupleMap e F W fun a u => (u.drop (i a)).take (n a) := by
  refine ⟨fun a u hu => Family.mem_tuples_of_sublist hu ((List.take_sublist ..).trans (List.drop_sublist ..)), ?_⟩
  have terms :=
    ((h.weaken.tuples.const h.weaken.multiplier).pow PTime.var).mul (h.weaken.entry (hi.weaken.addNat PTime.var))
  have top :=
    h.of_length (PTime.pow h.weaken.field.mul h.weaken.multiplier (hn.weaken.minNat (PTime.var.subNat hi.weaken)))
  exact ((ImplicitFun.sum_range h.tuples hn terms).add top).congr fun a u _ => by simp [Family.key, tupleKey_take]

theorem take (hn : PTime e n) : TupleMap e F W fun a u => u.take (n a) := h.segment (.const 0) hn

theorem drop (hi : PTime e i) : TupleMap e F W fun a u => u.drop (i a) :=
  ⟨fun _ _ hu => Family.mem_tuples_of_sublist hu (List.drop_sublist ..),
    (h.segment hi h.width).key.congr fun a u hu => by
      rw [List.take_of_length_le ((List.drop_sublist ..).length_le.trans (Family.length_le hu))]⟩

theorem segment_append (hi : PTime e i) (hn : PTime e n) (hf : TupleMap e F W f) :
    TupleFun e F W fun a u => (F a).key (W a) ((u.drop (i a)).take (n a) ++ f a u) :=
  have shift :=
    h.of_length (PTime.pow h.weaken.field.mul h.weaken.multiplier (hn.weaken.minNat (PTime.var.subNat hi.weaken)))
  ((h.segment hi hn).key.add (shift.mul (hf.key.sub h.tuples.one))).congr fun a u _ => by
    simp [Family.key, tupleKey_append]

/-- Leaving out `n` entries, from the place `i` on. -/
theorem skip (hi : PTime e i) (hn : PTime e n) : TupleMap e F W fun a u => u.take (i a) ++ u.drop (i a + n a) :=
  ⟨fun a u hu => Family.mem_tuples_of_sublist hu (by
    simpa using (List.drop_sublist (n a) (u.drop (i a))).append_left (u.take (i a))),
    h.segment_append (.const 0) hi (h.drop (hi.addNat hn))⟩

/-- Copying an entry to the front. -/
theorem copy (hi : PTime e i) : TupleMap e F W fun a u => (u.drop (i a)).take 1 ++ u.take (W a - 1) :=
  ⟨fun a u hu => Family.mem_tuples_of_subset hu
    (List.append_subset.2 ⟨((List.take_sublist ..).trans (List.drop_sublist ..)).subset, List.take_subset ..⟩)
    (by have := h.pos a; simp only [List.length_append, List.length_take]; omega),
    h.segment_append hi (.const 1) (h.take h.width.pred)⟩

end ImplicitFamily

end PolynomialFactoring

import QuantumSponge.Circuit.Trees
import QuantumSponge.Search

/-! # Reading, writing and searching the registers of the paths -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable {P : Type} [Scale P] {X α : P → Type} [∀ p, Bits (α p)] {r b c : P → ℕ}

/-- The records of the tree T(ω), with the contents of their registers, are cheap. -/
structure KnowsCells (e : ∀ p, X p → α p) (ω : ∀ p, X p → Cells (r p) (b p) (c p)) : Prop where
  mem : ∀ p x {k}, k ∈ tree (ω p x) ↔ Live (ω p x) k
  shape : KnowsTree e fun p x => tree (ω p x)
  hidden : Held e (onTree fun p x => tree (ω p x)) fun p x k => num (ω p x k).1
  label : Held e (onTree fun p x => tree (ω p x)) fun p x k => optionCode (ω p x k).2

namespace KnowsCells
variable {e : ∀ p, X p → α p} {ω ω' : ∀ p, X p → Cells (r p) (b p) (c p)} {q : ∀ p, X p → Path (r p)} (K : KnowsCells e ω)
include K

theorem blank {p x k} (h : k ∉ tree (ω p x)) : ω p x k = (0, none) := by_contra fun ne => h ((K.mem p x).2 (live_of_ne ne))

theorem readHidden (h : Locates e (fun p x => tree (ω p x)) q) : Cheap e fun p x => (ω p x (q p x)).1 :=
  Held.cheap (K.shape.listed.pick (K.shape.is h) K.hidden fun _ _ out => by rw [K.blank out]; exact num_zero_word)

theorem readLabel (h : Locates e (fun p x => tree (ω p x)) q) : Scalar e fun p x => optionCode (ω p x (q p x)).2 :=
  K.shape.listed.pick (K.shape.is h) K.label fun _ _ out => by rw [K.blank out]; rfl

/-- Writing to the registers of one path. Its vertex stays if they are not blank or if it has a child. -/
theorem write (h : Locates e (fun p x => tree (ω p x)) q) (same : ∀ p x k, k ≠ q p x → ω p x k = ω' p x k)
    (parent : ∀ p x, Live (ω' p x) (q p x).dropLast) (mem : ∀ p x {k}, k ∈ tree (ω' p x) ↔ Live (ω' p x) k)
    (small : ∀ p x, #(tree (ω' p x)) ≤ rows p) (hidden : Scalar e fun p x => num (ω' p x (q p x)).1)
    (label : Scalar e fun p x => optionCode (ω' p x (q p x)).2) : KnowsCells e ω' := by
  have others (p x k) (ne : k ≠ q p x) : k ∈ tree (ω p x) ↔ k ∈ tree (ω' p x) := by
    rw [K.mem, mem]
    exact ⟨(·.change (same p x) (parent p x) ne), (·.change (fun k ne => (same p x k ne).symm) ((K.mem p x).1 (h.parent_mem p x)) ne)⟩
  have will : Test e fun p x => q p x ∈ tree (ω' p x) := by
    refine (h.isRoot.or (((hidden.eq (.numeral 0)).and (label.eq (.numeral 0))).not.or
      (K.shape.listed.any ((K.shape.is h).not.and (K.shape.isChild h))))).congr fun p x _ => ?_
    beta_reduce
    rw [mem p x (k := q p x), live_iff]
    refine or_congr_right (or_congr (not_congr ?_) (exists_congr fun k => and_congr_left fun hk => (others p x k hk.1).trans (mem p x)))
    rw [Prod.ext_iff]
    exact and_congr num_eq_zero_iff (optionCode_inj (g' := none))
  obtain ⟨shape, move⟩ := K.shape.change h others (fun p x => (mem p x).2 (.inl rfl))
    (fun p x _ _ hk pre => (mem p x).2 (((mem p x).1 hk).prefix pre)) small will
  exact ⟨mem, shape, move K.hidden hidden fun p x k _ ne => by rw [same p x k ne],
    move K.label label fun p x k _ ne => by rw [same p x k ne]⟩

/-- The simulator's search. The only candidate is the first path that holds the inner part, or for an inverse query the last. -/
theorem search {Ω S : P → Type} (C : ∀ p, Iteration (Word (r p)) (Ω p) (S p) (Word (c p))) {z : ∀ p, X p → Ω p ⊕ S p}
    (forward : Test e fun p x => (z p x).isLeft = true) (initial : Test e fun p x => (C p).Initial (z p x))
    (sought : Scalar e fun p x => num ((C p).sought (z p x))) :
    (Locates e (fun p x => tree (ω p x)) fun p x => ((C p).search (z p x) fun k => (ω p x k).2).getD []) ∧
      Test e fun p x => (C p).search (z p x) (fun k => (ω p x k).2) = none := by
  classical
  have L := K.shape.listed
  let Holds p x k := (ω p x k).2 = some ((C p).sought (z p x))
  have holds : Tested e (onTree fun p x => tree (ω p x)) Holds :=
    (K.label.eq (sought.add (.numeral 1)).spread).congr fun _ _ _ => optionCode_inj (g' := some _)
  have inside {p x k} (h : Holds p x k) : k ∈ tree (ω p x) := (K.mem p x).2 (live_of_label h)
  let Best p x k := Holds p x k ∧ ∀ j, Holds p x j → if (z p x).isLeft then pathKey k ≤ pathKey j else pathKey j ≤ pathKey k
  have best : Tested e (onTree fun p x => tree (ω p x)) Best :=
    (holds.and ((forward.spread.and (L.anyBefore holds)).or (forward.spread.not.and (L.anyAfter holds))).not).congr fun p x k =>
      and_congr_right fun _ => by
        by_cases left : (z p x).isLeft <;> simp only [left, Bool.false_eq_true, not_true, not_false_iff, true_and, false_and,
          or_false, false_or, ite_true, ite_false, not_exists, not_and, not_lt] <;>
          exact ⟨fun h j hj => h j (inside hj) hj, fun h j _ => h j⟩
  obtain ⟨candidate, spec⟩ : ∃ o : ∀ p, X p → Option (Path (r p)), ∀ p x k, o p x = some k ↔ Best p x k := by
    refine ⟨fun p x => if h : ∃ k, Best p x k then some h.choose else none, fun p x k => ⟨fun eq => ?_, fun hk => ?_⟩⟩
    · dsimp only at eq; split_ifs at eq with h; exact Option.some.inj eq ▸ h.choose_spec
    · have h : ∃ k, Best p x k := ⟨k, hk⟩
      have one := hk.2 _ h.choose_spec.1
      have other := h.choose_spec.2 _ hk.1
      exact (dite_eq_left h).trans (congrArg some (pathKey_injective (by split_ifs at one other <;> omega)))
  have located := (K.shape.locatesResult (fun p x k h => inside ((spec p x k).1 h).1) (best.congr fun p x k => (spec p x k).symm)).1
  have near := (K.shape.is located).or ((forward.spread.and (K.shape.isChild located)).or
    (forward.spread.not.and (K.shape.is (K.shape.locatesParent located))))
  refine K.shape.locatesResult (fun p x k h => (Iteration.search_eq_some.1 h).holds.elim (· ▸ K.shape.root p x) inside)
    (((initial.spread.and (K.shape.is K.shape.locatesRoot)).or
      (initial.spread.not.and (best.and (L.any (holds.and near.not)).not.spread))).congr fun p x k => ?_)
  rw [Iteration.search_eq_some, Iteration.Finds]
  by_cases start : (C p).Initial (z p x)
  · simp only [start, true_and, not_true, false_and, or_false, ite_true]
  have edge {j k : Path (r p)} : j = k ∨ j.dropLast = k ↔ j = k ∨ ∃ m, j = k ++ [m] := by
    rcases j.eq_nil_or_concat' with rfl | ⟨j, m, rfl⟩ <;> simp
  have isNear (j) : j = k ∨ (z p x).isLeft = true ∧ j.dropLast = k ∨ ¬(z p x).isLeft = true ∧ j = k.dropLast ↔
      j = k ∨ Iteration.Near (z p x) k j := by
    by_cases left : (z p x).isLeft <;> simp only [Iteration.Near, left, Bool.false_eq_true, not_true, not_false_iff, true_and, false_and,
      or_false, false_or, ite_true, ite_false]
    · exact edge
    · rw [@eq_comm _ j, @eq_comm _ j]; exact edge
  simp only [start, false_and, not_false_iff, true_and, false_or, ite_false]
  refine ⟨fun ⟨hk, alone⟩ => ⟨hk.1, fun j hj => (isNear j).1 ?_⟩, fun ⟨hk, alone⟩ => ?_⟩
  · rw [(spec p x k).2 hk] at alone
    exact by_contra fun far => alone ⟨j, inside hj, hj, far⟩
  have hk : Best p x k := ⟨hk, fun j hj => by
    obtain rfl | ⟨m, hm⟩ := alone j hj
    · simp
    · split_ifs at hm ⊢ <;> exact pathKey_le_of_prefix ⟨[m], hm.symm⟩⟩
  rw [(spec p x k).2 hk]
  exact ⟨hk, fun ⟨j, _, hj, far⟩ => far ((isNear j).2 (alone j hj))⟩

end KnowsCells

end QuantumSponge.Circuit

import VrfRefine.Rotatable.Proof.TreeModel
/-! # The model's tree on a table -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Vrf.Vole.Gadget Classical
variable {cap : ℕ} (g : Table cap) (σ : Word 128)

/-- The seeds S are closed under the hash of the tree. -/
def Closed (S : ℕ → Option (Word 128)) : Prop := ∀ p s, 0 < p → p < 22528 → S p = some s →
  S (2 * p) = some (val g (Form.children σ p s)).1 ∧ S (2 * p + 1) = some (val g (Form.children σ p s)).2
def named (S : ℕ → Option (Word 128)) (q : ℕ) : (Σ i, Idx (G.n i)) × Word 128 := (nameOf q, (S q).getD default)
variable {g σ} {S : ℕ → Option (Word 128)} (hS : Closed g σ S)
include hS
theorem val_grow {p s} (h : S p = some s) : val g ((heap p).grow (Form.children σ) s) = (leavesOf p).map (named S) ∧
    ∀ q ∈ leavesOf p, (S q).isSome := by
  induction p using leavesOf.induct generalizing s with
  | case1 p hp a b =>
    obtain ⟨e, e'⟩ := hS p s hp.1 hp.2 h
    rw [heap, leavesOf, if_pos hp, if_pos hp, Tr.grow]
    simp only [val_bind, val_pure, (a e).1, (b e').1, List.map_append, List.mem_append, true_and]
    rintro q (m | m); exacts [(a e).2 q m, (b e').2 q m]
  | case2 p hp => rw [heap, leavesOf, if_neg hp, if_neg hp, Tr.grow]; simp [named, h, nameOf]
variable (c : G.Chal)
theorem val_reveal {p s} (h0 : 0 < p) (h1 : p < 45056) (h : S p = some s) :
    val g ((heap p).reveal (Form.children σ) (Hid c) s) = (tops c p).map (fun q => (S q).getD default) ∧
    ∀ q ∈ tops c p, (S q).isSome := by
  induction p using tops.induct c generalizing s with
  | case1 p n =>
    have n' := (onPath_iff c h0 h1).not.1 n
    rw [tops, if_pos n]; push Not at n'
    revert n'; cases heap p with
    | leaf x => intro n'; simp [Tr.reveal, n' x (by simp [Tr.leaves]), h]
    | node a l r => intro n'; rw [Tr.reveal, if_pos n']; simp [h]
  | case2 p n hp a b =>
    have n' := (onPath_iff c h0 h1).1 (not_not.1 n)
    obtain ⟨e, e'⟩ := hS p s hp.1 hp.2 h
    rw [tops, if_neg n, if_pos hp]
    rw [heap, if_pos hp] at n' ⊢
    rw [Tr.reveal, if_neg (by push Not; exact n')]
    have a := a (by omega) (by omega) e; have b := b (by omega) (by omega) e'
    simp only [val_bind, val_pure, a.1, b.1, List.map_append, List.mem_append, true_and]
    rintro q (m | m); exacts [a.2 q m, b.2 q m]
  | case3 p n hp =>
    have n' := (onPath_iff c h0 h1).1 (not_not.1 n)
    rw [tops, if_neg n, if_neg hp]
    rw [heap, if_neg hp] at n' ⊢
    simpa [Tr.reveal, Tr.leaves] using n'
theorem val_regrow (f : ℕ → Word 128) {p} (h0 : 0 < p) (h1 : p < 45056) (h : ∀ q ∈ tops c p, S q = some (f q)) (rest) :
    val g ((heap p).regrow (Form.children σ) (Hid c) ((tops c p).map f ++ rest)) =
      some (((leavesOf p).filter fun q => ¬ Hid c (nameOf q)).map (named S), rest) ∧
    ∀ q ∈ leavesOf p, ¬ Hid c (nameOf q) → (S q).isSome := by
  induction p using tops.induct c generalizing rest with
  | case1 p n =>
    have n' := (onPath_iff c h0 h1).not.1 n
    rw [tops, if_pos n] at h ⊢; push Not at n'
    have gr := val_grow hS (h p (by simp))
    have all : (leavesOf p).filter (fun q => ¬ Hid c (nameOf q)) = leavesOf p := List.filter_eq_self.2 fun q m => by
      simpa using n' _ (by rw [leaves_heap]; exact List.mem_map_of_mem m)
    refine ⟨?_, fun q m _ => gr.2 q m⟩
    rw [all, ← gr.1]
    revert n'; cases heap p with
    | leaf x => intro n'; simp [Tr.regrow, Tr.grow, n' x (by simp [Tr.leaves])]
    | node a l r => intro n'; rw [Tr.regrow, if_pos n']; simp
  | case2 p n hp a b =>
    have n' := (onPath_iff c h0 h1).1 (not_not.1 n)
    rw [tops, if_neg n, if_pos hp] at h ⊢
    rw [heap, if_pos hp] at n' ⊢
    rw [Tr.regrow, if_neg (by push Not; exact n'), leavesOf, if_pos hp, List.map_append, List.append_assoc]
    have a := a (by omega) (by omega) (fun q m => h q (List.mem_append_left _ m)) ((tops c (2 * p + 1)).map f ++ rest)
    have b := b (by omega) (by omega) (fun q m => h q (List.mem_append_right _ m)) rest
    simp only [val_bind, val_pure, a.1, b.1, List.map_append, List.filter_append, List.mem_append, true_and]
    rintro q (m | m); exacts [a.2 q m, b.2 q m]
  | case3 p n hp =>
    have n' := (onPath_iff c h0 h1).1 (not_not.1 n)
    rw [tops, if_neg n, if_neg hp, leavesOf, if_neg hp]
    rw [heap, if_neg hp] at n' ⊢
    have : Hid c (nameOf p) := by simpa [Tr.leaves, nameOf] using n'
    simp [Tr.regrow, this]; exact this
omit hS
theorem lookup_entry (l : List ℕ) (hl : ∀ q ∈ l, 22528 ≤ q ∧ q < 45056) (x) (m : nodeAt x ∈ l) :
    ((l.map (named S)).lookup x).getD default = (S (nodeAt x)).getD default := by
  induction l with
  | nil => cases m
  | cons q l ih =>
    rw [List.map_cons, named, List.lookup_cons]
    by_cases e : x = nameOf q
    · simp [e, nodeAt_nameOf (hl q (by simp)).1 (hl q (by simp)).2]
    · rw [show (x == nameOf q) = false by simpa using e]
      exact ih (fun q m => hl q (by simp [m])) ((List.mem_cons.1 m).resolve_left fun h => e (by rw [← h, nameOf_nodeAt]))
theorem below_halves (q : ℕ) : q ∈ leavesOf 2 ++ leavesOf 3 ↔ 22528 ≤ q ∧ q < 45056 := by
  have : leavesOf 1 = leavesOf 2 ++ leavesOf 3 := by rw [leavesOf, if_pos (by omega)]
  rw [← this, mem_leavesOf one_pos (by omega), and_iff_left_iff_imp]
  intro h
  by_cases q < 32768
  exacts [⟨14, by omega⟩, ⟨15, by omega⟩]

variable {T : Type} [Fintype T] {z : Size}
abbrev trees (cap : ℕ) (T : Type) [Fintype T] (z : Size) : Trees (shape T z) (Ans cap) (Word 128) :=
  wholeTree G (heap 2, heap 3) 106 Form.children
include hS
theorem trees_grow {a : Word 128 × Word 128} (h : S 2 = some a.1 ∧ S 3 = some a.2) (δ) :
    (∀ i j, val g ((trees cap T z).grow σ a δ) i j = (S (nodeAt ⟨i, j⟩)).getD default) ∧ ∀ x, (S (nodeAt x)).isSome := by
  have l := val_grow hS h.1; have r := val_grow hS h.2
  refine ⟨fun i j => ?_, fun x => ?_⟩
  · simp only [trees, wholeTree, val_bind, val_pure, l.1, r.1, ← List.map_append]
    exact lookup_entry _ (fun q => (below_halves q).1) _ ((below_halves _).2 (nodeAt_range _))
  · rcases List.mem_append.1 ((below_halves _).2 (nodeAt_range x)) with m | m
    exacts [l.2 _ m, r.2 _ m]
theorem trees_reveal {a : Word 128 × Word 128} (h : S 2 = some a.1 ∧ S 3 = some a.2) (δ) :
    val g ((trees cap T z).reveal σ a δ c) = (if 106 < (copath c).length then none else
      some ((tops c 1).map fun q => (S q).getD default)) ∧ ∀ q ∈ copath c, (S q).isSome := by
  have l := val_reveal hS c two_pos (by omega) h.1; have r := val_reveal hS c (by omega) (by omega) h.2
  refine ⟨?_, fun q m => ?_⟩
  · have : (heap 2).count (Hid c) + (heap 3).count (Hid c) = (copath c).length := by
      rw [count_heap c two_pos (by omega), count_heap c (by omega) (by omega), ← (tops_perm c).length_eq, tops_one,
        List.length_append]
    unfold Hid at this l r
    simp only [trees, wholeTree, val_ite, val_bind, val_pure, l.1, r.1, this, tops_one, List.map_append]
  · rcases List.mem_append.1 (tops_one c ▸ (tops_perm c).mem_iff.2 m) with m | m
    exacts [l.2 _ m, r.2 _ m]
theorem trees_regrow (f : ℕ → Word 128) (h : ∀ q ∈ copath c, S q = some (f q)) (short : (copath c).length ≤ 106) :
    ∃ s, val g ((trees cap T z).regrow σ c ((tops c 1).map f)) = some s ∧
      ∀ i j, j ≠ part c i → S (nodeAt ⟨i, j⟩) = some (s i j) := by
  have h' : ∀ q ∈ tops c 2 ++ tops c 3, S q = some (f q) := fun q m => h q ((tops_perm c).mem_iff.1 (tops_one c ▸ m))
  have l := val_regrow hS c f two_pos (by omega) (fun q m => h' q (List.mem_append_left _ m)) ((tops c 3).map f)
  have r := val_regrow hS c f (p := 3) (by omega) (by omega) (fun q m => h' q (List.mem_append_right _ m)) []
  have len : ¬ 106 < ((tops c 1).map f).length := by rw [List.length_map, (tops_perm c).length_eq]; omega
  rw [List.append_nil] at r
  unfold Hid at l r
  simp only [trees, wholeTree, if_neg len]
  simp only [tops_one, List.map_append, val_bind, val_pure, l.1, r.1, if_true]
  refine ⟨_, rfl, fun i j n => ?_⟩
  have m := (below_halves _).2 (nodeAt_range ⟨i, j⟩)
  have n' : ¬ (nameOf (nodeAt ⟨i, j⟩)).2 = part c (nameOf (nodeAt ⟨i, j⟩)).1 := by rw [nameOf_nodeAt]; exact n
  rw [← List.map_append, ← List.filter_append, lookup_entry _ (fun q m => (below_halves q).1 (List.mem_filter.1 m).1) _
    (List.mem_filter.2 ⟨m, by simpa using n'⟩)]
  have : (S (nodeAt ⟨i, j⟩)).isSome := by
    rcases List.mem_append.1 m with m | m
    exacts [l.2 _ m n', r.2 _ m n']
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 this
  simp [e]
end VrfRefine.Rotatable

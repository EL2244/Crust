import GraphIsomorphism.Deduction.Narrowing
import GraphIsomorphism.Deduction.Search
import GraphIsomorphism.Matching.Main

/-!
# A deduction (Theorem 10.2)

A deduction has two moves. The search of Section 7 finds a pattern that does not occur everywhere (`exists_pattern`).
Its occurrences in the two strings are two relations on `Γ`, and Proposition 10.1 matches them (`confine`). The
elements of the group that induce such a matching form one coset of a proper subgroup (`narrow`). If the search finds no
such pattern, it has read the whole string, and so has found all the isomorphisms.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise Deduction
open scoped Nat

/-- Parts of at least `k ^ (3/4)` points have room for all the pins. -/
theorem Deduction.room_for_pins {X : Type} [DecidableEq X] {parts : Finset (Finset X)} {l : ℕ} (sep : Separate parts)
    (eight : ∀ Δ ∈ parts, 8 ≤ #Δ) (many : (180 * l) ^ 8 ≤ #(ground parts))
    (large : ∀ Δ ∈ parts, #(ground parts) ^ 3 ≤ #Δ ^ 4) : ∀ Δ ∈ parts, 18 * l + #parts ≤ #Δ := by
  intro Δ hΔ
  obtain ⟨E, hE, least⟩ := exists_min_image parts card ⟨Δ, hΔ⟩
  have eight := eight E hE
  have total : #parts * #E ≤ #(ground parts) := (card_nsmul_le_sum _ _ _ least).trans (card_biUnion sep).ge
  have cube : #parts ^ 3 ≤ #E := Nat.le_of_mul_le_mul_right (c := #E ^ 3)
    (by rw [← mul_pow, ← pow_succ']; exact (Nat.pow_le_pow_left total 3).trans (large E hE)) (Nat.pow_pos (by omega))
  have pins : 180 * l ≤ #E := (Nat.pow_le_pow_iff_left (n := 4) (by decide)).1 <|
    (Nat.le_self_pow (n := 2) (by decide) _).trans <| (pow_mul ..).ge.trans <|
      many.trans ((Nat.le_self_pow (by decide) _).trans (large E hE))
  have twice : 2 * #parts ≤ #E := by
    by_cases two : 2 ≤ #parts
    · exact (Nat.mul_le_mul_right _ (two.trans (Nat.le_self_pow (n := 2) (by decide) _))).trans cube
    · omega
  have := least Δ hΔ
  omega

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V Ω X L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, DecidableEq (Ω a)]
  [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (X a)] [∀ a, DecidableEq (X a)] [∀ a, MulAction (Perm (V a)) (X a)]
  [∀ a, Coded (L a)] {I : ∀ a, Instance (V a) (Ω a) (L a)} {parts : ∀ a, Finset (Finset (X a))}
  {D unit size query meet : α → ℕ} {P : ∀ a, Pattern (V a) (Ω a) (X a)}

/-- If the whole window has been read, the occurrences in `y` are the isomorphisms. -/
theorem Deduction.ptime_solution_of_read (hV : Listed e V) (hP : PTime e P)
    (adm : ∀ a, Admissible (I a) (parts a) (P a)) (inv : ∀ a, Invariant (I a).group (I a).window)
    (read : ∀ a, (I a).window ⊆ (P a).window) : PTime e fun a => (I a).solution := by
  refine .of_union (s := fun a => (P a).inY) (fun a r => r • ((P a).group : Set (Perm (V a)))) hV (by polytime)
    (by polytime) (fun a => isCoset_isos (inv a)) fun a g => ?_
  rw [Instance.solution, Subset.antisymm (read a) (adm a).window_subset]
  refine ⟨fun hg => ?_, fun ⟨r, hr, b, hb, eq⟩ => eq ▸ (adm a).mul_mem_isos ((adm a).listY.sound r hr) hb⟩
  obtain ⟨r, hr, b, hb, rfl⟩ := (adm a).exists_eq_mul (adm a).listY hg
  exact ⟨r, hr, b, hb, rfl⟩

/-- The relations of a pattern that does not occur everywhere are matched by Proposition 10.1. -/
theorem GiantCase.confine (h : GiantCase O e I parts D unit) (hP : PTime e P) (found : ∀ a, Found (I a) (parts a) (P a))
    (fails : ∀ a, ¬(P a).Everywhere (parts a)) (time : PBound e fun a => #(ground (parts a)) ^ lg #(ground (parts a)))
    (oracle : Answers O e size query) (fits : ∀ a, ∀ Δ ∈ parts a, #Δ ≤ size a)
    (large : ∀ a, #(parts a) = 1 ∨ (180 * lg (Fintype.card (Ω a))) ^ 8 ≤ #(ground (parts a)) ∧
      ∀ Δ ∈ parts a, #(ground (parts a)) ^ 3 ≤ #Δ ^ 4) :
    Finds O e (fun a => #(parts a) ^ 2 * query a) fun a => Confines (I a) (parts a) := by
  have hΩ := h.effective.positions
  have hparts := h.ptime_parts
  have act := h.action
  have adm (a) := (found a).admissible
  have matched := matching (parts := fun a => partition (parts a))
    (R := fun a => relation (ground (parts a)) (P a).pins (P a).inX)
    (R' := fun a => relation (ground (parts a)) (P a).pins (P a).inY) (t := fun a => 18 * lg (Fintype.card (Ω a)))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (((h.time.pow 18).mul time).of_le fun a => by rw [Fintype.card_coe, pow_add, pow_mul']) oracle
    (fun a => forall_card_partition (P := fun m => 8 ≤ m ∧ m ≤ size a)
      fun Δ hΔ => ⟨(h.giant a).eight_le Δ hΔ, fits a Δ hΔ⟩)
    (fun a => (h.giant a).separate.existsUnique_part)
    (fun a u hu => (length_of_mem_relation (adm a).pins_subset u hu).trans_le (found a).few)
    (fun a => (adm a).asymmetric (fails a)) fun a => by
      rw [card_partition, Fintype.card_coe, ← mul_assoc]
      exact (large a).imp_right (.imp_right (forall_card_partition (P := fun m => _ ≤ m ^ 4)))
  simp only [card_partition] at matched
  refine matched.imp fun a M hM => ⟨hM.coset, hM.permutes, fun g hg => ?_, ?_⟩
  · exact hM.contains _ ((invariant_partition (h.giant a).invariant).smul_eq
      ⟨g, hg.1, restrictTo_apply (invariant_ground (h.giant a).invariant g hg.1)⟩)
      ((adm a).smul_relation (h.invariant a) hg)
  · obtain ⟨Δ, hΔ, a, ha, b, hb, c, hc, ab, ac, bc, lost⟩ := hM.loses
    exact ⟨Δ, hΔ, _, ⟨a, ha, b, hb, c, hc, ab, ac, bc, rfl⟩, lost⟩

/-- **Theorem 10.2.** Given a giant representation, one can compute either all the isomorphisms, or one coset of a
proper subgroup that contains them. The price is that of the reduced instances, of at most `s ^ 2` queries, and of one
intersection of small cosets. -/
theorem deduction (schreier : Schreier) (h : GiantCase O e I parts D unit)
    (time : PBound e fun a => #(ground (parts a)) ^ lg #(ground (parts a)))
    (oracle : Answers O e size query) (fits : ∀ a, ∀ Δ ∈ parts a, #Δ ≤ size a)
    (intersects : Intersects O e (fun a => {z // z ∈ ground (parts a)}) (fun a => (2 * #(parts a))!) meet)
    (large : ∀ a, #(parts a) = 1 ∨ (180 * lg (Fintype.card (Ω a))) ^ 8 ≤ #(ground (parts a)) ∧
      ∀ Δ ∈ parts a, #(ground (parts a)) ^ 3 ≤ #Δ ^ 4) :
    Finds O e
      (fun a => D a ^ 4 * (unit a * weight (D a) (I a).group (I a).window) + #(parts a) ^ 2 * query a + meet a)
      fun a => Sum.elim (fun C : Set (Perm (V a)) => C = (I a).solution)
        fun C : Perm (V a) × Subgroup (Perm (V a)) => Narrows (I a) (ground (parts a)) C.1 C.2 := by
  have hV := h.effective.points
  have hparts := h.ptime_parts
  have act := h.action
  -- Look for an asymmetry.
  have search := h.exists_pattern schreier fun a =>
    (large a).imp_right fun large => room_for_pins (h.giant a).separate (h.giant a).eight_le large.1 large.2
  let Input := With fun a => Found (I a) (parts a)
  refine (search.bind (c' := fun a => #(parts a) ^ 2 * query a + meet a)
    (.branch (fun p : Input => p.1.2.Everywhere (parts p.1.1)) (by polytime) ?_ ?_)).mono fun _ => (add_assoc ..).ge
  · -- There is none, and the occurrences in `y` are the isomorphisms.
    let Read := {p : Input // p.1.2.Everywhere (parts p.1.1)}
    refine ⟨fun p : Read => .inl (I p.1.1.1).solution, PTime.computes (.inl ?_), fun _ => rfl⟩
    exact ptime_solution_of_read (P := fun p : Read => p.1.1.2) (by polytime) (by polytime) (fun p => p.1.2.admissible)
      (fun _ => h.invariant _) fun p => p.1.2.read p.2
  · -- There is one. Match it, and keep one coset.
    let Failed := {p : Input // ¬p.1.2.Everywhere (parts p.1.1)}
    have code : PTree (sub (sub (ext e _) _) _) fun p : Failed => e p.1.1.1 := PTree.self.fst
    have h := h.pull _ code
    have confined := h.confine (P := fun p => p.1.1.2) (by polytime) (fun p => p.1.2) (fun p => p.2) (time.pull _ code)
      (oracle.pull _ code) (fun _ => fits _) fun _ => large _
    exact confined.bind ((h.given fun p => Confines (I p.1.1.1) (parts p.1.1.1)).narrow (M := fun q => q.1.2)
      PTree.self.snd (fun q => q.2) (intersects.pull _ PTree.self.fst.fst))

end GraphIsomorphism

import PolynomialFactoring.Tactic.Ranks

/-!
# Blocks (Lemma 10.7(b) and (c))

The blocks of an invariant equivalence relation are objects, so few means one for them too. An equivalence relation is
given here as the kernel of a function `f` with arbitrary values.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B β : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] {M : Coloring Ω} [M.Short 80 A] [M.Short 80 B]
  {a a' x : A} {b : B} {f : A → β}

/-- The blocks of an equivalence relation that is invariant over `b` are objects. -/
theorem exists_blocks (h : ℕ) [M.Short h (B × A)] (kernel : M.Invariant b fun p : A × A => f p.1 = f p.2) :
    ∃ (C : Type) (_ : Fintype C) (_ : Coding Ω C) (_ : M.Short h C) (block : A → C),
      M.InvariantMap b block ∧ ∀ a a', block a = block a' ↔ f a = f a' := by
  obtain ⟨R, hR, self⟩ := kernel.exists_family
  let set (p : B × A) : Set A := {y | R p.1 (p.2, y)}
  have same_set : M.Invariant () fun p : (B × A) × B × A => ∀ y, R p.1.1 (p.1.2, y) ↔ R p.2.1 (p.2.2, y) := by invariant
  have := Coding.finite Ω (B × A)
  let block (p : B × A) : Set.range set := ⟨set p, p, rfl⟩
  have onto : block.Surjective := fun ⟨_, p, e⟩ => ⟨p, Subtype.ext e⟩
  have equal (p q : B × A) : block p = block q ↔ ∀ y, R p.1 (p.2, y) ↔ R q.1 (q.2, y) :=
    Subtype.ext_iff.trans Set.ext_iff
  obtain ⟨_, short, map⟩ := exists_coding_of_surjective (M := M) h onto (same_set.congr fun _ => propext (equal _ _))
  refine ⟨Set.range set, @Fintype.ofFinite _ (.of_surjective _ onto), _, short, fun a => block (b, a),
    ⟨fun p p' same => map.graph (a := ((b, p.1), p.2)) (a' := ((b, p'.1), p'.2)) (by rearrange same)⟩, fun a a' => ?_⟩
  simp only [equal, self]
  exact ⟨fun h => (h a').2 rfl, fun e _ => by rw [e]⟩

/-- A type that meets few blocks lies in one block. -/
theorem eq_of_few_blocks [Fintype A] [DecidableEq β] (kernel : M.Invariant b fun p : A × A => f p.1 = f p.2)
    (few : slack Ω * #((M.tp a b).image f) < size Ω) (same : M.Same (a, b) (a', b)) : f a = f a' := by
  obtain ⟨C, _, _, _, block, map, equal⟩ := exists_blocks 70 kernel
  have : Nonempty A := ⟨a⟩
  have blocks : (M.tp a b).image block = ((M.tp a b).image f).image fun y => block (f.invFun y) := by
    rw [image_image]
    exact image_congr fun x _ => (equal _ _).2 (Function.invFun_eq ⟨x, rfl⟩).symm
  have named : M.Determines b (block a) :=
    Invariant.determines (S := (M.tp a b).image block) (by invariant) (mem_image_of_mem _ (M.self_mem_tp a b))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (blocks ▸ card_image_le)) M.slack_pos.le) few)
  exact (equal _ _).1 (named.eq (map.same same))

/-- A block with two independent elements is invariant. -/
theorem invariant_block (kernel : M.Invariant b fun p : A × A => f p.1 = f p.2) (e : f a = f x)
    (independent : M.rk x (a, b) = M.rk x b) : M.Invariant b fun y => f y = f a := by
  obtain ⟨C, _, _, _, block, map, equal⟩ := exists_blocks 70 kernel
  have : M.Determines (x, b) (block a) := by rw [(equal _ _).2 e]; determined
  have : M.Determines b (block a) := by ranks
  simp only [← equal]
  invariant

/-- (No matchings) for objects: an object determines no other object of its type. -/
theorem Same.eq_of_determines (same : M.Same (a, b) (a', b)) (h : M.Determines (a, b) a') : a = a' := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  have back : M.Determines (a', b) a := by ranks [same.rk_eq]
  -- The block of an object consists of those that are interdefinable with it.
  obtain ⟨C, _, _, _, block, map, equal⟩ := exists_blocks (M := M) (b := b) 70
    (f := fun x y : A => M.Determines (x, b) y) (by simp only [funext_iff]; invariant)
  have e : block a = block a' :=
    (equal _ _).2 (funext fun y => propext ⟨fun _ => by determined, fun _ => by determined⟩)
  have few : #{x | block x = block a} ≤ slack Ω := card_le_of_determines (M := M) (b := (a, b)) fun x hx =>
    (congrFun ((equal _ _).1 (mem_filter.1 hx).2) x).mp (by determined)
  have named : M.Determines (block a, b) a :=
    Invariant.determines (S := {x | block x = block a}) (by invariant) (by simp)
      (by nlinarith [M.slack_pow_lt_size 2, M.slack_pos])
  have same := map.same_with (a := a) (a' := a') (d := a) (d' := a') (by rearrange same)
  rw [← e] at same
  exact named.eq (by rearrange same)

/-- Two distinct elements of a type of rank one are independent. -/
theorem Same.rk_eq_one (same : M.Same (a, b) (a', b)) (h : M.rk a b = 1) (ne : a ≠ a') : M.rk a' (a, b) = 1 := by
  have := same.rk_eq
  have : M.rk a' (a, b) ≠ 0 := fun h => ne (same.eq_of_determines (determines_of_rk_eq_zero h))
  ranks

end PolynomialFactoring.Coloring

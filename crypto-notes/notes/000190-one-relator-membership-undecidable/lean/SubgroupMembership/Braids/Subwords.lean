import Shared.Algebra.Groups.ReducedWords

/-!
# Subwords that survive a substitution

Single out two letters `p` and `q` of a free group, and call the others heavy. The weight of an element is the number of
heavy letters in its reduced word. If an automorphism preserves the weight, then no heavy letter cancels when it is
applied to a word. So whatever it writes between two heavy letters is still there after all cancellation.
-/

namespace SubgroupMembership.Twist

open FreeGroup

variable {α : Type} [DecidableEq α] {p q : α} {g h : FreeGroup α} {w w' : List (α × Bool)}

/-- The letter is neither `p` nor `q`, nor the inverse of one of them. -/
def heavy (p q : α) (l : α × Bool) : Bool := l.1 ≠ p ∧ l.1 ≠ q

/-- The number of heavy letters in the reduced word. -/
def weight (p q : α) (g : FreeGroup α) : ℕ := g.toWord.countP (heavy p q)

theorem weight_mk_le (p q : α) (w : List (α × Bool)) : weight p q (mk w) ≤ w.countP (heavy p q) :=
  (reduce_sublist w).countP_le

theorem weight_mul_le (p q : α) (g h : FreeGroup α) : weight p q (g * h) ≤ weight p q g + weight p q h := by
  have := weight_mk_le p q (g.toWord ++ h.toWord)
  rwa [← mul_mk, mk_toWord, mk_toWord, List.countP_append] at this

@[simp] theorem weight_inv : weight p q g⁻¹ = weight p q g := by
  simp only [weight, toWord_inv, invRev, List.countP_reverse, List.countP_map]
  rfl

/-- The words in `p` and `q` alone. -/
def light (p q : α) : Subgroup (FreeGroup α) where
  carrier := {g | weight p q g = 0}
  one_mem' := rfl
  mul_mem' {g h} (hg : _ = 0) (hh : _ = 0) := show _ = 0 by have := weight_mul_le p q g h; omega
  inv_mem' hg := weight_inv.trans hg

theorem left_mem_light : of p ∈ light p q := show _ = 0 by simp [weight, heavy]

theorem right_mem_light : of q ∈ light p q := show _ = 0 by simp [weight, heavy]

theorem weight_light_mul_light_le {u v : FreeGroup α} (hu : u ∈ light p q) (hv : v ∈ light p q) (g : FreeGroup α) :
    weight p q (u * g * v) ≤ weight p q g := by
  have : weight p q u = 0 ∧ weight p q v = 0 := ⟨hu, hv⟩
  have := weight_mul_le p q (u * g) v
  have := weight_mul_le p q u g
  omega

/-- A substitution that adds weight to no letter adds weight to no word. -/
theorem weight_map_le {φ : MulAut (FreeGroup α)} (letters : ∀ k, weight p q (φ (of k)) ≤ weight p q (of k))
    (g : FreeGroup α) : weight p q (φ g) ≤ weight p q g := by
  suffices ∀ w, weight p q (φ (mk w)) ≤ w.countP (heavy p q) by have := this g.toWord; rwa [mk_toWord] at this
  intro w
  induction w with
  | nil => rw [← one_eq_mk, _root_.map_one]; rfl
  | cons l w ih =>
    rw [mk_cons, _root_.map_mul, ← List.singleton_append, List.countP_append]
    refine (weight_mul_le p q _ _).trans (Nat.add_le_add ?_ ih)
    obtain ⟨k, _ | _⟩ := l
    · rw [Bool.cond_false, _root_.map_inv, weight_inv]
      exact letters k
    · exact letters k

/-- If a product loses no weight, and a heavy letter stands where the factors meet, then nothing cancels. -/
theorem toWord_mul_of_weight (keeps : weight p q g + weight p q h ≤ weight p q (g * h))
    (guard : ∀ x ∈ g.toWord.getLast?, ∀ y ∈ h.toWord.head?, heavy p q x ∨ heavy p q y) :
    (g * h).toWord = g.toWord ++ h.toWord := by
  rw [toWord_mul]
  refine IsReduced.reduce_eq (List.isChain_append.2 ⟨isReduced_toWord, isReduced_toWord, ?_⟩)
  rintro ⟨k, b⟩ hx ⟨_, b'⟩ hy ⟨⟩
  by_contra opposite
  obtain rfl : b' = !b := by revert opposite; cases b <;> cases b' <;> simp
  obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.1 hx
  obtain ⟨v, hv⟩ := List.head?_eq_some_iff.1 hy
  have product : g * h = mk (u ++ v) := by
    rw [← mk_toWord (x := g), ← mk_toWord (x := h), hu, hv, ← mk_cancel u v k b, mul_mk, List.append_assoc]
    rfl
  have := keeps.trans (product ▸ weight_mk_le p q (u ++ v))
  rcases guard _ hx _ hy with lost | lost <;> simp [weight, hu, hv, List.countP_cons, lost] at this <;> omega

/-- Let `φ` preserve the weight, and take the subword `w` of `g` to `w'`, apart from light letters at the ends. If `w'`
begins and ends with heavy letters, then it is a subword of `φ g`. -/
theorem infix_toWord_map {φ : MulAut (FreeGroup α)} (keeps : ∀ g, weight p q (φ g) = weight p q g)
    (subword : w <:+: g.toWord) {u v : FreeGroup α} (hu : u ∈ light p q) (hv : v ∈ light p q)
    (image : φ (mk w) = u * mk w' * v) (reduced : IsReduced w') (first : ∀ l ∈ w'.head?, heavy p q l)
    (last : ∀ l ∈ w'.getLast?, heavy p q l) : w' <:+: (φ g).toWord := by
  rcases eq_or_ne w' [] with rfl | ne
  · exact List.nil_infix
  obtain ⟨a, b, split⟩ := subword
  -- write `φ g = A w' B`; none of the three factors is heavier than the part of `g` that it comes from
  obtain ⟨A, B, hA, hB, eq⟩ : ∃ A B, weight p q A ≤ a.countP (heavy p q) ∧ weight p q B ≤ b.countP (heavy p q) ∧
      φ g = A * (mk w' * B) := by
    refine ⟨1 * φ (mk a) * u, v * φ (mk b) * 1, ?_, ?_, ?_⟩
    · exact (weight_light_mul_light_le (one_mem _) hu _).trans ((keeps _).trans_le (weight_mk_le p q a))
    · exact (weight_light_mul_light_le hv (one_mem _) _).trans ((keeps _).trans_le (weight_mk_le p q b))
    · rw [← mk_toWord (x := g), ← split]
      simp only [← mul_mk, _root_.map_mul, image, mul_assoc, one_mul, mul_one]
  have hw : weight p q (mk w') ≤ w.countP (heavy p q) := by
    rw [show mk w' = u⁻¹ * φ (mk w) * v⁻¹ by simp [image, mul_assoc]]
    exact (weight_light_mul_light_le (inv_mem hu) (inv_mem hv) _).trans ((keeps _).trans_le (weight_mk_le p q w))
  have total : weight p q (A * (mk w' * B)) = a.countP (heavy p q) + w.countP (heavy p q) + b.countP (heavy p q) := by
    rw [← eq, keeps, weight, ← split, List.countP_append, List.countP_append]
  have := weight_mul_le p q A (mk w' * B)
  have := weight_mul_le p q (mk w') B
  have word : (mk w').toWord = w' := reduced.reduce_eq
  have right : (mk w' * B).toWord = w' ++ B.toWord := by
    rw [toWord_mul_of_weight (p := p) (q := q) (by omega) fun x hx _ _ => .inl (last x (word ▸ hx)), word]
  rw [eq, toWord_mul_of_weight (p := p) (q := q) (by omega) fun _ _ y hy => .inr (first y ?_), right]
  · exact List.infix_append' ..
  · obtain ⟨l, t, rfl⟩ := List.exists_cons_of_ne_nil ne
    rwa [right] at hy

end SubgroupMembership.Twist

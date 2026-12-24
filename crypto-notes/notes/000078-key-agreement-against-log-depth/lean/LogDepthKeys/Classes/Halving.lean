import LogDepthKeys.Circuits.Computes

/-!
# Deciding claims that split in two

Suppose that every true claim, except the lightest, follows from two true claims whose weights add up to its own. This
gives it a proof in the form of a tree, which may be very deep. But a tree can be cut into pieces of half its weight,
and so can a tree with one subtree missing. So a circuit can double, in two layers, the weight of the claims that it
has decided. This is the depth reduction of Ruzzo, and of Valiant, Skyum, Berkowitz and Rackoff.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset Relation

variable {X I J : Type} {S : Set (X → F2)} {d k m : ℕ}

/-! ## One layer of deductions -/

open Classical in
/-- The bit that says whether `P` holds. -/
def truth (P : X → Prop) (s : X) : F2 := if P s then 1 else 0

theorem HasDepth.truth_and {P Q : X → Prop} (hP : HasDepth S d (truth P)) (hQ : HasDepth S d (truth Q)) :
    HasDepth S (d + 1) (truth fun s => P s ∧ Q s) :=
  (hP.mul hQ).congr fun s => by by_cases P s <;> by_cases Q s <;> simp [truth, *]

theorem HasDepth.truth_exists {t : Finset J} {P : J → X → Prop} (ht : #t ≤ 2 ^ k)
    (h : ∀ j, HasDepth S d (truth (P j))) : HasDepth S (d + k) (truth fun s => ∃ j ∈ t, P j s) := by
  classical
  refine HasDepth.of_halves (fun t => truth fun s => ∃ j ∈ t, P j s) (fun a b => if a = 1 then 1 else b)
    (fun t t' sub s => ?_) ((HasDepth.const 0).congr (by simp [truth])) ht fun j _ => by simpa using h j
  have halves : (∃ j ∈ t, P j s) ↔ (∃ j ∈ t \ t', P j s) ∨ ∃ j ∈ t', P j s := by
    simp only [← exists_or, ← or_and_right, ← mem_union, sdiff_union_of_subset sub]
  by_cases first : ∃ j ∈ t \ t', P j s <;> simp only [truth, halves, first] <;> simp

/-- Whenever `P` is true, it follows from three true members of the family `Q`. -/
def FollowsFrom (Q : J → X → Prop) (P : X → Prop) : Prop :=
  ∀ s, P s → ∃ a b c, Q a s ∧ Q b s ∧ Q c s ∧ ∀ s, Q a s → Q b s → Q c s → P s

theorem FollowsFrom.of_mem (Q : J → X → Prop) (j : J) : FollowsFrom Q (Q j) :=
  fun _ h => ⟨j, j, j, h, h, h, fun _ h _ _ => h⟩

/-- Then `P` is an OR of ANDs, over all the triples that imply it. -/
theorem FollowsFrom.hasDepth [Fintype J] {Q : J → X → Prop} {P : X → Prop} (h : FollowsFrom Q P)
    (hJ : Fintype.card J ≤ 2 ^ k) : HasDepth (Set.range fun j => truth (Q j)) (2 + 3 * k) (truth P) := by
  classical
  let reasons : Finset (J × J × J) := {p | ∀ s, Q p.1 s → Q p.2.1 s → Q p.2.2 s → P s}
  have few : #reasons ≤ 2 ^ (3 * k) := calc
    _ ≤ Fintype.card (J × J × J) := card_le_univ _
    _ = Fintype.card J ^ 3 := by simp only [Fintype.card_prod]; ring
    _ ≤ _ := by rw [pow_mul']; exact Nat.pow_le_pow_left hJ 3
  have same : P = fun s => ∃ p ∈ reasons, Q p.1 s ∧ Q p.2.1 s ∧ Q p.2.2 s := by
    refine funext fun s => propext ⟨fun hs => ?_, fun ⟨p, hp, ha, hb, hc⟩ => (mem_filter.1 hp).2 s ha hb hc⟩
    obtain ⟨a, b, c, ha, hb, hc, imply⟩ := h s hs
    exact ⟨(a, b, c), mem_filter.2 ⟨mem_univ _, imply⟩, ha, hb, hc⟩
  have input {d : ℕ} (j : J) : HasDepth (Set.range fun j => truth (Q j)) d (truth (Q j)) := .input ⟨j, rfl⟩
  rw [same]
  exact .truth_exists few fun p => (input p.1).truth_and ((input p.2.1).truth_and (input p.2.2))

/-! ## Claims and their proofs -/

/-- A family of claims about a state, each with a weight. -/
structure Claims (I X : Type) where
  holds : I → X → Prop
  weight : I → ℕ

namespace Claims

variable (C : Claims I X)

/-- The claim `x` follows from two lighter claims, which together weigh as much. -/
structure Splits (x y z : I) : Prop where
  weight : C.weight x = C.weight y + C.weight z ∧ 0 < C.weight y ∧ 0 < C.weight z
  sound : ∀ s, C.holds y s → C.holds z s → C.holds x s

/-- Every true claim of weight at least 2 splits into true claims. -/
def AlwaysSplit : Prop := ∀ x s, C.holds x s → 2 ≤ C.weight x → ∃ y z, C.Splits x y z ∧ C.holds y s ∧ C.holds z s

/-- `C.Rests s x y`: at the state `s`, the claim `x` has a proof from which only a proof of `y` is missing. -/
def Rests (s : X) : I → I → Prop := ReflTransGen fun x y => ∃ z, C.Splits x y z ∧ C.holds z s

/-- What the circuit has decided: the claims of weight below `a`, and the incomplete proofs of weight below `b`. -/
def decided (a b : ℕ) : I ⊕ I × I → X → Prop
  | .inl x, s => C.weight x < a ∧ C.holds x s
  | .inr (x, y), s => C.weight x < C.weight y + b ∧ C.Rests s x y

variable {C} {s : X} {x y z : I}

theorem Splits.symm (h : C.Splits x y z) : C.Splits x z y :=
  ⟨by have := h.weight; omega, fun s hz hy => h.sound s hy hz⟩

theorem Rests.holds (h : C.Rests s x y) (hy : C.holds y s) : C.holds x s := by
  induction h with
  | refl => exact hy
  | tail _ step ih => exact step.elim fun _ h => ih (h.1.sound s hy h.2)

theorem Rests.eq_or_lighter (h : C.Rests s x y) : x = y ∨ C.weight y < C.weight x := by
  induction h with
  | refl => exact .inl rfl
  | tail _ step ih =>
    obtain ⟨_, ⟨_, -⟩, -⟩ := step
    obtain rfl | _ := ih <;> exact .inr (by omega)

theorem Rests.weight_le (h : C.Rests s x y) : C.weight y ≤ C.weight x := h.eq_or_lighter.elim (· ▸ le_rfl) le_of_lt

/-- Go down a proof to a claim of weight at least `m` whose two parts both weigh less. -/
theorem AlwaysSplit.exists_cut (h : C.AlwaysSplit) (hm : 2 ≤ m) (hx : C.holds x s) (heavy : m ≤ C.weight x) :
    ∃ x' y z, C.Rests s x x' ∧ C.Splits x' y z ∧ m ≤ C.weight x' ∧
      (C.weight y < m ∧ C.holds y s) ∧ C.weight z < m ∧ C.holds z s := by
  induction hw : C.weight x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    obtain ⟨y, z, splits, hy, hz, order⟩ :
        ∃ y z, C.Splits x y z ∧ C.holds y s ∧ C.holds z s ∧ C.weight z ≤ C.weight y := by
      obtain ⟨y, z, splits, hy, hz⟩ := h x s hx (hm.trans heavy)
      obtain order | order := le_total (C.weight z) (C.weight y)
      exacts [⟨y, z, splits, hy, hz, order⟩, ⟨z, y, splits.symm, hz, hy, order⟩]
    obtain light | heavy' := lt_or_ge (C.weight y) m
    · exact ⟨x, y, z, .refl, splits, heavy, ⟨light, hy⟩, order.trans_lt light, hz⟩
    · obtain ⟨x', y', z', rests, cut⟩ := ih _ (by have := splits.weight; omega) hy heavy' rfl
      exact ⟨x', y', z', .head ⟨z, splits, hz⟩ rests, cut⟩

/-- Go down an incomplete proof, towards the missing claim, to the step at which the weight falls below `m`. -/
theorem Rests.exists_cut (h : C.Rests s x y) (heavy : m ≤ C.weight x) (light : C.weight y < m) :
    ∃ x' y' z, C.Rests s x x' ∧ C.Splits x' y' z ∧ C.holds z s ∧ C.Rests s y' y ∧
      m ≤ C.weight x' ∧ C.weight y' < m := by
  induction h with
  | refl => omega
  | @tail u y upper step ih =>
    obtain light' | heavy' := lt_or_ge (C.weight u) m
    · obtain ⟨x', y', z, upper, splits, hz, lower, weights⟩ := ih light'
      exact ⟨x', y', z, upper, splits, hz, lower.tail step, weights⟩
    · obtain ⟨z, splits, hz⟩ := step
      exact ⟨u, y, z, upper, splits, hz, .refl, heavy', light⟩

/-! ## The two layers -/

/-- A proof is an incomplete proof and two proofs, each of half its weight. -/
theorem AlwaysSplit.double_claims (h : C.AlwaysSplit) (hm : 2 ≤ m) :
    ∀ j, FollowsFrom (C.decided m m) (C.decided (2 * m) m j)
  | .inr p => .of_mem (C.decided m m) (.inr p)
  | .inl x => fun s ⟨bound, hx⟩ => by
    obtain light | heavy := lt_or_ge (C.weight x) m
    · exact ⟨.inl x, .inl x, .inl x, ⟨light, hx⟩, ⟨light, hx⟩, ⟨light, hx⟩, fun _ h _ _ => ⟨bound, h.2⟩⟩
    · obtain ⟨x', y, z, rests, splits, heavy', hy, hz⟩ := h.exists_cut hm hx heavy
      exact ⟨.inr (x, x'), .inl y, .inl z, ⟨by omega, rests⟩, hy, hz,
        fun s rests hy hz => ⟨bound, rests.2.holds (splits.sound s hy.2 hz.2)⟩⟩

variable (C) in
/-- An incomplete proof is two incomplete proofs of half its weight, and a proof that branches off between them. -/
theorem double_incomplete (m : ℕ) : ∀ j, FollowsFrom (C.decided (2 * m) m) (C.decided (2 * m) (2 * m) j)
  | .inl x => .of_mem (C.decided (2 * m) m) (.inl x)
  | .inr (x, y) => fun s ⟨bound, h⟩ => by
    obtain light | heavy := lt_or_ge (C.weight x) (C.weight y + m)
    · exact ⟨.inr (x, y), .inr (x, y), .inr (x, y), ⟨light, h⟩, ⟨light, h⟩, ⟨light, h⟩, fun _ h _ _ => ⟨bound, h.2⟩⟩
    · obtain ⟨x', y', z, upper, splits, hz, lower, heavy', light'⟩ := h.exists_cut heavy (by omega)
      have := upper.weight_le
      have := lower.weight_le
      have := splits.weight
      exact ⟨.inr (x, x'), .inl z, .inr (y', y), ⟨by omega, upper⟩, ⟨by omega, hz⟩, ⟨light', lower⟩,
        fun s upper hz lower => ⟨bound, upper.2.trans (.head ⟨z, splits, hz.2⟩ lower.2)⟩⟩

/-- At the start only the lightest claims are decided, and no incomplete proof has a step. -/
theorem hasDepth_start (light : ∀ x, C.weight x < 2 → HasDepth S d (truth (C.holds x))) :
    ∀ j, HasDepth S d (truth (C.decided 2 1 j))
  | .inl x => by
    by_cases hx : C.weight x < 2
    · rw [show C.decided 2 1 (.inl x) = C.holds x from funext fun _ => propext (and_iff_right hx)]
      exact light x hx
    · exact (HasDepth.const 0).congr fun s => ite_eq_right fun h => hx h.1
  | .inr (x, y) => by
    obtain rfl | ne := eq_or_ne x y
    · exact (HasDepth.const 1).congr fun s => ite_eq_left ⟨Nat.lt_succ_self _, .refl⟩
    · exact (HasDepth.const 0).congr fun s => ite_eq_right fun ⟨_, h⟩ => by have := h.eq_or_lighter.resolve_left ne; omega

variable [Fintype I]

/-- After `t` doublings. -/
theorem AlwaysSplit.circ_decided (h : C.AlwaysSplit) (few : Fintype.card (I ⊕ I × I) ≤ 2 ^ k)
    (light : ∀ x, C.weight x < 2 → HasDepth S k (truth (C.holds x))) (t : ℕ) :
    Circ S ((2 * t + 1) * 2 ^ (4 * k + 2)) ((2 * t + 1) * (2 + 3 * k))
      (Set.range fun j => truth (C.decided (2 * 2 ^ t) (2 ^ t) j)) := by
  have layer {S : Set (X → F2)} {f : I ⊕ I × I → X → F2} (hf : ∀ j, HasDepth S (2 + 3 * k) (f j)) :
      Circ S (2 ^ (4 * k + 2)) (2 + 3 * k) (Set.range f) :=
    (Computes.range fun j => (hf j).circ).mono ((Nat.mul_le_mul_right _ few).trans_eq (by ring)) le_rfl
  induction t with
  | zero => exact (layer fun j => (hasDepth_start light j).mono (by omega)).mono (by omega) (by omega)
  | succ t ih =>
    have incomplete := layer fun j => (C.double_incomplete (2 ^ t) j).hasDepth few
    have claims := layer fun j => (h.double_claims (Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos t)) j).hasDepth few
    rw [pow_succ' 2 t]
    exact (claims.comp (incomplete.comp ih)).mono (le_of_eq (by ring)) (le_of_eq (by ring))

/-- Among `2 ^ k` claims that always split, one of weight `2 ^ k` is decided in size `2 ^ O(k)` and depth `O(k²)`. -/
theorem AlwaysSplit.circ (h : C.AlwaysSplit) (hk : 1 ≤ k) (few : Fintype.card I ≤ 2 ^ k)
    (light : ∀ x, C.weight x < 2 → HasDepth S k (truth (C.holds x))) (hx : C.weight x ≤ 2 ^ k) :
    Circ S (2 ^ (33 * k)) (33 * k ^ 2) {truth (C.holds x)} := by
  have two : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  have pairs : Fintype.card (I ⊕ I × I) ≤ 2 ^ (3 * k) := calc
    _ = Fintype.card I * (1 + Fintype.card I) := by rw [Fintype.card_sum, Fintype.card_prod]; ring
    _ ≤ 2 ^ k * (2 ^ 1 * 2 ^ k) := Nat.mul_le_mul few (by omega)
    _ ≤ 2 ^ k * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two)
    _ = _ := by ring
  have decided := h.circ_decided pairs (fun x hx => (light x hx).mono (by omega)) k
  refine (decided.mono ?_ ?_).mono_outputs (Set.singleton_subset_iff.2 ⟨.inl x, ?_⟩)
  · calc _ ≤ 2 ^ (2 * k) * 2 ^ (4 * (3 * k) + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · calc _ ≤ 3 * k * (11 * k) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  · exact congrArg truth (funext fun s => propext (and_iff_right (by omega)))

end Claims

end LogDepthKeys

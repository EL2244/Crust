import TractableCSP.TaylorAlgebras.Quotients

/-!
# The structure of Taylor algebras (Section 6)

A smallest quotient S of a Taylor algebra without absorption is rigid: in a subdirect subalgebra of a power of S, whenever
there is a minimal dependency between coordinates, each of them is a function of the others. If this happens only between
pairs of coordinates, then S is subdirectly complete. A dependency between three or more yields an addition, and then S is
affine.

Lemmas 6.1 and 6.2 are in `TaylorAlgebras/Absorption.lean`.
-/

namespace TractableCSP
open Function Finset Classical
variable {ℓ d : ℕ} {A B S X Y J : Type} [Alg ℓ A] [Alg ℓ B] [Alg ℓ S] {t : Term ℓ X}

/-- What is known of S: it is simple, and it has no absorption with respect to the transitive term t of Lemma 6.1. -/
structure Rigid (S : Type) [Alg ℓ S] (t : Term ℓ X) : Prop where
  simple : IsSimple S
  transitive : IsTransitive t S
  no_absorption : ¬ HasAbsorbing S t

/-! ## Dependencies between coordinates -/

/-- The projection of R onto the coordinates in T is all of S^T. -/
def ProjectsOnto (R : Set (J → S)) (T : Finset J) : Prop := ∀ y : J → S, ∃ x ∈ R, ∀ j ∈ T, x j = y j

/-- **Lemma 6.3.** A coordinate that is not independent of some free coordinates is a homomorphism of them. -/
theorem Rigid.exists_hom [Finite S] [Finite J] (rigid : Rigid S t) {R : Set (J → S)} {T : Finset J} {k : J}
    (closed : Closed R) (onto : ∀ a, ∃ x ∈ R, x k = a) (free : ProjectsOnto R T)
    (dependent : ¬ ProjectsOnto R (insert k T)) :
    ∃ h : (J → S) → S, IsHom h ∧ ∀ x ∈ R, ∀ y, (∀ j ∈ T, x j = y j) → x k = h y := by
  let Q (a : S) (y : J → S) := ∃ x ∈ R, x k = a ∧ ∀ j ∈ T, x j = y j
  have closedQ : Closed₂ Q := fun a y adjacent => by
    choose x mem value agree using adjacent
    exact ⟨w x, closed x mem, by simp [value], fun j hj => by simp [agree _ j hj]⟩
  have neighbor (y : J → S) : ∃ a, Q a y := let ⟨x, mem, agree⟩ := free y; ⟨_, x, mem, rfl, agree⟩
  -- By the absorption theorem and simplicity, no two values have a common neighbor.
  obtain ⟨θ, congruence, proper, contains⟩ := absorption_theorem rigid.transitive rigid.no_absorption
    (not_hasAbsorbing_power rigid.no_absorption) closedQ
    (fun a => let ⟨x, mem, value⟩ := onto a; ⟨x, x, mem, value, fun _ _ => rfl⟩) neighbor
    fun full => dependent fun y => by simpa using full (y k) y
  have unique {a b y} (ha : Q a y) (hb : Q b y) : a = b := rigid.simple θ congruence proper a b (contains a b ⟨y, ha, hb⟩)
  choose h adjacent using neighbor
  exact ⟨h, fun y => unique (adjacent _) (closedQ _ _ fun i => adjacent (y i)),
    fun x mem y agree => unique ⟨x, mem, rfl, agree⟩ (adjacent y)⟩

/-- The map g is a homomorphism on A × B. -/
def IsHom₂ (g : A → B → S) : Prop := ∀ (x : Fin ℓ → A) (y : Fin ℓ → B), g (w x) (w y) = w fun i => g (x i) (y i)

omit [Alg ℓ S] in
/-- A proper relation has a minimal set of coordinates onto which it does not project. -/
theorem exists_minimal_dependency [Finite J] {R : Set (J → S)} (proper : R ≠ Set.univ) :
    ∃ T, ¬ ProjectsOnto R T ∧ ∀ k ∈ T, ProjectsOnto R (T.erase k) := by
  have := Fintype.ofFinite J
  obtain ⟨T, minimal⟩ := exists_minimal_of_wellFoundedLT (¬ ProjectsOnto R ·)
    ⟨univ, fun free => proper (Set.eq_univ_of_forall fun y => by simpa [← funext_iff] using free y)⟩
  exact ⟨T, minimal.prop, fun k mem => not_not.1 (minimal.not_prop_of_lt (erase_ssubset mem))⟩

/-- If S is not subdirectly complete, then some homomorphism from S² to S is bijective in each argument. -/
theorem Rigid.exists_latin_square [Finite S] (rigid : Rigid S t) (incomplete : ¬ SubdirectlyComplete S) :
    ∃ g : S → S → S, IsHom₂ g ∧ (∀ b, Injective (g · b)) ∧ ∀ a, Injective (g a) := by
  simp only [SubdirectlyComplete, not_forall] at incomplete
  obtain ⟨J, _, R, closed, ⟨x₀, mem₀⟩, subdirect, irredundant, proper⟩ := incomplete
  -- In a minimal dependency T, each coordinate is a function of the others.
  obtain ⟨T, dependent, free⟩ := exists_minimal_dependency proper
  choose h hom determines using fun k (hk : k ∈ T) =>
    rigid.exists_hom closed (subdirect k) (free k hk) (by rwa [insert_erase hk])
  have last {k} (hk : k ∈ T) {x y} (hx : x ∈ R) (hy : y ∈ R) (agree : ∀ j ∈ T.erase k, x j = y j) : x k = y k :=
    (determines k hk x hx y agree).trans (determines k hk y hy y fun _ _ => rfl).symm
  -- It has three coordinates, because R is nonempty, subdirect and irredundant.
  obtain ⟨k, hk⟩ : ∃ k, k ∈ T := by
    by_contra! empty
    exact dependent fun y => ⟨x₀, mem₀, fun j hj => (empty j hj).elim⟩
  obtain ⟨i, hi, ik⟩ : ∃ i ∈ T, i ≠ k := by
    by_contra! single
    exact dependent fun y => (subdirect k (y k)).imp fun x hx => ⟨hx.1, fun j hj => single j hj ▸ hx.2⟩
  obtain ⟨j, hj, jk, ji⟩ : ∃ j ∈ T, j ≠ k ∧ j ≠ i := by
    by_contra! pair
    refine ik (irredundant i k fun x hx y hy => ⟨fun same => last hk hx hy ?_, fun same => last hi hx hy ?_⟩) <;>
      simp only [mem_erase] <;> grind only
  -- The function for k is injective in every other coordinate of T.
  have injective {i} (hi : i ∈ T) (ik : i ≠ k) (y : J → S) : Injective fun a => h k hk (update y i a) := by
    intro a b (same : h k hk _ = h k hk _)
    choose x mem agree using fun a => free k hk (update y i a)
    have : x a i = x b i := last hi (mem a) (mem b) fun j hj => by
      by_cases jk : j = k
      · rw [jk, determines k hk _ (mem a) _ (agree a), determines k hk _ (mem b) _ (agree b), same]
      · simp [agree _ j (mem_erase.2 ⟨jk, mem_of_mem_erase hj⟩), ne_of_mem_erase hj]
    simpa [agree _ i (mem_erase.2 ⟨ik, hi⟩)] using this
  -- Fix all of its arguments but two.
  refine ⟨fun a b => h k hk (update (update x₀ i a) j b), fun a b => ?_, fun b => ?_, fun a => injective hj jk _⟩
  · refine (congrArg _ (funext fun l => ?_)).trans (hom k hk _)
    simp only [w_apply, update_apply]
    split_ifs <;> simp
  · simpa only [update_comm ji] using injective hi ik (update x₀ j b)

/-! ## Lemma 6.4 -/

/-- **Step 1.** Permuting the rows and the columns of the square gives an addition with a zero. -/
theorem exists_addition [Finite S] [Nonempty S] {g : S → S → S} (hom : IsHom₂ g) (left : ∀ b, Injective (g · b))
    (right : ∀ a, Injective (g a)) :
    ∃ (add : S → S → S) (zero : S), IsHom₂ add ∧ (∀ a, add zero a = a) ∧ (∀ a, add a zero = a) ∧
      ∀ a, ∃ b, add b a = zero := by
  obtain ⟨c⟩ := ‹Nonempty S›
  choose α hα using Finite.injective_iff_surjective.1 (left c)
  choose β hβ using Finite.injective_iff_surjective.1 (right c)
  dsimp only at hα
  have homα : IsHom α := fun x => left c (by simpa [hα] using (hom (fun i => α (x i)) fun _ => c).symm)
  have homβ : IsHom β := fun x => right c (by simpa [hβ] using (hom (fun _ => c) fun i => β (x i)).symm)
  have undoα (a : S) : α (g a c) = a := left c (hα _)
  have undoβ (a : S) : β (g c a) = a := right c (hβ _)
  refine ⟨fun a b => g (α a) (β b), g c c, fun x y => by simp only [homα _, homβ _, hom _ _],
    by simp [undoα, hβ], by simp [undoβ, hα], fun a => ?_⟩
  obtain ⟨b, inverse⟩ := Finite.injective_iff_surjective.1 (left (β a)) (g c c)
  exact ⟨g b c, by simpa only [undoα] using inverse⟩

/-- Two homomorphisms that agree on a row and on a column are equal. This is Lemma 6.2 for the set on which they agree. -/
theorem IsHom₂.eq_of_cross (none : ¬ HasAbsorbing A t) (transitive : IsTransitive t B) {f g : A → B → S} (a₀ : A) (b₀ : B)
    (homs : IsHom₂ f ∧ IsHom₂ g) (row : ∀ b, f a₀ b = g a₀ b) (column : ∀ a, f a b₀ = g a b₀) : ∀ a b, f a b = g a b :=
  full_of_center (R := fun a b => f a b = g a b) none transitive
    (fun x y same => by simp only [homs.1 _ _, homs.2 _ _, same])
    (fun a => ⟨b₀, column a⟩) row

/-- The operation w commutes with the addition. -/
abbrev IsLinear (S : Type) [Alg ℓ S] [Add S] : Prop := IsHom₂ fun a b : S => a + b

/-- **Step 2.** The addition makes S an abelian group. -/
theorem Rigid.exists_group [Finite S] [Nonempty S] (rigid : Rigid S t) (incomplete : ¬ SubdirectlyComplete S) :
    ∃ _ : AddCommGroup S, IsLinear S := by
  obtain ⟨g, square, left, right⟩ := rigid.exists_latin_square incomplete
  obtain ⟨add, zero, hom, zero_add, add_zero, inverse⟩ := exists_addition square left right
  choose neg neg_add using inverse
  -- Both laws hold when the first or the last summand is zero, and so they always hold.
  have comm : ∀ a b, add a b = add b a :=
    IsHom₂.eq_of_cross rigid.no_absorption rigid.transitive zero zero (by simp [IsHom₂, hom _ _])
      (by simp [zero_add, add_zero]) (by simp [zero_add, add_zero])
  have assoc (b : S) : ∀ a c, add (add a b) c = add a (add b c) :=
    IsHom₂.eq_of_cross rigid.no_absorption rigid.transitive zero zero (by simp [IsHom₂, ← hom _ _])
      (by simp [zero_add]) (by simp [add_zero])
  let _ : Add S := ⟨add⟩
  let _ : Zero S := ⟨zero⟩
  let _ : Neg S := ⟨neg⟩
  exact ⟨{ AddGroup.ofLeftAxioms (fun a b => assoc b a) zero_add neg_add with add_comm := comm }, hom⟩

section Group
variable [AddCommGroup S] (rigid : Rigid S t) (linear : IsLinear S)
include linear

/-- Every term is linear too. -/
theorem IsHom₂.realize_add (s : Term ℓ Y) (x y : Y → S) : s.realize x + s.realize y = s.realize fun i => x i + y i := by
  induction s with
  | var i => rfl
  | func f s ih => cases f; exact (linear _ _).trans (congrArg w (funext ih))

include rigid

/-- **Step 2, concluded.** For a prime divisor p of |S|, the homomorphism x ↦ px is not injective, by Cauchy's theorem. So
by simplicity it is zero. -/
theorem Rigid.exists_prime [Finite S] [Nontrivial S] : ∃ p, p.Prime ∧ p ≤ Nat.card S ∧ ∀ a : S, p • a = 0 := by
  have hom (n : ℕ) : IsHom fun a : S => n • a := by
    induction n with
    | zero => exact fun x => by simp
    | succ n ih => exact fun x => by simpa only [succ_nsmul, ← ih x] using linear (fun i => n • x i) x
  obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := S)).ne'
  have := Fact.mk prime
  obtain ⟨g, order⟩ := exists_prime_addOrderOf_dvd_card' p divides
  have killed : p • g = 0 := order ▸ addOrderOf_nsmul_eq_zero g
  refine ⟨p, prime, Nat.le_of_dvd Nat.card_pos divides, fun a => byContradiction fun nonzero => ?_⟩
  have injective := rigid.simple.injective (hom p) fun constant => nonzero (by simpa using constant a 0)
  obtain rfl : g = 0 := injective (killed.trans (nsmul_zero p).symm)
  exact prime.ne_one (order.symm.trans addOrderOf_zero)

/-- The identity h(x + y) + h(0) = h(x) + h(y) of (6.1), in the form that is used. -/
theorem Rigid.hom_difference [Finite J] {h : (J → S) → S} (hom : IsHom h) (x y z : J → S) :
    h (x - y + z) = h x - h y + h z := by
  have sum (x y : Fin ℓ → S) : (w fun i => x i + y i) = w x + w y := (linear x y).symm
  have sum' (x y : Fin ℓ → J → S) : w x + w y = w fun i => x i + y i := funext fun j => linear _ _
  have additive : ∀ x y, h (x + y) + h 0 = h x + h y :=
    IsHom₂.eq_of_cross (not_hasAbsorbing_power rigid.no_absorption) rigid.transitive.power 0 0
      (by simp [IsHom₂, sum', hom _, sum]) (by simp [add_comm]) (by simp)
  have first := additive (x - y) y
  rw [sub_add_cancel] at first
  rw [eq_sub_of_add_eq (additive (x - y) z), eq_sub_of_add_eq first]
  abel

/-- Every subdirect subalgebra of a power of S is closed under x - y + z. -/
theorem Rigid.difference_mem [Finite S] [Finite J] {R : Set (J → S)} (closed : Closed R)
    (subdirect : ∀ j a, ∃ x ∈ R, x j = a) {x y z : J → S} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) : x - y + z ∈ R := by
  -- Some tuple of R has the right values on a maximal set of free coordinates. The others are homomorphisms of these.
  have := Fintype.ofFinite J
  obtain ⟨T, free, maximal⟩ := (Set.toFinite {T | ProjectsOnto R T}).exists_maximal ⟨∅, fun _ => ⟨x, hx, by simp⟩⟩
  obtain ⟨u, mem, agree⟩ := free (x - y + z)
  suffices same : ∀ k, u k = (x - y + z) k from funext same ▸ mem
  intro k
  by_cases hk : k ∈ T
  · exact agree k hk
  obtain ⟨h, hom, determines⟩ := rigid.exists_hom closed (subdirect k) free
    fun larger => hk (maximal larger (subset_insert k T) (mem_insert_self k T))
  have value {x} (mem : x ∈ R) : h x = x k := (determines x mem x fun _ _ => rfl).symm
  rw [determines u mem _ agree, rigid.hom_difference linear hom, value hx, value hy, value hz]
  rfl

/-- **Step 3.** Some term defines x - y + z. -/
theorem Rigid.exists_difference_term [Finite S] : ∃ m : Term ℓ (Fin 3), ∀ x : Fin 3 → S, m.realize x = x 0 - x 1 + x 2 := by
  -- The projections and the constant maps generate a subdirect subalgebra. So a term with constants defines x - y + z.
  let generators (i : Fin 3 ⊕ S) (x : Fin 3 → S) : S := Sum.elim x id i
  obtain ⟨s, defines⟩ := rigid.difference_mem linear (closed_range_realize generators)
    (fun _ a => ⟨_, ⟨.var (.inr a), rfl⟩, rfl⟩) ⟨.var (.inl 0), rfl⟩ ⟨.var (.inl 1), rfl⟩ ⟨.var (.inl 2), rfl⟩
  -- By linearity and idempotence, the constants may be replaced by x.
  refine ⟨s.relabel (Sum.elim id fun _ => 0), fun x => ?_⟩
  have value (x : Fin 3 → S) : s.realize (Sum.elim x id) = x 0 - x 1 + x 2 := by simpa [generators] using congrFun defines x
  have shift : (s.relabel (Sum.elim id fun _ => 0)).realize x + s.realize (Sum.elim (fun _ => 0) id) =
      s.realize (fun _ => x 0) + s.realize (Sum.elim (fun i => x i - x 0) id) := by
    rw [Term.realize_relabel, linear.realize_add, linear.realize_add]
    exact congrArg s.realize (funext fun i => by cases i <;> simp)
  rw [eq_sub_of_add_eq shift, value, value, Term.realize_const]
  abel

end Group

/-- **Lemma 6.4.** If S is not subdirectly complete, then it is p-affine for some prime p ≤ |S|. -/
theorem Rigid.affine [Finite S] [Nontrivial S] (rigid : Rigid S t) (incomplete : ¬ SubdirectlyComplete S) :
    ∃ (_ : AddCommGroup S) (p : ℕ), p ≤ Nat.card S ∧ IsAffine p S := by
  obtain ⟨group, linear⟩ := rigid.exists_group incomplete
  obtain ⟨p, prime, small, exponent⟩ := rigid.exists_prime linear
  exact ⟨group, p, small, prime, exponent, fun x y => (linear x y).symm, rigid.exists_difference_term linear⟩

/-- **Proposition 5.5.** A Taylor algebra with at least two elements has a proper absorbing subalgebra, or a quotient with
at least two elements that is subdirectly complete or affine. -/
theorem three_cases (A : Type) [Alg ℓ A] [Finite A] [Nontrivial A] (taylor : TaylorAlg A) (small : Nat.card A ≤ d) :
    (∃ (X : Type) (_ : Finite X) (t : Term ℓ X), Nat.card X ≤ voteArity d ℓ ∧ HasAbsorbing A t) ∨
    ∃ (S : Type) (_ : Alg ℓ S) (_ : Finite S) (_ : Nontrivial S), HasQuotient A S ∧
      (SubdirectlyComplete S ∨ ∃ (_ : AddCommGroup S) (p : ℕ), p ≤ d ∧ IsAffine p S) := by
  refine or_iff_not_imp_left.2 fun no_absorption => ?_
  obtain ⟨S, algebra, finite, nontrivial, quotient, simple⟩ := exists_simple_quotient A
  have smallS : Nat.card S ≤ d := quotient.card_le.trans small
  have none {X : Type} [Finite X] (t : Term ℓ X) (arity : Nat.card X ≤ voteArity d ℓ) : ¬ HasAbsorbing S t :=
    fun absorbing => no_absorption ⟨X, ‹_›, t, arity, quotient.hasAbsorbing absorbing⟩
  have binary : Nat.card Bool ≤ voteArity d ℓ := le_max_of_le_right (by have := Nat.card_pos (α := S); simp; omega)
  have leaves : Nat.card (Fin (Nat.card S) → Fin ℓ) ≤ voteArity d ℓ :=
    le_max_of_le_left (by simpa using Nat.pow_le_pow_right (Nat.le_of_succ_le taylor.1) smallS)
  have rigid : Rigid S (Term.tree ℓ (Nat.card S)) :=
    ⟨simple, tree_transitive (taylor.quotient quotient) fun s => none s binary, none _ leaves⟩
  refine ⟨S, algebra, finite, nontrivial, quotient, or_iff_not_imp_left.2 fun incomplete => ?_⟩
  obtain ⟨group, p, le, affine⟩ := rigid.affine incomplete
  exact ⟨group, p, le.trans smallS, affine⟩

end TractableCSP

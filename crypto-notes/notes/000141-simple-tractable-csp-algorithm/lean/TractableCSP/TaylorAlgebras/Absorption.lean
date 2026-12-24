import TractableCSP.Algebras

/-!
# The absorption theorem (Lemmas 6.1 and 6.2, and the proof of Lemma 6.3)

In a Taylor algebra without absorbing subalgebras, a proper subdirect relation, seen as a bipartite graph, is disconnected.
This theorem of Barto and Kozik is used twice: for the three cases, and for the loop lemma.
-/

namespace TractableCSP
open Function Classical
variable {ℓ : ℕ} {A B X J : Type} [Alg ℓ A] [Alg ℓ B] {t : Term ℓ X}

/-- The relation is closed under w, as a subset of A × B. -/
def Closed₂ (R : A → B → Prop) : Prop := ∀ (x : Fin ℓ → A) (y : Fin ℓ → B), (∀ i, R (x i) (y i)) → R (w x) (w y)

/-- The neighbors of an element form a closed set, by idempotence. -/
theorem Closed₂.neighbors {R : A → B → Prop} (closed : Closed₂ R) (a : A) : Closed {b | R a b} :=
  fun y adjacent => by simpa using closed (fun _ => a) y adjacent

theorem Closed₂.realize {R : A → B → Prop} (closed : Closed₂ R) (t : Term ℓ X) {x : X → A} {y : X → B}
    (adjacent : ∀ i, R (x i) (y i)) : R (t.realize x) (t.realize y) := by
  induction t with
  | var i => exact adjacent i
  | func f t ih => cases f; exact closed _ _ ih

/-- A congruence is a closed equivalence relation. -/
structure IsCongruence (θ : A → A → Prop) : Prop extends Equivalence θ where
  closed : Closed₂ θ

/-- Without absorption, a nonempty absorbing set contains everything. -/
theorem Absorbing.mem_of_nonempty {C : Set A} (absorbing : Absorbing t C) (none : ¬ HasAbsorbing A t)
    (nonempty : C.Nonempty) (a : A) : a ∈ C :=
  byContradiction fun outside => none ⟨C, absorbing, nonempty, fun all => outside (all ▸ Set.mem_univ a)⟩

/-! ## A term that can be steered anywhere -/

/-- The term takes every value on A, even when one of its arguments is prescribed. -/
def IsTransitive (t : Term ℓ X) (A : Type) [Alg ℓ A] : Prop := ∀ i (b a : A), ∃ x : X → A, x i = b ∧ t.realize x = a

/-- The complete tree of depth n, with distinct variables at the leaves. A leaf is named by its path from the root. -/
def Term.tree (ℓ : ℕ) : ∀ n, Term ℓ (Fin n → Fin ℓ)
  | 0 => .var Fin.elim0
  | n + 1 => .app fun i => (tree ℓ n).relabel fun leaf => Fin.cons i leaf

/-- If an argument in C at the position i forces the value of w into C, then C is absorbing with respect to either side of
the Taylor identity for i. -/
theorem IsTaylor.absorbing_of_forces (taylor : TaylorAlg A) {C : Set A} {i : Fin ℓ}
    (forces : ∀ y : Fin ℓ → A, y i ∈ C → w y ∈ C) : ∃ s : Term ℓ Bool, Absorbing s C := by
  obtain ⟨left, right, hl, hr, identity⟩ := taylor.2 i
  refine ⟨.app fun j => .var (left j), fun y mem => forces y (mem i), fun x atMostOne => ?_⟩
  have side (j : Fin ℓ) : x (left j) = if left j then x true else x false := by cases left j <;> rfl
  simp only [Term.realize_app, Term.realize_var, side]
  by_cases first : x true ∈ C
  · exact forces _ (by simpa [hl])
  · have second : x false ∈ C := byContradiction fun second => Bool.noConfusion (atMostOne first second)
    rw [identity]
    exact forces _ (by simpa [hr])

/-- **Lemma 6.1.** If no binary term has a proper absorbing subalgebra, then the tree of depth |A| is transitive. -/
theorem tree_transitive [Finite A] (taylor : TaylorAlg A) (none : ∀ s : Term ℓ Bool, ¬ HasAbsorbing A s) :
    IsTransitive (Term.tree ℓ (Nat.card A)) A := by
  intro leaf b a
  let values (n : ℕ) (leaf : Fin n → Fin ℓ) := {a | ∃ x : _ → A, x leaf = b ∧ (Term.tree ℓ n).realize x = a}
  -- The subtrees that do not contain the leaf take all values independently.
  have step (n leaf) (y : Fin ℓ → A) : y (leaf 0) ∈ values n (Fin.tail leaf) → w y ∈ values (n + 1) leaf := by
    intro ⟨x, prescribed, value⟩
    refine ⟨fun l => if l 0 = leaf 0 then x (Fin.tail l) else y (l 0), by simpa, congrArg w (funext fun i => ?_)⟩
    by_cases same : i = leaf 0 <;> simp [same, value, comp_def]
  -- So on the way to the root, the set of values grows until it is all of A.
  have grows (n leaf) : values n leaf = Set.univ ∨ n < (values n leaf).ncard := by
    induction n with
    | zero => exact .inr ((Set.ncard_pos (Set.toFinite _)).2 ⟨b, fun _ => b, rfl, rfl⟩)
    | succ n ih =>
      have sub : values n (Fin.tail leaf) ⊆ values (n + 1) leaf := fun a mem => by simpa using step n leaf (fun _ => a) mem
      by_cases all : values n (Fin.tail leaf) = Set.univ
      · exact .inl (Set.eq_univ_of_univ_subset (all ▸ sub))
      have large := (ih _).resolve_left all
      refine .inr (Nat.lt_of_le_of_lt large (Set.ncard_lt_ncard ⟨sub, fun back => ?_⟩))
      obtain ⟨s, absorbing⟩ := taylor.absorbing_of_forces fun y mem => back (step n leaf y mem)
      exact none s ⟨_, absorbing, ⟨b, fun _ => b, rfl, Term.realize_const _ b⟩, all⟩
  have all := (grows _ leaf).resolve_right (not_lt.2 (Set.ncard_le_card _))
  exact Set.eq_univ_iff_forall.1 all a

/-! ## Powers -/

theorem IsTaylor.power (taylor : TaylorAlg A) : TaylorAlg (J → A) := by
  refine ⟨taylor.1, fun i => ?_⟩
  obtain ⟨left, right, hl, hr, identity⟩ := taylor.2 i
  exact ⟨left, right, hl, hr, fun x y => funext fun j => by simp only [w_apply, ite_apply, identity]⟩

theorem IsTransitive.power (transitive : IsTransitive t A) : IsTransitive t (J → A) := fun i b a => by
  choose x prescribed value using fun j => transitive i (b j) (a j)
  exact ⟨fun i j => x j i, funext prescribed, funext fun j => by simpa using value j⟩

theorem not_hasAbsorbing_power [Finite J] (none : ¬ HasAbsorbing A t) : ¬ HasAbsorbing (J → A) t := by
  refine fun ⟨C, absorbing, nonempty, proper⟩ => proper (Set.eq_univ_of_forall fun y => ?_)
  have := Fintype.ofFinite J
  suffices ∀ T : Finset J, ∃ x ∈ C, ∀ j ∈ T, x j = y j by
    obtain ⟨x, mem, agree⟩ := this Finset.univ
    exact (funext fun j => agree j (Finset.mem_univ j)) ▸ mem
  intro T
  induction T using Finset.induction with
  | empty => exact nonempty.imp fun x mem => ⟨mem, by simp⟩
  | insert k T new ih =>
    -- Among the tuples of C that agree with y on T, the values of the next coordinate form an absorbing set.
    let next := {a | ∃ x ∈ C, (∀ j ∈ T, x j = y j) ∧ x k = a}
    have lift (a : A) : ∃ x : J → A, (a ∈ next → x ∈ C) ∧ (∀ j ∈ T, x j = y j) ∧ x k = a := by
      by_cases mem : a ∈ next
      · exact mem.imp fun _ h => ⟨fun _ => h.1, h.2⟩
      · exact ⟨update y k a, fun h => (mem h).elim, fun j hj => update_of_ne (ne_of_mem_of_not_mem hj new) .., by simp⟩
    choose x inside agree value using lift
    have : Absorbing t next :=
      ⟨fun a mem => ⟨w fun i => x (a i), absorbing.closed _ fun i => inside _ (mem i),
          fun j hj => by simp [agree _ j hj], by simp [value]⟩,
        fun a atMostOne => ⟨t.realize fun i => x (a i), absorbing.absorbs _ (atMostOne.anti fun i => mt (inside _)),
          fun j hj => by simp [agree _ j hj], by simp [value]⟩⟩
    obtain ⟨x₀, mem₀, agree₀⟩ := ih
    exact ⟨x (y k), inside _ (this.mem_of_nonempty none ⟨_, x₀, mem₀, agree₀, rfl⟩ _), by simpa [value] using agree _⟩

/-! ## Relations -/

variable {R : A → B → Prop}

/-- **Lemma 6.2.** If every element of A has a neighbor, and one of them is adjacent to all of B, then they all are. -/
theorem full_of_center (none : ¬ HasAbsorbing A t) (transitive : IsTransitive t B) (closed : Closed₂ R)
    (onto : ∀ a, ∃ b, R a b) {a₀ : A} (central : ∀ b, R a₀ b) (a : A) : ∀ b, R a b := by
  -- The elements that are adjacent to all of B form an absorbing set.
  refine Absorbing.mem_of_nonempty (C := {a | ∀ b, R a b}) ⟨fun x mem b => ?_, fun x atMostOne b => ?_⟩ none ⟨a₀, central⟩ a
  · simpa using closed x (fun _ => b) fun i => mem i b
  · by_cases all : ∀ i b, R (x i) b
    · simpa using closed.realize t fun i => all i b
    -- Give the exceptional argument one of its neighbors, and steer the term to b with the others.
    obtain ⟨i, exception⟩ := not_forall.1 all
    obtain ⟨c, adjacent⟩ := onto (x i)
    obtain ⟨y, rfl, rfl⟩ := transitive i c b
    refine closed.realize t fun j => byContradiction fun fails => ?_
    obtain rfl : i = j := atMostOne exception fun h => fails (h _)
    exact fails adjacent

/-- The paper's R': the pairs that have a common neighbor. -/
def CommonNeighbor (R : A → B → Prop) (a a' : A) : Prop := ∃ b, R a b ∧ R a' b

theorem Closed₂.commonNeighbor (closed : Closed₂ R) : Closed₂ (CommonNeighbor R) := fun x x' common => by
  choose b first second using common
  exact ⟨w b, closed x b first, closed x' b second⟩

/-- If any two elements have a common neighbor, then the relation is full. -/
theorem full_of_commonNeighbor [Finite A] (transitive : IsTransitive t A) (noneA : ¬ HasAbsorbing A t)
    (noneB : ¬ HasAbsorbing B t) (closed : Closed₂ R) (onto : ∀ b, ∃ a, R a b) (common : ∀ a a', CommonNeighbor R a a')
    (a : A) (b : B) : R a b := by
  -- Any number of elements have a common neighbor, by Lemma 6.2 once for each additional element.
  have many (T : Finset A) : ∀ a a', CommonNeighbor (fun a b => R a b ∧ ∀ c ∈ T, R c b) a a' := by
    induction T using Finset.induction with
    | empty => simpa using common
    | insert c T _ ih =>
      have closed' : Closed₂ fun a b => R a b ∧ ∀ c' ∈ insert c T, R c' b := fun x y h =>
        ⟨closed x y fun i => (h i).1, fun c' mem => closed.neighbors c' y fun i => (h i).2 c' mem⟩
      have central (a : A) : CommonNeighbor (fun a b => R a b ∧ ∀ c' ∈ insert c T, R c' b) c a := by
        obtain ⟨b, ⟨first, others⟩, second, -⟩ := ih c a
        have all : ∀ c' ∈ insert c T, R c' b := by simpa [first] using others
        exact ⟨b, ⟨first, all⟩, second, all⟩
      exact full_of_center noneA transitive closed'.commonNeighbor (fun a => ⟨c, (central a).imp fun _ => And.symm⟩) central
  -- So some element of B is adjacent to all of A. Apply Lemma 6.2 with the sides exchanged.
  have := Fintype.ofFinite A
  obtain ⟨b₀, ⟨-, central⟩, -⟩ := many Finset.univ a a
  exact full_of_center (R := fun b a => R a b) noneB transitive (fun y x => closed x y) onto
    (fun a => central a (Finset.mem_univ a)) b a

/-- **The absorption theorem.** Without absorption, a proper subdirect relation is disconnected: the pairs that have a
common neighbor lie in a proper congruence. -/
theorem absorption_theorem [Finite A] (transitive : IsTransitive t A) (noneA : ¬ HasAbsorbing A t)
    (noneB : ¬ HasAbsorbing B t) (closed : Closed₂ R) (ontoA : ∀ a, ∃ b, R a b) (ontoB : ∀ b, ∃ a, R a b)
    (proper : ¬ ∀ a b, R a b) : ∃ θ, IsCongruence θ ∧ (¬ ∀ a a', θ a a') ∧ CommonNeighbor R ≤ θ := by
  -- Take a maximal proper, closed and symmetric relation θ that contains R'.
  obtain ⟨θ, ⟨contains, closedθ, symm, properθ⟩, maximal⟩ := (Set.toFinite {θ : A → A → Prop | CommonNeighbor R ≤ θ ∧
      Closed₂ θ ∧ (∀ a a', θ a a' → θ a' a) ∧ ¬ ∀ a a', θ a a'}).exists_maximal
    ⟨_, le_rfl, closed.commonNeighbor, fun _ _ => Exists.imp fun _ => And.symm,
      mt (full_of_commonNeighbor transitive noneA noneB closed ontoB) proper⟩
  have refl (a : A) : θ a a := contains a a ((ontoA a).imp fun _ h => ⟨h, h⟩)
  -- The relation θ' has the same properties, so θ is transitive.
  have larger : θ ≤ CommonNeighbor θ := fun a a' h => ⟨a', h, refl a'⟩
  have same : CommonNeighbor θ ≤ θ := maximal ⟨contains.trans larger, closedθ.commonNeighbor,
    fun _ _ => Exists.imp fun _ => And.symm,
    mt (full_of_commonNeighbor transitive noneA noneA closedθ fun a => ⟨a, refl a⟩) properθ⟩ larger
  exact ⟨θ, ⟨⟨refl, symm _ _, fun h h' => same _ _ ⟨_, h, symm _ _ h'⟩⟩, closedθ⟩, properθ, contains⟩

end TractableCSP

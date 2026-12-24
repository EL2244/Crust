import TractableCSP.Multisorted

/-!
# Restricting many variables at once (Section 7)

Conditioning can restrict a few variables, at the price of a few levels. A vote among families that each restrict all but
one of some variables restricts them all, and costs nothing. So votes restrict any number of variables for the price of
a few (`voting`).

In each of the two cases of Proposition 5.6 we need a term to vote with, and targets that any few variables can meet
together. The paper restricts the variables whose domain is one given algebra. We restrict all those to which the term or
the quotient applies, so that isomorphic domains need not be identified.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

variable {ℓ d k N : ℕ} {V X S : Type} {A : V → Type} {Z : Family A} {U Y : Finset V} {B : ∀ v, Set (A v)}

/-- Some tuple of Z on U has its values in the sets B v. -/
def Meets (Z : Family A) (U : Finset V) (B : ∀ v, Set (A v)) : Prop := ∃ z ∈ Z U, ∀ v ∈ U, z v ∈ B v

/-- Z has a stable subfamily of level k in which each variable v of Y takes only values in B v. -/
def CanRestrict (d k : ℕ) (Z : Family A) (Y : Finset V) (B : ∀ v, Set (A v)) : Prop :=
  ∃ Z' : Family A, Stable d k Z' ∧ (∀ T, Z' T ⊆ Z T) ∧ ∀ v ∈ Y, ∀ z ∈ Z' {v}, z v ∈ B v

variable [∀ v, Alg ℓ (A v)] [Alg ℓ S]

/-- **The induction by votes** of Lemmas 7.1 and 7.4. There are several targets, and the voter i aims at the one that it has
on its ballot. Suppose that any N variables can meet any target, and that the vote for b hits the target b even if one
voter misses. Then all the variables can meet any target, only N levels lower. -/
theorem voting {β : Type} [Finite X] (stable : Stable d (k + N) Z) (closed : ∀ T, Closed (Z T)) (arity : Nat.card X ≤ N)
    (target : β → ∀ v, Set (A v)) (vote : β → Term ℓ X) (ballot : X → β)
    (few : ∀ b, ∀ U ⊆ Y, #U ≤ N → Meets Z U (target b))
    (robust : ∀ b, ∀ v ∈ Y, ∀ x : X → A v, {i | x i ∉ target (ballot i) v}.Subsingleton → (vote b).realize x ∈ target b v)
    (b : β) : CanRestrict d k Z Y (target b) := by
  induction Y using Finset.strongInduction generalizing b with | _ Y ih
  by_cases small : #Y ≤ N
  · -- A few variables are restricted by conditioning.
    obtain ⟨z, mem, meets⟩ := few b Y subset_rfl small
    refine ⟨Z.condition Y z, stable.condition mem (by omega), stable.condition_subset, fun v hv y mem => ?_⟩
    exact mem.2 v hv ▸ meets v hv
  · -- Otherwise each voter is a family that restricts all the variables but one, and no two voters skip the same one.
    have := Fintype.ofFinite X
    obtain ⟨skip⟩ : Nonempty (X ↪ Y) := Function.Embedding.nonempty_of_card_le <| by
      rw [← Nat.card_eq_fintype_card, Fintype.card_coe]; omega
    choose voter voter_stable sub hits using fun i => ih (Y.erase (skip i)) (erase_ssubset (skip i).2)
      (fun b U sub => few b U (sub.trans (erase_subset _ _))) (fun b v hv => robust b v (mem_of_mem_erase hv)) (ballot i)
    refine ⟨Family.combine (fun _ => (vote b).realize) voter, .combine stable.two_le voter_stable _, ?_, ?_⟩
    · rintro T _ ⟨z, mem, rfl⟩
      simpa only [← Term.realize_apply] using (closed T).realize (vote b) fun i => sub i T (mem i)
    · rintro v hv _ ⟨z, mem, rfl⟩
      have skipped (i : X) (misses : z i v ∉ target (ballot i) v) : v = skip i := by
        by_contra other
        exact misses (hits i v (mem_erase.2 ⟨other, hv⟩) _ (mem i))
      exact robust b v hv _ fun i hi j hj => skip.injective (Subtype.ext ((skipped i hi).symm.trans (skipped j hj)))

/-! ## An absorbing subalgebra -/

variable {t : Term ℓ X}

/-- The paper's E: the values of u that, on every small set of variables, occur in a tuple that meets the targets. -/
def compatibleValues (Z : Family A) (N : ℕ) (B : ∀ v, Set (A v)) (u : V) : Set (A u) :=
  {a | ∀ U, #U ≤ N → u ∈ U → ∃ z ∈ Z U, z u = a ∧ ∀ v ∈ U, z v ∈ B v}

theorem absorbing_compatibleValues (stable : Stable d N Z) (subdirect : Subdirect Z) (absorbing : ∀ v, Absorbing t (B v))
    (u : V) : Absorbing t (compatibleValues Z N B u) where
  closed a mem U size hu := by
    choose z inZ value meets using fun i => mem i U size hu
    exact ⟨w z, subdirect.closed U z inZ, by simp [value], fun v hv => (absorbing v).closed _ fun i => meets i v hv⟩
  absorbs a one U size hu := by
    -- Extend every argument to a tuple. All these tuples but one meet the targets, and so does their vote.
    have extend (i : X) : ∃ z ∈ Z U, z u = a i ∧ (a i ∈ compatibleValues Z N B u → ∀ v ∈ U, z v ∈ B v) := by
      by_cases mem : a i ∈ compatibleValues Z N B u
      · simpa only [mem, true_implies] using mem U size hu
      · simpa only [mem, false_implies, and_true] using subdirect.through stable size hu (a i)
    choose z inZ value meets using extend
    refine ⟨t.realize z, (subdirect.closed U).realize t inZ, by simp [value], fun v hv => ?_⟩
    rw [Term.realize_apply]
    exact (absorbing v).absorbs _ (one.anti fun i misses mem => misses (meets i mem v hv))

variable [Finite X]

/-- **Lemma 7.1.** If any few variables can meet absorbing targets, then all can. -/
theorem restrict_to_absorbing (stable : Stable d (k + N) Z) (subdirect : Subdirect Z) (arity : Nat.card X ≤ N)
    (absorbing : ∀ v, Absorbing t (B v)) (meets : ∀ U, #U ≤ N → Meets Z U B) (Y : Finset V) : CanRestrict d k Z Y B :=
  voting stable subdirect.closed arity (fun _ => B) (fun _ => t) (fun _ => ()) (fun _ U _ => meets U)
    (fun _ v _ => (absorbing v).absorbs) ()

variable [Fintype V]

/-- **Lemma 7.2.** Such targets can be chosen, one variable at a time, and they are proper wherever possible. -/
theorem choose_absorbing (stable : Stable d (k + N) Z) (subdirect : Subdirect Z) (level : N ≤ k) (t : Term ℓ X)
    (arity : Nat.card X ≤ N) (Y : Finset V) :
    ∃ B : ∀ v, Set (A v), (∀ v, Absorbing t (B v)) ∧ (∀ U, #U ≤ N → Meets Z U B) ∧
      ∀ v ∈ Y, HasAbsorbing (A v) t → B v ≠ Set.univ := by
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Set.univ, fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩, fun U size => ?_, by simp⟩
    simpa [Meets] using stable.exists_tuple (U := U) (by omega)
  | insert u Y _ ih =>
    obtain ⟨B, absorbing, meets, proper⟩ := ih
    let E := compatibleValues Z N B u
    have absorbing_E : Absorbing t E := absorbing_compatibleValues (stable.lower (by omega)) subdirect absorbing u
    -- The votes give a stable family that meets all the targets so far, and u has some value in it.
    have nonempty : E.Nonempty := by
      obtain ⟨Z', stable', sub, within⟩ := restrict_to_absorbing stable subdirect arity absorbing meets univ
      by_cases zero : N = 0
      · exact ⟨stable.nonempty.some u, fun U size hu => absurd (card_pos.2 ⟨u, hu⟩) (by omega)⟩
      obtain ⟨z, mem⟩ := stable'.exists_tuple (U := {u}) (by rw [card_singleton]; omega)
      refine ⟨z u, fun U size hu => ?_⟩
      obtain ⟨y, mem, agree⟩ := stable'.extend mem (singleton_subset_iff.2 hu) (size.trans level)
      exact ⟨y, sub U mem, agree u (mem_singleton_self u), fun v hv => within v (mem_univ v) y (stable'.value mem hv)⟩
    -- The target of u is E, unless E is everything.
    obtain ⟨C, absorbing_C, ⟨a, inC, inE⟩, proper_C⟩ :
        ∃ C, Absorbing t C ∧ (C ∩ E).Nonempty ∧ (HasAbsorbing (A u) t → C ≠ Set.univ) := by
      by_cases free : HasAbsorbing (A u) t ∧ E = Set.univ
      · obtain ⟨⟨C, absorbing_C, nonempty, proper⟩, everything⟩ := free
        exact ⟨C, absorbing_C, by rwa [everything, Set.inter_univ], fun _ => proper⟩
      · exact ⟨E, absorbing_E, by rwa [Set.inter_self], not_and.1 free⟩
    refine ⟨Function.update B u C, fun v => ?_, fun U size => ?_, fun v hv => ?_⟩
    · obtain rfl | other := eq_or_ne v u <;> simp [*]
    · by_cases hu : u ∈ U
      · obtain ⟨z, mem, rfl, hits⟩ := inE U size hu
        exact ⟨z, mem, fun v hv => by obtain rfl | other := eq_or_ne v u <;> simp [*]⟩
      · obtain ⟨z, mem, hits⟩ := meets U size
        exact ⟨z, mem, fun v hv => by simp [ne_of_mem_of_not_mem hv hu, hits v hv]⟩
    · obtain rfl | other := eq_or_ne v u
      · simpa using proper_C
      · simpa [other] using proper v (mem_of_mem_insert_of_ne hv other)

/-- The conclusion of Proposition 5.6: in some stable subfamily of level k, the values of every variable with the property P
lie in a proper subalgebra. -/
def Shrinks (d k : ℕ) (Z : Family A) (P : V → Prop) : Prop :=
  ∃ C : ∀ v, Subalg (A v), (∀ v, P v → C v ≠ ⊤) ∧ CanRestrict d k Z univ fun v => C v

/-- **Proposition 5.6, for absorbing subalgebras.** -/
theorem shrinks_of_absorbing (stable : Stable d (k + N) Z) (subdirect : Subdirect Z) (level : N ≤ k) (t : Term ℓ X)
    (arity : Nat.card X ≤ N) : Shrinks d k Z fun v => HasAbsorbing (A v) t := by
  obtain ⟨B, absorbing, meets, proper⟩ := choose_absorbing stable subdirect level t arity univ
  exact ⟨fun v => .of (B v) (absorbing v).closed, fun v h => Subalg.of_ne_top (proper v (mem_univ v) h),
    restrict_to_absorbing stable subdirect arity absorbing meets univ⟩

/-! ## A subdirectly complete quotient -/

/-- **Lemma 7.3.** Let every element of S be on the ballots of three voters. For every b, some term takes the value b
whenever at most one voter departs from its ballot. -/
theorem SubdirectlyComplete.exists_vote [Finite S] (complete : SubdirectlyComplete S) (b : S) :
    ∃ t : Term ℓ (S × Fin 3), ∀ x : S × Fin 3 → S, {i | x i ≠ i.1}.Subsingleton → t.realize x = b := by
  -- The terms define a subalgebra Q of the maps from the set of these tuples to S.
  let Ball := {x : S × Fin 3 → S // {i | x i ≠ i.1}.Subsingleton}
  let entry (i : S × Fin 3) (x : Ball) : S := x.1 i
  let Q := Set.range fun t : Term ℓ (S × Fin 3) => t.realize entry
  have mem (i) : entry i ∈ Q := ⟨.var i, rfl⟩
  have common (x y : Ball) (a : S) : ∃ i, entry i x = a ∧ entry i y = a := by
    have one (x : Ball) : ∃ i, ∀ j, j ≠ i → entry (a, j) x = a := by
      by_contra! several
      obtain ⟨i, -, hi⟩ := several 0
      obtain ⟨j, other, hj⟩ := several i
      exact other (congrArg Prod.snd (x.2 hj hi))
    obtain ⟨i, hi⟩ := one x
    obtain ⟨j, hj⟩ := one y
    obtain ⟨third, not_i, not_j⟩ := (by decide : ∀ i j : Fin 3, ∃ third, third ≠ i ∧ third ≠ j) i j
    exact ⟨(a, third), hi third not_i, hj third not_j⟩
  -- So Q is subdirect and irredundant, and it contains every map.
  have everything : Q = Set.univ := by
    refine complete Ball Q (closed_range_realize entry) ⟨_, mem (b, 0)⟩ (fun x a => ?_) fun x y redundant => ?_
    · obtain ⟨i, value, -⟩ := common x x a
      exact ⟨_, mem i, value⟩
    · refine Subtype.ext (funext fun i => ?_)
      obtain ⟨j, hx, hy⟩ := common x y (x.1 i)
      exact hy.symm.trans ((redundant _ (mem j) _ (mem i)).1 hx)
  obtain ⟨t, constant⟩ : (fun _ => b) ∈ Q := everything ▸ trivial
  exact ⟨t, fun x near => by simpa using congrFun constant ⟨x, near⟩⟩

/-- In Z, the images under π of the values of u and v determine each other. -/
def Tied (Z : Family A) (π : ∀ v, A v → S) (u v : V) : Prop :=
  ∀ x ∈ Z {u, v}, ∀ y ∈ Z {u, v}, π u (x u) = π u (y u) ↔ π v (x v) = π v (y v)

omit [Fintype V] in
/-- **Lemma 7.4.** Variables of which no two are tied can all be restricted to the fiber of b. -/
theorem restrict_to_fiber [Finite S] (stable : Stable d (k + N) Z) (subdirect : Subdirect Z)
    (complete : SubdirectlyComplete S) (arity : 3 * Nat.card S ≤ N) {π : ∀ v, A v → S}
    (quotient : ∀ v ∈ Y, IsHom (π v) ∧ Function.Surjective (π v)) (untied : ∀ u ∈ Y, ∀ v ∈ Y, Tied Z π u v → u = v) (b : S) :
    CanRestrict d k Z Y fun v => {a | π v a = b} := by
  choose vote robust using complete.exists_vote
  refine voting stable subdirect.closed (by simpa [mul_comm] using arity) (fun b v => {a | π v a = b}) vote Prod.fst
    (fun b U sub size => ?_) (fun b v hv x one => ((quotient v hv).1.realize _ x).trans (robust b _ one)) b
  -- The image of Z_U is a subdirect and irredundant subalgebra of S^U, so it contains (b, …, b).
  have size : #U ≤ k + N := by omega
  let R : Set (U → S) := (fun z v => π v (z v)) '' Z U
  have everything : R = Set.univ := by
    refine complete U R (fun x mem => ?_) (Set.Nonempty.image _ (stable.exists_tuple size)) (fun v s => ?_)
      fun u v redundant => Subtype.ext (untied u (sub u.2) v (sub v.2) fun x hx y hy => ?_)
    · choose z inZ image using mem
      exact ⟨w z, subdirect.closed U z inZ, funext fun v => by simp [(quotient v (sub v.2)).1 _, ← image]⟩
    · obtain ⟨a, rfl⟩ := (quotient v (sub v.2)).2 s
      obtain ⟨z, mem, rfl⟩ := subdirect.through stable size v.2 a
      exact ⟨_, ⟨z, mem, rfl⟩, rfl⟩
    · have pair : {u.1, v.1} ⊆ U := by simp [insert_subset_iff]
      obtain ⟨x', hx', agree_x⟩ := stable.extend hx pair size
      obtain ⟨y', hy', agree_y⟩ := stable.extend hy pair size
      rw [← agree_x u (by simp), ← agree_x v (by simp), ← agree_y u (by simp), ← agree_y v (by simp)]
      exact redundant _ ⟨x', hx', rfl⟩ _ ⟨y', hy', rfl⟩
  obtain ⟨z, mem, constant⟩ : (fun _ => b) ∈ R := everything ▸ trivial
  exact ⟨z, mem, fun v hv => congrFun constant ⟨v, hv⟩⟩

/-- Among the variables with the property P, a maximal set of which no two are related has a relative of each. -/
theorem exists_representatives (P : V → Prop) {R : V → V → Prop} (refl : ∀ u, R u u) (symm : ∀ u v, R u v → R v u) :
    ∃ Y : Finset V, (∀ v ∈ Y, P v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, R u v → u = v) ∧ ∀ u, P u → ∃ v ∈ Y, R u v := by
  obtain ⟨Y, ⟨hP, unrelated⟩, maximal⟩ :=
    (Set.toFinite {Y : Finset V | (∀ v ∈ Y, P v) ∧ ∀ u ∈ Y, ∀ v ∈ Y, R u v → u = v}).exists_maximal ⟨∅, by simp⟩
  refine ⟨Y, hP, unrelated, fun u hu => ?_⟩
  by_contra! none
  exact none u (maximal (y := insert u Y) ⟨by grind, by grind⟩ (subset_insert u Y) (mem_insert_self u Y)) (refl u)

/-- **Proposition 5.6, for a subdirectly complete quotient.** -/
theorem shrinks_of_complete [Finite S] [Nontrivial S] (stable : Stable d (k + N) Z) (subdirect : Subdirect Z)
    (level : 2 ≤ k) (complete : SubdirectlyComplete S) (arity : 3 * Nat.card S ≤ N) :
    Shrinks d k Z fun v => HasQuotient (A v) S := by
  obtain ⟨b⟩ : Nonempty S := inferInstance
  have maps (v : V) : ∃ π : A v → S, IsHom π ∧ (HasQuotient (A v) S → Function.Surjective π) :=
    if h : HasQuotient (A v) S then h.imp fun _ h => ⟨h.1, fun _ => h.2⟩ else ⟨fun _ => b, by simp [IsHom, h]⟩
  choose π hom onto using maps
  -- Restrict a maximal set Y of variables of which no two are tied.
  obtain ⟨Y, quotient, untied, covers⟩ := exists_representatives (fun v => HasQuotient (A v) S) (R := Tied Z π)
    (fun _ _ _ _ _ => Iff.rfl) fun u v tied x hx y hy => (tied x (pair_comm v u ▸ hx) y (pair_comm v u ▸ hy)).symm
  obtain ⟨Z', stable', sub, within⟩ :=
    restrict_to_fiber stable subdirect complete arity (fun v hv => ⟨hom v, onto v (quotient v hv)⟩) untied b
  -- Every other variable is tied to one of these, so it is restricted to a fiber as well.
  have fiber (u : V) : ∃ C : Subalg (A u), (HasQuotient (A u) S → C ≠ ⊤) ∧ ∀ z ∈ Z' {u}, z u ∈ C := by
    by_cases hu : HasQuotient (A u) S
    case neg => exact ⟨⊤, fun h => (hu h).elim, fun _ _ => trivial⟩
    obtain ⟨v, hv, tied⟩ := covers u hu
    obtain ⟨x, hx⟩ := stable'.exists_tuple (U := {u, v}) (card_le_two.trans level)
    refine ⟨.of _ ((hom u).closed_fiber (π u (x u))), fun _ => Subalg.of_ne_top (fiber_ne_univ (onto u hu) _),
      fun z mem => ?_⟩
    obtain ⟨y, hy, agree⟩ := stable'.extend mem (U := {u, v}) (by simp) (card_le_two.trans level)
    rw [← agree u (mem_singleton_self u)]
    exact (tied y (sub _ hy) x (sub _ hx)).2
      ((within v hv y (stable'.value hy (by simp))).trans (within v hv x (stable'.value hx (by simp))).symm)
  choose C proper inside using fiber
  exact ⟨C, proper, Z', stable', sub, fun v _ => inside v⟩

end TractableCSP

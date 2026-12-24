import SubgroupMembership.Decidable.Dirac
import SubgroupMembership.Decidable.Lattices

/-!
# A saturated drawing is part of an action

The generators in a clique `C` of `Γ` generate a copy of `ℤ^C`. We consider drawings whose labels lie in these subgroups,
and write the labels as vectors. Such a drawing is saturated if it contains every arrow that is forced within a single
clique. When `Γ` is chordal, the group forces no further arrows of this kind: the drawing extends to an action.

The action is built one simplicial vertex at a time. The new generator is already defined at some points, and the set is
enlarged so that it can be defined at all.
-/

namespace SubgroupMembership.Chordal

open Function

variable {V Q X : Type}

/-! ## Completing a partial action of `ℤ` -/

/-- A partial action of `ℤ` on `X`, in which `T x k y` says that `k` takes `x` to `y`, is the trace on `X × {0}` of an
action on `X × ℤ`. That action commutes with every symmetry of `T`. -/
theorem exists_shift (T : X → ℤ → X → Prop) (zero : ∀ {x y}, T x 0 y ↔ x = y) (symm : ∀ {x k y}, T x k y → T y (-k) x)
    (trans : ∀ {x j y k z}, T x j y → T y k z → T x (j + k) z) :
    ∃ shift : X × ℤ → ℤ → X × ℤ, (∀ z, shift z 0 = z) ∧ (∀ z j k, shift z (j + k) = shift (shift z j) k) ∧
      (∀ x k y, shift (x, 0) k = (y, 0) ↔ T x k y) ∧
      ∀ f : X → X, Surjective f → (∀ x k y, T (f x) k (f y) ↔ T x k y) →
        ∀ z k, shift (f z.1, z.2) k = (f (shift z k).1, (shift z k).2) := by
  classical
  -- the pair `(x, k)` stands for the image of `x` under `k`
  let Same (z w : X × ℤ) : Prop := T z.1 (z.2 - w.2) w.1
  have same : Equivalence Same :=
    ⟨fun z => by simp [Same, zero], fun h => by simpa using symm h, fun h h' => by simpa using trans h h'⟩
  -- of the pairs that stand for one image, choose one by its level, and prefer the level `0`
  have (Λ : Set ℤ) : ∃ l, (∀ k ∈ Λ, l ∈ Λ) ∧ (0 ∈ Λ → l = 0) := by
    by_cases h : 0 ∈ Λ
    · exact ⟨0, fun _ _ => h, fun _ => rfl⟩
    · exact ⟨Classical.epsilon (· ∈ Λ), fun k hk => Classical.epsilon_spec (p := (· ∈ Λ)) ⟨k, hk⟩, h.elim⟩
  choose pick pick_mem pick_zero using this
  let levels (z : X × ℤ) : Set ℤ := {l | ∃ y, Same z (y, l)}
  have levels_eq {z w} (h : Same z w) : levels z = levels w :=
    Set.ext fun l => exists_congr fun y => ⟨same.trans (same.symm h), same.trans h⟩
  let Chosen (z : X × ℤ) : Prop := pick (levels z) = z.2
  have (z : X × ℤ) : ∃ w, Same z w ∧ Chosen w :=
    let ⟨y, h⟩ := pick_mem (levels z) z.2 ⟨z.1, same.refl z⟩
    ⟨_, h, congrArg pick (levels_eq h).symm⟩
  choose rep rep_same rep_chosen using this
  have rep_eq {z w} (h : Same z w) (chosen : Chosen w) : rep z = w := by
    have h := same.trans (same.symm (rep_same z)) h
    have level : (rep z).2 = w.2 := (rep_chosen z).symm.trans ((congrArg pick (levels_eq h)).trans chosen)
    exact Prod.ext (by simpa [Same, level, zero] using h) level
  refine ⟨fun z k => if Chosen z then rep (z.1, z.2 + k) else z, fun z => ?_, fun z j k => ?_, fun x k y => ?_,
    fun f onto symmetry z k => ?_⟩
  · exact ite_eq_right_iff.2 (rep_eq (by simpa using same.refl z))
  · by_cases h : Chosen z
    · simp only [ite_eq_left h, ite_eq_left (rep_chosen _)]
      refine rep_eq (same.trans ?_ (rep_same _)) (rep_chosen _)
      simpa [Same, ← add_assoc] using rep_same (z.1, z.2 + j)
    · simp only [ite_eq_right h]
  · have ground (x : X) : Chosen (x, 0) := pick_zero _ ⟨x, same.refl _⟩
    simp only [ite_eq_left (ground x), zero_add]
    exact ⟨fun h => by simpa [Same, h] using rep_same (x, k), fun h => rep_eq (by simpa [Same] using h) (ground y)⟩
  · have chosen (z : X × ℤ) : Chosen (f z.1, z.2) ↔ Chosen z := by
      have : levels (f z.1, z.2) = levels z := Set.ext fun l => onto.exists.trans (exists_congr fun y => symmetry ..)
      simp only [Chosen, this]
    by_cases h : Chosen z
    · simp only [ite_eq_left h, ite_eq_left ((chosen z).2 h)]
      exact rep_eq ((symmetry ..).2 (rep_same (z.1, z.2 + k))) ((chosen _).2 (rep_chosen _))
    · simp only [ite_eq_right h, ite_eq_right (mt (chosen z).1 h)]

/-! ## Saturated drawings -/

/-- `R p x q` says that there is an arrow from `p` to `q` with the label `x`. In a saturated drawing, arrows can be
reversed, and composed if their labels lie in one clique. -/
structure IsSaturated (Γ : SimpleGraph V) (R : Q → (V → ℤ) → Q → Prop) : Prop where
  symm {p x q} : R p x q → R q (-x) p
  trans {C : Finset V} {p x q y r} : Γ.IsClique C → Supported C x → Supported C y → R p x q → R q y r → R p (x + y) r

/-- An action of the generators in `S` that contains the drawing, and has no other arrows within a clique between the
points of the drawing. -/
structure Extension (Γ : SimpleGraph V) (R : Q → (V → ℤ) → Q → Prop) (S : Finset V) where
  Ω : Type
  move : Ω → (V → ℤ) → Ω
  place : Q → Ω
  move_zero (z) : move z 0 = z
  move_add {C x y} : C ⊆ S → Γ.IsClique C → Supported C x → Supported C y → ∀ z, move z (x + y) = move (move z x) y
  move_place {C x} : C ⊆ S → Γ.IsClique C → Supported C x → ∀ p q, move (place p) x = place q ↔ R p x q

variable {Γ : SimpleGraph V} {R : Q → (V → ℤ) → Q → Prop}

/-- With no generators, we need only identify the points that are joined by an arrow with the label `0`. -/
theorem extension_empty (sat : IsSaturated Γ R) (refl : ∀ p, R p 0 p) : Nonempty (Extension Γ R ∅) := by
  have symm {p q} (h : R p 0 q) : R q 0 p := by simpa using sat.symm h
  have trans {p q r} (h : R p 0 q) (h' : R q 0 r) : R p 0 r := by
    simpa using sat.trans (C := ∅) (by simp) .zero .zero h h'
  refine ⟨Q → Prop, fun z _ => z, (R · 0), fun _ => rfl, fun _ _ _ _ _ => rfl, fun {C x} sub _ hx p q => ?_⟩
  obtain rfl : x = 0 := funext fun v => hx.mono sub v (by simp)
  exact ⟨fun h => (congrFun h q).mpr (refl q), fun h => funext fun r => propext ⟨trans (symm h), trans h⟩⟩

variable [DecidableEq V] {S K : Finset V} {v : V}

/-- The new generator `v`, in the clique `K`. It commutes with the rest of `K`, and joins two points of the drawing
exactly where it should. -/
theorem Extension.exists_generator (A : Extension Γ R (S.erase v)) (sat : IsSaturated Γ R) (sub : K ⊆ S)
    (clique : Γ.IsClique K) (hv : v ∈ K) :
    ∃ shift : A.Ω × ℤ → ℤ → A.Ω × ℤ, (∀ z, shift z 0 = z) ∧ (∀ z j k, shift z (j + k) = shift (shift z j) k) ∧
      ∀ c, Supported (K.erase v) c →
        (∀ z k, shift (A.move z.1 c, z.2) k = (A.move (shift z k).1 c, (shift z k).2)) ∧
        ∀ p k q, shift (A.move (A.place p) c, 0) k = (A.place q, 0) ↔ R p (c + Pi.single v k) q := by
  have sub' := Finset.erase_subset_erase v sub
  have clique' : Γ.IsClique (K.erase v) := clique.subset (K.erase_subset v)
  have cancel {c} (hc : Supported (K.erase v) c) (a) : A.move (A.move a c) (-c) = a := by
    rw [← A.move_add sub' clique' hc hc.neg, add_neg_cancel, A.move_zero]
  -- an arrow from the point `p` moved by `c` to the point `q` moved by `d`, with the label `vᵏ`
  let Arrow (p : Q) (c : V → ℤ) (k : ℤ) (q : Q) (d : V → ℤ) : Prop :=
    Supported (K.erase v) c ∧ Supported (K.erase v) d ∧ R p (c + Pi.single v k - d) q
  have compose {p c j q d k r e} (h : Arrow p c j q d) (h' : Arrow q d k r e) : Arrow p c (j + k) r e := by
    have within {p c k q d} (h : Arrow p c k q d) : Supported K (c + Pi.single v k - d) :=
      ((h.1.mono (K.erase_subset v)).add (.single hv k)).sub (h.2.1.mono (K.erase_subset v))
    have := sat.trans clique (within h) (within h') h.2.2 h'.2.2
    exact ⟨h.1, h'.2.1, (congrArg (R p · r) (by rw [Pi.single_add]; ring)).mp this⟩
  have equal {p c q d} (hc : Supported (K.erase v) c) (hd : Supported (K.erase v) d) :
      A.move (A.place p) c = A.move (A.place q) d ↔ Arrow p c 0 q d := by
    simp only [Arrow, hc, hd, true_and, Pi.single_zero, add_zero]
    rw [← A.move_place sub' clique' (hc.sub hd), sub_eq_add_neg, A.move_add sub' clique' hc hd.neg]
    exact ⟨fun h => by rw [h, cancel hd], fun h => by simpa [h] using (cancel hd.neg (A.move (A.place p) c)).symm⟩
  -- these arrows are a partial action of `v`
  let T (a : A.Ω) (k : ℤ) (b : A.Ω) : Prop :=
    k = 0 ∧ a = b ∨ ∃ p c q d, Arrow p c k q d ∧ a = A.move (A.place p) c ∧ b = A.move (A.place q) d
  have slide {e a k b} (he : Supported (K.erase v) e) : T a k b → T (A.move a e) k (A.move b e) := by
    rintro (⟨rfl, rfl⟩ | ⟨p, c, q, d, ⟨hc, hd, h⟩, rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨p, c + e, q, d + e, ⟨hc.add he, hd.add he, (congrArg (R p · q) (by ring)).mp h⟩,
        (A.move_add sub' clique' hc he _).symm, (A.move_add sub' clique' hd he _).symm⟩
  have zero {a b} : T a 0 b ↔ a = b := by
    refine ⟨?_, fun h => .inl ⟨rfl, h⟩⟩
    rintro (h | ⟨p, c, q, d, h, rfl, rfl⟩)
    exacts [h.2, (equal h.1 h.2.1).2 h]
  have symm {a k b} : T a k b → T b (-k) a := by
    rintro (⟨rfl, rfl⟩ | ⟨p, c, q, d, ⟨hc, hd, h⟩, rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨q, d, p, c, ⟨hd, hc, (congrArg (R q · p) (by rw [Pi.single_neg]; ring)).mp (sat.symm h)⟩, rfl, rfl⟩
  have trans {a j b k b'} (first : T a j b) (second : T b k b') : T a (j + k) b' := by
    rcases id first with ⟨rfl, rfl⟩ | ⟨p, c, q, d, h, rfl, rfl⟩
    · rwa [zero_add]
    rcases second with ⟨rfl, rfl⟩ | ⟨q', d', r, e, h', eq, rfl⟩
    · rwa [add_zero]
    exact .inr ⟨p, c, r, e, by simpa using compose (compose h ((equal h.2.1 h'.1).1 eq)) h', rfl, rfl⟩
  obtain ⟨shift, shift_zero, shift_add, trace, commutes⟩ := exists_shift T zero symm trans
  refine ⟨shift, shift_zero, shift_add, fun c hc => ⟨?_, fun p k q => (trace ..).trans ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · exact commutes (A.move · c) (fun a => ⟨A.move a (-c), by simpa using cancel hc.neg a⟩)
      fun a k b => ⟨fun h => by simpa only [cancel hc] using slide hc.neg h, slide hc⟩
  · suffices Arrow p c k q 0 by simpa using this.2.2
    rw [← A.move_zero (A.place q)] at h
    rcases h with ⟨rfl, eq⟩ | ⟨p', c', q', d, h, eq, eq'⟩
    · exact (equal hc .zero).1 eq
    · simpa using compose (compose ((equal hc h.1).1 eq) h) ((equal h.2.1 .zero).1 eq'.symm)
  · exact .inr ⟨p, c, q, 0, ⟨hc, .zero, by simpa using h⟩, rfl, (A.move_zero _).symm⟩

/-- Adding a vertex `v` that lies in only one maximal clique `K`. -/
theorem Extension.add_simplicial (A : Extension Γ R (S.erase v)) (sat : IsSaturated Γ R) (sub : K ⊆ S)
    (clique : Γ.IsClique K) (hv : v ∈ K) (simplicial : ∀ C ⊆ S, Γ.IsClique C → v ∈ C → C ⊆ K) :
    Nonempty (Extension Γ R S) := by
  obtain ⟨shift, shift_zero, shift_add, spec⟩ := A.exists_generator sat sub clique hv
  let move (z : A.Ω × ℤ) (x : V → ℤ) := shift (A.move z.1 (update x v 0), z.2) (x v)
  have old {C x} (hx : Supported C x) (out : v ∉ C) (z) : move z x = (A.move z.1 x, z.2) := by
    have : update x v 0 = x := by rw [← hx v out, update_eq_self]
    simp only [move, this, hx v out, shift_zero]
  have rest {x} (hx : Supported K x) : Supported (K.erase v) (update x v 0) := fun u hu => by
    rcases eq_or_ne u v with rfl | ne
    · exact update_self ..
    · exact (update_of_ne ne ..).trans (hx u (by simpa [ne] using hu))
  refine ⟨A.Ω × ℤ, move, fun p => (A.place p, 0), fun z => ?_, fun {C x y} hC cliqueC hx hy z => ?_,
    fun {C x} hC cliqueC hx p q => ?_⟩
  · rw [old (C := ∅) .zero (by simp), A.move_zero]
  · by_cases mem : v ∈ C
    · have hx := rest (hx.mono (simplicial C hC cliqueC mem))
      have hy := rest (hy.mono (simplicial C hC cliqueC mem))
      have split : update (x + y) v 0 = update x v 0 + update y v 0 := funext fun u => by
        rcases eq_or_ne u v with rfl | ne <;> simp [*]
      simp only [move]
      rw [← (spec _ hy).1, ← shift_add, split, A.move_add (Finset.erase_subset_erase v sub)
        (clique.subset (K.erase_subset v)) hx hy, Pi.add_apply]
    · rw [old (hx.add hy) mem, old hy mem, old hx mem, A.move_add (Finset.subset_erase.2 ⟨hC, mem⟩) cliqueC hx hy]
  · by_cases mem : v ∈ C
    · have split : update x v 0 + Pi.single v (x v) = x := funext fun u => by
        rcases eq_or_ne u v with rfl | ne <;> simp [*]
      simpa only [split] using (spec _ (rest (hx.mono (simplicial C hC cliqueC mem)))).2 p (x v) q
    · simpa [old hx mem] using A.move_place (Finset.subset_erase.2 ⟨hC, mem⟩) cliqueC hx p q

/-- **Over a chordal graph, every saturated drawing extends to an action.** -/
theorem nonempty_extension (chordal : IsChordal Γ) (sat : IsSaturated Γ R) (refl : ∀ p, R p 0 p) (S : Finset V) :
    Nonempty (Extension Γ R S) := by
  induction S using Finset.strongInduction with | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | nonempty
  · exact extension_empty sat refl
  obtain ⟨K, sub, clique, v, hv, simplicial⟩ := exists_simplicial chordal nonempty
  obtain ⟨A⟩ := ih _ (Finset.erase_ssubset (sub hv))
  exact A.add_simplicial sat sub clique hv simplicial

end SubgroupMembership.Chordal

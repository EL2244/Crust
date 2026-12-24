import PolynomialFactoring.Algorithm.Parts
import PolynomialFactoring.Algorithm.Stuck
import PolynomialFactoring.Arithmetic.Permutation

/-!
# Counting and permutations

The first two rules. Each computes a set of tuples, which cuts through some class whenever the rule applies. Once the
points themselves have been cut, the answer can be read off.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Classical

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)]
  {F : ∀ a, Family (K a)} {W k n s : α → ℕ} {col : ∀ a, List (K a) → ℕ} {P : ∀ a, List (K a) → Prop}
  {good good' : α → Prop}

/-- The machine holds a family, and a coloring of its tuples. -/
structure ImplicitColoring (e : α → Tree) (F : ∀ a, Family (K a)) (W : α → ℕ) (col : ∀ a, List (K a) → ℕ) : Prop where
  family : ImplicitFamily e F W
  color : TupleFun e F W fun a u => (col a u : K a)
  lt : ∀ a, ∀ u ∈ (F a).tuples (W a), col a u < #((F a).tuples (W a))

/-- The machine can split a class unless the coloring is `good`: it computes a set of tuples, and if that set is a union
of classes, then `good` holds. -/
def RefinesUnless (e : α → Tree) (F : ∀ a, Family (K a)) (W : α → ℕ) (col : ∀ a, List (K a) → ℕ)
    (good : α → Prop) : Prop :=
  ∃ P, TuplePred e F W P ∧ ∀ a, Determines ((F a).tuples (W a)) (col a) (P a) → good a

theorem RefinesUnless.mono (h : RefinesUnless e F W col good) (imp : ∀ a, good a → good' a) :
    RefinesUnless e F W col good' :=
  let ⟨P, hP, h⟩ := h
  ⟨P, hP, fun a whole => imp a (h a whole)⟩

namespace ImplicitColoring

variable (h : ImplicitColoring e F W col)
include h

theorem pull (ρ : α' → α) (hρ : PTree e' fun a => e (ρ a)) :
    ImplicitColoring e' (fun a => F (ρ a)) (fun a => W (ρ a)) fun a => col (ρ a) :=
  ⟨h.family.pull ρ hρ, h.color.pull ρ hρ, fun _ => h.lt _⟩

theorem weaken : ImplicitColoring (ext e fun _ => ℕ) (fun p => F p.1) (fun p => W p.1) fun p => col p.1 :=
  h.pull Sigma.fst ptree_ext

theorem card : PTime e fun a => #((F a).tuples (W a)) := h.color.set.card

theorem color_eq (hk : PTime e k) : TuplePred e F W fun a u => col a u = k a :=
  h.color.test (c := fun a i => i = k a) (fun a u hu => (h.lt a u hu).le) (PDec.eq PTime.var hk.weaken)

/-- A set is a union of classes unless it cuts through one. -/
theorem not_determines_iff {a : α} : ¬Determines ((F a).tuples (W a)) (col a) (P a) ↔ ∃ k < #((F a).tuples (W a)),
    (∃ u ∈ (F a).tuples (W a), col a u = k ∧ P a u) ∧ ∃ u ∈ (F a).tuples (W a), col a u = k ∧ ¬P a u := by
  refine ⟨fun cuts => by_contra fun none => cuts ?_, fun ⟨k, _, ⟨u, hu, ku, yes⟩, v, hv, kv, no⟩ whole =>
    no (whole u hu v hv (ku.trans kv.symm) ▸ yes)⟩
  have imp : ∀ u ∈ (F a).tuples (W a), ∀ v ∈ (F a).tuples (W a), col a v = col a u → P a u → P a v :=
    fun u hu v hv same yes => by_contra fun no => none ⟨_, h.lt a u hu, ⟨u, hu, rfl, yes⟩, v, hv, same, no⟩
  exact fun u hu v hv same => propext ⟨imp u hu v hv same.symm, imp v hv u hu same⟩

/-- The machine can see whether a set cuts through the class of color `k`, -/
theorem decide_cuts (hP : TuplePred e F W P) (hk : PTime e k) : PDec e fun a =>
    (∃ u ∈ (F a).tuples (W a), col a u = k a ∧ P a u) ∧ ∃ u ∈ (F a).tuples (W a), col a u = k a ∧ ¬P a u :=
  ((h.color_eq hk).and hP).nonempty.and ((h.color_eq hk).and hP.not).nonempty

/-- and so whether it is a union of classes. -/
theorem decide_determines (hP : TuplePred e F W P) : PDec e fun a => Determines ((F a).tuples (W a)) (col a) (P a) :=
  .congr (.not (.bexLT h.card (by exact h.weaken.decide_cuts hP.weaken PTime.var))) fun _ =>
    not_not.symm.trans h.not_determines_iff.not

/-- Two rules can be tried one after the other. -/
theorem both (h₁ : RefinesUnless e F W col good) (h₂ : RefinesUnless e F W col good') :
    RefinesUnless e F W col fun a => good a ∧ good' a := by
  obtain ⟨P, hP, first⟩ := h₁
  obtain ⟨Q, hQ, second⟩ := h₂
  have test := hP.set.test (h.decide_determines hP)
  refine ⟨_, (test.and hQ).or (test.not.and hP), fun a whole => ?_⟩
  by_cases union : Determines ((F a).tuples (W a)) (col a) (P a)
  · exact ⟨first a union, second a (by simpa [union] using whole)⟩
  · simp [union] at whole

/-- A rule can be tried for every number below a bound. -/
theorem all {good : (Σ _ : α, ℕ) → Prop} (hn : PTime e n)
    (each : RefinesUnless (ext e fun _ => ℕ) (fun p => F p.1) (fun p => W p.1) (fun p => col p.1) good) :
    RefinesUnless e F W col fun a => ∀ i < n a, good ⟨a, i⟩ := by
  obtain ⟨P, hP, each⟩ := each
  obtain ⟨i, hi, found⟩ := exists_ptime_search (P := fun a i => ¬Determines ((F a).tuples (W a)) (col a) (P ⟨a, i⟩)) hn
    (h.weaken.decide_determines hP).not
  exact ⟨_, hP.pull (fun a => ⟨a, i a⟩) hi.ptree_ext, fun a whole j hj =>
    each ⟨a, j⟩ (by_contra fun cuts => found a j hj cuts whole)⟩

/-- Tuples can be sorted by any small number that is computed from them. -/
theorem sort {m : ∀ a, List (K a) → ℕ} (hm : TupleFun e F W fun a u => (m a u : K a))
    (le : ∀ a, ∀ u ∈ (F a).tuples (W a), m a u ≤ #((F a).tuples (W a))) :
    RefinesUnless e F W col fun a => Determines ((F a).tuples (W a)) (col a) (m a) :=
  have level := hm.weaken.test (c := fun p i => i = p.2) (fun p => le p.1) (PDec.eq PTime.var PTime.var.weaken)
  (h.all h.card.succ ⟨_, level, fun _ whole => whole⟩).mono fun a whole u hu v hv same =>
    (whole (m a v) (Nat.lt_succ_of_le (le a v hv)) u hu v hv same).mpr rfl

/-- Tuples can be sorted by the color of a part. -/
theorem sort_by_part {f : ∀ a, List (K a) → List (K a)} (hf : TupleMap e F W f) :
    RefinesUnless e F W col fun a => Determines ((F a).tuples (W a)) (col a) fun u => col a (f a u) :=
  h.sort (hf.comp h.color) fun a u hu => (h.lt a _ (hf.mem a u hu)).le

/-- **The counting rule.** The machine can split a class unless the coloring is coherent. -/
theorem counting_rule : RefinesUnless e F W col fun a => (F a).Coherent (W a) (col a) := by
  have h₁ := h.weaken
  have h₂ := h₁.weaken
  have i : PTime (ext (ext e fun _ => ℕ) fun _ => ℕ) fun p => p.1.2 := PTime.var.weaken
  have j : PTime (ext (ext e fun _ => ℕ) fun _ => ℕ) fun p => p.2 := PTime.var
  have length := h.sort h.family.length fun _ _ => Family.length_le_card
  have equalities := h.all h.family.width <| h₁.all h₁.family.width
    ⟨_, (h₂.family.entry i).eq (h₂.family.entry j), fun _ whole => whole⟩
  have take := h.all h.family.width.succ (h₁.sort_by_part (h₁.family.take PTime.var))
  have copy := h.all h.family.width (h₁.sort_by_part (h₁.family.copy PTime.var))
  have counts := h.all h.family.width <| h₁.all h₁.card <|
    h₂.sort ((h₂.family.take i).count ((h₂.family.length_eq i.succ).and (h₂.color_eq j))) fun _ _ _ => card_filter_le ..
  refine (h.both length (h.both equalities (h.both take (h.both copy counts)))).mono ?_
  rintro a ⟨length, equalities, take, copy, counts⟩
  refine ⟨length, equalities, take, copy, fun s hs k => ?_⟩
  by_cases used : k < #((F a).tuples (W a))
  · exact counts s hs k used
  · exact fun u _ v _ _ => congrArg Finset.card (filter_congr fun t ht =>
      iff_of_false (fun yes => used (yes.1.2 ▸ h.lt a t ht)) fun yes => used (yes.1.2 ▸ h.lt a t ht))

/-- If a given class is a matching, then Lemma 9.2 splits the class that it permutes. -/
theorem split_matching (hyp : HasNonresidues e K) (hs : PTime e s) (hk : PTime e k) :
    RefinesUnless e F W col fun a => ¬(F a).IsMatching (W a) (col a) (s a) (k a) := by
  -- The class is the graph of a map. On keys, that map is a polynomial `σ`.
  have graph := (h.family.length_eq (hs.addNat (.const 2))).and (h.color_eq hk)
  have source := h.family.take (hs.addNat (.const 1))
  have target := h.family.skip hs (.const 1)
  obtain ⟨σ, hσ, formula⟩ := (target.key.restrict graph).descend (source.key.restrict graph)
  have domain := (source.key.restrict graph).image
  obtain ⟨g, hg, splits⟩ := exists_split_of_permutation h.family.field hyp domain.polynomial hσ
  refine ⟨_, (graph.set.self.eval hg).eq graph.set.zero, fun a whole matching => ?_⟩
  -- If the class is a matching, `σ` permutes the set `D` of the keys of the sources, and moves one of them.
  have mem {v} (hv : v ∈ (F a).colorClass (W a) (col a) (s a + 2) (k a)) := (mem_filter.1 hv).1
  have formula := (formula a).2 fun u hu v hv eq => by
    rw [matching.injOn hu hv ((source.key_eq (mem hu) (source.mem a v (mem hv))).1 eq)]
  set D := ((F a).colorClass (W a) (col a) (s a + 2) (k a)).image fun v => (F a).key (W a) (v.take (s a + 1)) with hD
  have onto : D.image (σ a).eval = D := by
    have := congrArg (image ((F a).key (W a))) matching.image
    rw [image_image, image_image] at this
    rw [hD, image_image]
    exact (image_congr formula).trans this
  obtain ⟨v, hv, moves⟩ := matching.moves
  obtain ⟨⟨_, root, zero⟩, _, other, nonzero⟩ : Separates (g a) D := splits a (domain.counts a)
    ⟨fun x hx => onto.subset (mem_image_of_mem _ hx), injOn_of_card_image_eq (congrArg Finset.card onto),
      fun y hy => mem_image.1 (onto.symm.subset hy)⟩
    ⟨_, mem_image_of_mem _ hv, fun eq =>
      moves ((target.key_eq (mem hv) (source.mem a v (mem hv))).1 ((formula v hv).symm.trans eq))⟩
  -- The sources all have one color, so the zeros of `g` cut through a class.
  obtain ⟨x, hx, rfl⟩ := mem_image.1 root
  obtain ⟨y, hy, rfl⟩ := mem_image.1 other
  obtain ⟨i, one⟩ := matching.one
  exact nonzero ((whole _ (source.mem a x (mem hx)) _ (source.mem a y (mem hy))
    ((one x hx).trans (one y hy).symm)).mp zero)

/-- **The permutation rule.** The machine can split a class unless there is no matching. -/
theorem permutation_rule (hyp : HasNonresidues e K) :
    RefinesUnless e F W col fun a => ∀ s k, ¬(F a).IsMatching (W a) (col a) s k := by
  refine (h.all h.family.width <| h.weaken.all h.weaken.card <| h.weaken.weaken.split_matching
    ((hyp.pull Sigma.fst ptree_ext).pull Sigma.fst ptree_ext) PTime.var.weaken PTime.var).mono
    fun a none s k matching => ?_
  obtain ⟨v, mem, -⟩ := matching.moves
  obtain ⟨hv, len, rfl⟩ := mem_filter.1 mem
  have := Family.length_le hv
  exact none s (by omega) _ (h.lt a v hv) matching

/-! ## The answer -/

/-- Once the points have several colors, one of their classes is a split. -/
theorem read_off : SplitsWhen e (fun a => (F a).points) fun a => ¬(F a).OneClass (col a) := by
  have points := (h.weaken.family.length_eq (.const 1)).and (h.weaken.color_eq PTime.var)
  have candidate := ((h.weaken.family.entry (.const 0)).restrict points).image.polynomial
  refine (SplitsWhen.search (P := fun a k => (∃ x ∈ (F a).points, col a [x] = k) ∧ ∃ y ∈ (F a).points, col a [y] ≠ k)
    ⟨_, candidate, ?_⟩ h.family.field h.family.polynomial h.card).mono fun a several => ?_
  · rintro p ⟨⟨x, hx, yes⟩, y, hy, no⟩
    refine ⟨⟨x, hx, eval_vanishing_eq_zero.2 (mem_image.2
      ⟨[x], mem_filter.2 ⟨Family.singleton_mem_tuples (h.family.pos _) hx, rfl, yes⟩, rfl⟩)⟩, y, hy, fun zero => ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (eval_vanishing_eq_zero.1 zero)
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 (mem_filter.1 hu).2.1
    exact no (mem_filter.1 hu).2.2
  · simp only [Family.OneClass, not_forall] at several
    obtain ⟨x, hx, y, hy, ne⟩ := several
    exact ⟨_, (h.lt a _ (Family.singleton_mem_tuples (h.family.pos a) hx)).le, ⟨x, hx, rfl⟩, y, hy, ne⟩

end ImplicitColoring

end PolynomialFactoring

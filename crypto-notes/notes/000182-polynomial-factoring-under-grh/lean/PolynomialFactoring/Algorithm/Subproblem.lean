import PolynomialFactoring.Algorithm.Blocks

/-!
# The recursion rule

If two classes generate blocks with a small index, then the small blocks, grouped by the large ones, are a family of
smaller degree, and splitting it splits a class. We keep just those fibers whose size is in the right range, so nothing
has to be proved about the index being the same everywhere.
-/

noncomputable section

namespace PolynomialFactoring

open Complexity Finset Polynomial Relation Classical

/-- `G` is a family of degree at most `d`, whose points are names of tuples of one class. -/
structure Family.IsSubproblem {K : Type} [Field K] (G : Family K) (d : ℕ) (T : Finset (List K)) (col : List K → ℕ)
    (name : List K → K) : Prop where
  degree : G.HasDegree d
  base : G.base.natDegree ≤ #T
  named : ∃ k, ∀ x ∈ G.points, ∃ u ∈ T, col u = k ∧ name u = x

namespace Family.IsSubproblem

variable {K : Type} [Field K] {G : Family K} {d : ℕ} {T : Finset (List K)} {col : List K → ℕ} {name : List K → K}

theorem card_le (h : G.IsSubproblem d T col name) : #G.points ≤ #T :=
  let ⟨_, named⟩ := h.named
  (card_le_card fun x hx => let ⟨u, hu, _, eq⟩ := named x hx; mem_image.2 ⟨u, hu, eq⟩).trans card_image_le

/-- A split of the subproblem splits a class. -/
theorem splits (h : G.IsSubproblem d T col name) {g : K[X]} (separates : Separates g G.points) :
    ¬Determines T col fun u => g.eval (name u) = 0 := by
  obtain ⟨k, named⟩ := h.named
  obtain ⟨⟨x, hx, zero⟩, y, hy, nonzero⟩ := separates
  obtain ⟨u, hu, ku, rfl⟩ := named x hx
  obtain ⟨v, hv, kv, rfl⟩ := named y hy
  exact fun whole => nonzero ((whole u hu v hv (ku.trans kv.symm)).mp zero)

end Family.IsSubproblem

/-- Let `small` and `large` name the blocks that `R₁ ⊆ R₂` generate on `P`, and let the polynomial `base` turn the first
name into the second. Then the fibers of `base` on the small names have the index as their size. -/
theorem card_fiber_eq_index {K σ : Type} [Field K] {P : Finset σ} {R₁ R₂ : σ → σ → Prop} {small large : σ → K}
    {base : K[X]} (small_eq : ∀ x ∈ P, ∀ y ∈ P, (small x = small y ↔ EqvGen R₁ x y))
    (large_eq : ∀ x ∈ P, ∀ y ∈ P, (large x = large y ↔ EqvGen R₂ x y))
    (formula : ∀ x ∈ P, base.eval (small x) = large x) {u : σ} (inside : ∀ v, EqvGen R₂ u v → v ∈ P) :
    #(Family.fiber ⟨P.image small, base⟩ (small u)) = index (EqvGen R₁) (EqvGen R₂) u := by
  have hu := inside u (.refl u)
  have fiber : (Family.fiber ⟨P.image small, base⟩ (small u) : Set K) = small '' {v | EqvGen R₂ u v} := by
    ext y
    simp only [mem_coe, Family.mem_fiber, mem_image, formula u hu]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, eq⟩
      exact ⟨v, (large_eq u hu v hv).1 (eq.symm.trans (formula v hv)), rfl⟩
    · rintro ⟨v, joined, rfl⟩
      have hv := inside v joined
      exact ⟨⟨v, hv, rfl⟩, (formula v hv).trans ((large_eq u hu v hv).2 joined).symm⟩
  rw [← Set.ncard_coe_finset, fiber, index_eq]
  exact ncard_image_congr fun x hx y hy => (small_eq x (inside x hx) y (inside y hy)).trans block_eq_iff.symm

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Field (K a)] [∀ a, Coded (K a)] {F : ∀ a, Family (K a)}
  {W w d n s k k₁ k₂ : α → ℕ} {col : ∀ a, List (K a) → ℕ}

/-- The machine computes a subproblem, which is not empty when `c` holds. -/
def RecursesWhen (e : α → Tree) (F : ∀ a, Family (K a)) (W : α → ℕ) (col : ∀ a, List (K a) → ℕ) (d : α → ℕ)
    (c : α → Prop) : Prop :=
  ∃ (G : ∀ a, Family (K a)) (name : ∀ a, List (K a) → K a),
    TupleFun e F W name ∧ (PTime e fun a => vanishing (G a).points) ∧ (PTime e fun a => (G a).base) ∧
    (∀ a, (G a).IsSubproblem (d a) ((F a).tuples (W a)) (col a) (name a)) ∧ ∀ a, c a → (G a).points.Nonempty

theorem RecursesWhen.mono {c c' : α → Prop} (h : RecursesWhen e F W col d c) (imp : ∀ a, c' a → c a) :
    RecursesWhen e F W col d c' :=
  let ⟨G, name, implicit, points, base, valid, nonempty⟩ := h
  ⟨G, name, implicit, points, base, valid, fun a h => nonempty a (imp a h)⟩

/-- The machine can try all numbers below a bound, and keep a subproblem that is not empty. -/
theorem RecursesWhen.search {c : (Σ _ : α, ℕ) → Prop} (hn : PTime e n)
    (h : RecursesWhen (ext e fun _ => ℕ) (fun p => F p.1) (fun p => W p.1) (fun p => col p.1) (fun p => d p.1) c) :
    RecursesWhen e F W col d fun a => ∃ i < n a, c ⟨a, i⟩ := by
  obtain ⟨G, name, implicit, points, base, valid, nonempty⟩ := h
  obtain ⟨i, hi, found⟩ := exists_ptime_search (P := fun a i => (G ⟨a, i⟩).points.Nonempty) hn
    ((PDec.ltNat (.const 0) (PTime.natDegree points)).congr fun _ => by rw [natDegree_vanishing, card_pos])
  exact ⟨fun a => G ⟨a, i a⟩, _, implicit.pull (fun a => ⟨a, i a⟩) hi.ptree_ext, points.pull _ hi.ptree_ext,
    base.pull _ hi.ptree_ext, fun a => valid ⟨a, i a⟩, fun a ⟨j, lt, hj⟩ => found a j lt (nonempty _ hj)⟩

namespace ImplicitColoring

/-- The subproblem of given colors `k₁` and `k₂`, on the `s`-tuples of a given color `k`. -/
theorem subproblem (h : ImplicitColoring e F W col) (hd : PTime e d) (hs : PTime e s) (hk : PTime e k)
    (h₁ : PTime e k₁) (h₂ : PTime e k₂) :
    RecursesWhen e F W col d fun a => (F a).HasSmallIndex (W a) (col a) (s a) (k a) (k₁ a) (k₂ a) (d a) := by
  -- The points are the names of the small blocks, and `base` computes the name of the large block from them.
  obtain ⟨small, hsmall, iff₁⟩ := h.exists_block_names hs h₁ h₁
  obtain ⟨large, hlarge, iff₂⟩ := h.exists_block_names hs h₁ h₂
  have inClass := (h.family.length_eq hs).and (h.color_eq hk)
  obtain ⟨base, hbase, formula⟩ := (hlarge.restrict inClass).descend (hsmall.restrict inClass)
  let G (a : α) : Family (K a) := ⟨((F a).colorClass (W a) (col a) (s a) (k a)).image (small a), base a⟩
  -- The fibers with between `2` and `d` points are kept.
  have above := (hsmall.restrict inClass).image.self.eval hbase
  have kept := (above.fiberCard above).test (c := fun a i => 2 ≤ i ∧ i ≤ d a) (fun _ _ _ => card_filter_le ..)
    ((PDec.leNat (.const 2) PTime.var).and (PDec.leNat PTime.var hd.weaken))
  refine ⟨fun a => (G a).smallFibers (d a), small, hsmall, kept.subset.polynomial, hbase,
    fun a => ⟨Family.hasDegree_smallFibers, (formula a).1.trans (card_filter_le ..), k a, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
    exact ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2.2, rfl⟩
  -- If the index is small at `u`, then the fiber of its block is one of them.
  rintro a ⟨room, u, hu, color, range⟩
  set P := (F a).colorClass (W a) (col a) (s a) (k a)
  have small_eq (x) (hx : x ∈ P) (y) (hy : y ∈ P) :=
    iff₁ a room x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1
  have large_eq (x) (hx : x ∈ P) (y) (hy : y ∈ P) :=
    iff₂ a room x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1
  have size : #((G a).fiber (small a u)) = _ := card_fiber_eq_index small_eq large_eq
    ((formula a).2 fun x hx y hy eq => (large_eq x hx y hy).2 ((small_eq x hx y hy).1 eq).add_color) fun v joined =>
      let ⟨len, mem, _⟩ := Family.reached_of_joined room (mem_filter.1 hu).1 (mem_filter.1 hu).2.1 joined
      mem_filter.2 ⟨Family.mem_tuples_of_sublist mem (by simp), len, color v joined⟩
  exact ⟨small a u, mem_filter.2 ⟨mem_image_of_mem _ hu, by rw [size]; exact range⟩⟩

/-- **The recursion rule.** If the other two rules do not apply and the points are still one class, then the machine
finds a subproblem of degree `d`, for any `d` that bounds the `(1 - η)`th powers of the sizes of the fibers. -/
theorem recursion_rule (h : ImplicitColoring e F (fun a => 2 * w a) col) (hd : PTime e d) {η : ℝ}
    (fibers : ∀ a, ∀ x ∈ (F a).points, 2 ≤ #((F a).fiber x) ∧ WidthSuffices η (w a) #((F a).fiber x) ∧
      ∀ i : ℕ, i ≤ (#((F a).fiber x) : ℝ) ^ (1 - η) → i ≤ d a) :
    RecursesWhen e F (fun a => 2 * w a) col d fun a => (F a).Coherent (2 * w a) (col a) ∧
      (∀ s k, ¬(F a).IsMatching (2 * w a) (col a) s k) ∧ (F a).OneClass (col a) := by
  -- Try all lengths `s` and all colors `k`, `k₁` and `k₂`.
  have each := h.weaken.weaken.weaken.weaken.subproblem hd.weaken.weaken.weaken.weaken
    PTime.var.weaken.weaken.weaken PTime.var.weaken.weaken PTime.var.weaken PTime.var
  refine .mono (.search h.family.width.succ (.search h.weaken.card (.search h.weaken.weaken.card
    (.search h.weaken.weaken.weaken.card each)))) ?_
  rintro a ⟨coherent, none, one⟩
  obtain ⟨x, hx⟩ := h.family.nonempty a
  obtain ⟨two, enough, le⟩ := fibers a x hx
  obtain ⟨s, k, p₁, h₁, p₂, h₂, small⟩ := coherent.exists_smallIndex one none hx two enough le
  have ⟨room, u, hu, _⟩ := small
  obtain ⟨mem, -, color⟩ := mem_filter.1 hu
  exact ⟨s, by omega, k, color ▸ h.lt a u mem, _, h.lt a p₁ h₁, _, h.lt a p₂ h₂, small⟩

end ImplicitColoring

end PolynomialFactoring

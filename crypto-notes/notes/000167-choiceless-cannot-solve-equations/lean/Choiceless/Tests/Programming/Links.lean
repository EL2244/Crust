import Choiceless.Tests.Ordered.Simulation
/-! Pairs with projections, and *links*: a link matches the two members of one unordered pair with those of another. -/
namespace Choiceless.Tests
open Finset HF
noncomputable section

variable {τ : Vocabulary} {V A : Type} {x y x' y' : HF A}

/-! ## Pairs -/

open Classical in
/-- The member of a singleton. -/
def the (s : Finset (HF A)) : HF A := if h : ∃ w, s = {w} then h.choose else 0

@[simp] theorem the_singleton (w : HF A) : the {w} = w := by
  have h : ∃ w', ({w} : Finset (HF A)) = {w'} := ⟨w, rfl⟩
  rw [the, dite_eq_left h]
  exact (singleton_injective h.choose_spec).symm

/-- The unordered pair. -/
def up (x y : HF A) : HF A := set {x, y}

theorem up_comm (x y : HF A) : up x y = up y x := congrArg set (pair_comm x y)
@[simp] theorem elems_up : (up x y).elems = {x, y} := elems_set _

theorem up_eq_up : up x y = up x' y' ↔ x = x' ∧ y = y' ∨ x = y' ∧ y = x' := by
  rw [up, up, set_inj, ← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff]

theorem zero_ne_up : 0 ≠ up x y := fun h =>
  (insert_nonempty x {y}).ne_empty (by simpa using (congrArg elems h).symm)

/-- Wiener's ordered pair. -/
def pr (x y : HF A) : HF A := up (up (up x x) 0) (up (up y y) (up y y))

def fst (u : HF A) : HF A := the (((u.elems.filter fun s => 0 ∈ s.elems).biUnion elems).biUnion elems)
def snd (u : HF A) : HF A := the (((u.elems.filter fun s => ¬0 ∈ s.elems).biUnion elems).biUnion elems)

@[simp] theorem fst_pr : fst (pr x y) = x := by simp [fst, pr, filter_insert, filter_singleton, zero_ne_up]
@[simp] theorem snd_pr : snd (pr x y) = y := by simp [snd, pr, filter_insert, filter_singleton, zero_ne_up]

@[simp] theorem pr_inj : pr x y = pr x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨by simpa using congrArg fst h, by simpa using congrArg snd h⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩

theorem pr_ne_zero : pr x y ≠ 0 := zero_ne_up.symm

section
variable {f g : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → HF 𝔄.Elem}
  {s t : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Finset (HF 𝔄.Elem)}

theorem Expressible.the (hs : ExpressibleSet s) : Expressible fun 𝔄 α => the (s 𝔄 α) :=
  (Expressible.static .theUnique fun _ => hs).congr fun 𝔄 α => congrArg Tests.the (elems_set _)

theorem Expressible.one : Expressible fun (𝔄 : FinStructure τ) (_ : V → HF 𝔄.Elem) => 1 := ExpressibleNat.const 1

theorem Expressible.up (hf : Expressible f) (hg : Expressible g) : Expressible fun 𝔄 α => up (f 𝔄 α) (g 𝔄 α) :=
  .set (.pair hf hg)

theorem Expressible.pr (hf : Expressible f) (hg : Expressible g) : Expressible fun 𝔄 α => pr (f 𝔄 α) (g 𝔄 α) :=
  ((hf.up hf).up .zero).up ((hg.up hg).up (hg.up hg))

theorem Expressible.fst (hf : Expressible f) : Expressible fun 𝔄 α => fst (f 𝔄 α) :=
  .the (.biUnion (.biUnion (.filter (.elems hf) (.mem .zero (.elems (.var none)))) (.elems (.var none)))
    (.elems (.var none)))

theorem Expressible.snd (hf : Expressible f) : Expressible fun 𝔄 α => snd (f 𝔄 α) :=
  .the (.biUnion (.biUnion (.filter (.elems hf) (.not (.mem .zero (.elems (.var none))))) (.elems (.var none)))
    (.elems (.var none)))

theorem ExpressibleSet.rename {W : Type} (h : ExpressibleSet s) (σ : V → W) :
    ExpressibleSet fun 𝔄 α => s 𝔄 fun v => α (σ v) := Expressible.rename h σ

end

/-! ## Links -/

theorem bits {P : ZMod 2 → Prop} (zero : P 0) (one : P 1) (b : ZMod 2) : P b := by
  fin_cases b
  exacts [zero, one]

@[simp] theorem one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

variable {f g h t t' : ZMod 2 → HF A}

/-- The same two objects, exchanged if `s = 1`. -/
def shifted (s : ZMod 2) (f : ZMod 2 → HF A) : ZMod 2 → HF A := fun b => f (b + s)

@[simp] theorem shifted_zero : shifted 0 f = f := by funext b; simp [shifted]

/-- The set of the two pairs `(f b, g b)`. -/
def link (f g : ZMod 2 → HF A) : Finset (HF A) := {pr (f 0) (g 0), pr (f 1) (g 1)}

theorem link_shifted (s : ZMod 2) : link (shifted s f) (shifted s g) = link f g := by
  induction s using bits with
  | zero => simp
  | one => simp [link, shifted, pair_comm]

/-- If `f a` and `t b` stand for the values `a` and `b` of two bits, this stands for the value `a + b` of their sum. -/
def add (f t : ZMod 2 → HF A) : ZMod 2 → HF A := fun b => up (up (f 0) (t b)) (up (f 1) (t (b + 1)))

theorem add_ne (hf : f 0 ≠ f 1) (ht : t 0 ≠ t 1) : add f t 0 ≠ add f t 1 := by
  simp only [add, ne_eq, up_eq_up, zero_add, one_add_one]
  grind

theorem add_shifted (s r : ZMod 2) : add (shifted s f) (shifted r t) = shifted (s + r) (add f t) := by
  funext b
  induction s using bits with
  | zero => simp [add, shifted, add_right_comm]
  | one =>
    have : b + (1 + r) + 1 = b + r := by rw [add_comm 1 r, add_assoc, add_assoc, one_add_one, add_zero]
    simp only [add, shifted, zero_add, one_add_one, this]
    rw [up_comm, add_assoc b 1 r]

/-- Add two links. -/
def addLinks (P Q : Finset (HF A)) : Finset (HF A) :=
  P.biUnion fun u => (P.filter fun u' => ¬u' = u).biUnion fun u' =>
  Q.biUnion fun w => (Q.filter fun w' => ¬w' = w).image fun w' =>
    pr (up (up (fst u) (fst w)) (up (fst u') (fst w'))) (up (up (snd u) (snd w)) (up (snd u') (snd w')))

theorem addLinks_link (hf : f 0 ≠ f 1) (ht : t 0 ≠ t 1) :
    addLinks (link f g) (link t t') = link (add f t) (add g t') := by
  simp only [addLinks, link, filter_insert, filter_singleton, biUnion_insert, singleton_biUnion, pr_inj, hf, hf.symm,
    ht, ht.symm, and_self, not_true, false_and, not_false_iff, ite_true, ite_false, image_singleton, fst_pr, snd_pr, add,
    zero_add, one_add_one, insert_empty_eq, image_insert, image_empty, biUnion_empty, union_empty]
  rw [up_comm (up (f 1) (t 0)), up_comm (up (g 1) (t' 0)), up_comm (up (f 1) (t 1)), up_comm (up (g 1) (t' 1))]
  ext; simp; tauto

/-- Follow one link, then another. -/
def compose (P Q : Finset (HF A)) : Finset (HF A) :=
  P.biUnion fun u => (Q.filter fun w => fst w = snd u).image fun w => pr (fst u) (snd w)

theorem compose_link (hg : g 0 ≠ g 1) (s : ZMod 2) :
    compose (link f (shifted s g)) (link g h) = link f (shifted s h) := by
  induction s using bits <;>
    simp [compose, link, shifted, filter_insert, filter_singleton, hg, hg.symm]

section
variable {s t : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Finset (HF 𝔄.Elem)}

theorem ExpressibleSet.addLinks (hs : ExpressibleSet s) (ht : ExpressibleSet t) :
    ExpressibleSet fun 𝔄 α => addLinks (s 𝔄 α) (t 𝔄 α) := by
  unfold Tests.addLinks
  refine .biUnion hs (.biUnion (.filter (hs.rename some) ?_) (.biUnion (ht.rename (some ∘ some))
    (.image (.filter (ht.rename (some ∘ some ∘ some)) ?_) ?_))) <;>
  express [Expressible.pr, Expressible.up, Expressible.fst, Expressible.snd, ExpressibleProp.eq]

theorem ExpressibleSet.compose (hs : ExpressibleSet s) (ht : ExpressibleSet t) :
    ExpressibleSet fun 𝔄 α => compose (s 𝔄 α) (t 𝔄 α) := by
  unfold Tests.compose
  refine .biUnion hs (.image (.filter (ht.rename some) ?_) ?_) <;>
  express [Expressible.pr, Expressible.fst, Expressible.snd, ExpressibleProp.eq]

end

/-! ## Counting objects -/

variable {D : Set (HF A)} {b : ℕ}

/-- A domain can be extended by a family of its subsets. -/
theorem exists_extension {ι : Type} (hD : IsDomain D) (small : D.ncard ≤ b) (I : Finset ι) (F : ι → Finset (HF A))
    (inside : ∀ i ∈ I, ∀ x ∈ F i, x ∈ D) :
    ∃ D', IsDomain D' ∧ D ⊆ D' ∧ (∀ i ∈ I, set (F i) ∈ D') ∧ D'.ncard ≤ b + I.card := by
  refine ⟨D ∪ (I.image fun i => set (F i)),
    ⟨hD.finite.union (finite_toSet _), ?_, fun a => .inl (hD.atom a), .inl hD.one⟩,
    Set.subset_union_left, fun i hi => .inr (mem_image_of_mem _ hi), ?_⟩
  · rintro y (hy | hy) x hx
    · exact .inl (hD.transitive y hy x hx)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact .inl (inside i hi x (by simpa using hx))
  · grw [Set.ncard_union_le, small, Set.ncard_coe_finset, card_image_le]

theorem exists_unordered_pairs (hD : IsDomain D) (small : D.ncard ≤ b) :
    ∃ D', IsDomain D' ∧ D ⊆ D' ∧ (∀ x ∈ D, ∀ y ∈ D, up x y ∈ D') ∧ D'.ncard ≤ (b + 1) ^ 2 := by
  obtain ⟨D', hD', sub, mem, le⟩ := exists_extension hD small (hD.finite.toFinset ×ˢ hD.finite.toFinset)
    (fun i => {i.1, i.2}) (by simp +contextual [or_imp])
  refine ⟨D', hD', sub, fun x hx y hy => mem (x, y) (by simp [hx, hy]), le.trans ?_⟩
  rw [card_product, ← Set.ncard_eq_toFinset_card D hD.finite]
  nlinarith [Nat.mul_le_mul small small]

theorem exists_pairs (hD : IsDomain D) (small : D.ncard ≤ b) :
    ∃ D', IsDomain D' ∧ D ⊆ D' ∧ (∀ x ∈ D, ∀ y ∈ D, up x y ∈ D' ∧ pr x y ∈ D') ∧ D'.ncard ≤ (b + 3) ^ 8 := by
  obtain ⟨D₁, h₁, s₁, m₁, b₁⟩ := exists_unordered_pairs hD small
  obtain ⟨D₂, h₂, s₂, m₂, b₂⟩ := exists_unordered_pairs h₁ b₁
  obtain ⟨D₃, h₃, s₃, m₃, b₃⟩ := exists_unordered_pairs h₂ b₂
  refine ⟨D₃, h₃, (s₁.trans s₂).trans s₃, fun x hx y hy => ⟨s₃ (s₂ (m₁ x hx y hy)),
    m₃ _ (m₂ _ (m₁ x hx x hx) _ h₁.zero) _ (m₂ _ (m₁ y hy y hy) _ (m₁ y hy y hy))⟩, b₃.trans ?_⟩
  have one : (b + 1) ^ 2 + 1 + 1 ≤ (b + 3) ^ 2 := by nlinarith
  have two : ((b + 1) ^ 2 + 1) ^ 2 + 1 ≤ ((b + 3) ^ 2) ^ 2 :=
    le_trans (by nlinarith) (Nat.pow_le_pow_left one 2)
  exact (Nat.pow_le_pow_left two 2).trans_eq (by ring)

end
end Choiceless.Tests

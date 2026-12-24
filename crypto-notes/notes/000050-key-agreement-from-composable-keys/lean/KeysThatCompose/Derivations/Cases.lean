import KeysThatCompose.Derivations.Triples
import Shared.Algebra.Groups.SemidirectProduct

/-!
# Splitting into cases without a test for membership (Lemma 7.2)

A coset of `H` is split into cosets of a smaller subgroup `H'`, with representatives `t τ`. In `Inference.refine` Bob
works out how his mask permutes these cosets, and for that he must recognize `H'`. This file has the paper's variant,
in which he need not. He *spreads* each of his points `y` into the tuple of all `t τ • y`, and sends the entries in a
random order. The old mask is lost in that order, and the order is something that he knows.

So the spread tuples hold a literal about the wreath product, which masks each entry of a tuple and permutes them.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity Equiv

/-! ## The wreath product -/

/-- A key for each entry of a tuple, and a permutation of the entries. -/
abbrev Wreath (S G : Type) [Group G] : Type := WreathProduct G (Perm S) S

variable {G X S : Type} [Group G]

/-- One key for all entries. -/
def Wreath.diagonal (g : G) : Wreath S G := ⟨fun _ => g, 1⟩

/-- A literal about single points, as a literal about constant tuples. -/
def Literal.everywhere (P : Literal G) : Literal (Wreath S G) := ⟨P.mask.map .diagonal, fun b => .diagonal (P.side b)⟩

/-- An inference about single points, as an inference about constant tuples. -/
def Inference.everywhere (I : Inference G X (Option S)) :
    Inference (Wreath (Option S) G) (Option S → X) (Option S) where
  either := I.either
  slots := I.slots
  mask := I.mask.map .diagonal
  pair p q τ j _ := I.pair (p · none) (q · none) τ j
  slot h := I.slot (h.left none)
  undo h := .diagonal (I.undo (h.left none))

variable [MulAction G X] {x : X}

/-- The entries are permuted, and then each is encrypted under the key of its new place. -/
instance : MulAction (Wreath S G) (S → X) where
  smul a y σ := a.left σ • y (a.right.symm σ)
  one_smul y := funext fun σ => one_smul G (y σ)
  mul_smul a b _ := funext fun σ => mul_smul (a.left σ) (b.left _) _

theorem Wreath.smul_apply (a : Wreath S G) (y : S → X) (σ : S) : (a • y) σ = a.left σ • y (a.right.symm σ) := rfl

/-! ## Constant tuples behave like single points -/

theorem IsMask.everywhere {mask : Law G} (h : IsMask mask) : IsMask (mask.map (Wreath.diagonal (S := S))) := by
  intro g hg
  obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hg
  exact congrArg (·.map (Wreath.diagonal (S := S))) (h g mem)

theorem Masked.everywhere {mask : Law G} {y : X} (h : Masked mask x y) :
    Masked (mask.map (Wreath.diagonal (S := S))) (fun _ : S => x) fun _ => y :=
  let ⟨g, hg, eq⟩ := h
  ⟨.diagonal g, Law.mem_support_map.2 ⟨g, hg, rfl⟩, funext fun _ => eq⟩

theorem Literal.HeldBy.of_everywhere {P : Literal G} {p : F2 → Option S → X} {v : F2}
    (h : (P.everywhere (S := Option S)).HeldBy (fun _ => x) p v) : P.HeldBy x (p · none) v := fun j => by
  obtain ⟨g, hg, eq⟩ := h j
  obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hg
  exact ⟨g, mem, congrFun eq none⟩

theorem Inference.Valid.everywhere {I : Inference G X (Option S)} {P Q : Literal G} {R : Option S → Literal G}
    (h : I.Valid x P Q R) : I.everywhere.Valid (fun _ => x) P.everywhere Q.everywhere fun τ => (R τ).everywhere where
  mask := h.mask.everywhere
  nonempty := h.nonempty
  permutes g hg := by
    obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hg
    exact h.permutes g mem
  dummy u hu _ _ hp hq := (h.dummy u hu _ _ hp.of_everywhere hq.of_everywhere).imp fun _ hτ => ⟨hτ.1, hτ.2.everywhere⟩
  real u hu p q hp hq g hg eq τ hτ k hk j := by
    obtain ⟨g, own, rfl⟩ := Law.mem_support_map.1 hg
    obtain ⟨k, fresh, rfl⟩ := Law.mem_support_map.1 hk
    exact Masked.everywhere (h.real u hu _ _ hp.of_everywhere hq.of_everywhere g own (congrFun eq none) τ hτ k fresh j)

/-! ## Cosets -/

/-- The `t τ` represent the cosets of `H'` in `H`: one of them lies in `H'`, and masks from `H` permute their cosets. -/
structure Cosets (H H' : Law G) (cases : Finset S) (t : S → G) : Prop where
  mask : IsMask H'
  trivial : ∃ τ ∈ cases, t τ ∈ H'.support
  permuted : ∀ h ∈ H.support, ∃ π : Perm {τ // τ ∈ cases}, ∀ τ, t τ.1 * h * (t (π τ).1)⁻¹ ∈ H'.support

theorem cosets_of_partition [Finite G] {H H' : Subgroup G} {cases : Finset S} {t : S → G}
    (cover : ∀ h, h ∈ H ↔ ∃ τ ∈ cases, h * (t τ)⁻¹ ∈ H')
    (distinct : ∀ τ ∈ cases, ∀ σ ∈ cases, t τ * (t σ)⁻¹ ∈ H' → τ = σ) :
    Cosets (uniformIn H) (uniformIn H') cases t := by
  refine ⟨isMask_uniformIn H', by simpa using (cover 1).1 H.one_mem, fun h hh => ?_⟩
  choose f mem same using fun τ : {τ // τ ∈ cases} =>
    (cover _).1 (H.mul_mem ((cover (t τ)).2 ⟨τ, τ.2, by simp⟩) (mem_support_uniformIn.1 hh))
  have injective : Function.Injective fun τ => (⟨f τ, mem τ⟩ : {τ // τ ∈ cases}) := fun τ σ eq =>
    Subtype.ext <| distinct τ τ.2 σ σ.2 <| by
      simpa [show f τ = f σ from congrArg Subtype.val eq, mul_assoc] using H'.mul_mem (same τ) (H'.inv_mem (same σ))
  exact ⟨.ofBijective _ (Finite.injective_iff_bijective.1 injective), fun τ => mem_support_uniformIn.2 (same τ)⟩

theorem Cosets.lift {H H' : Law G} {cases : Finset S} {t : S → G} (h : Cosets H H' cases t) :
    Cosets (H.map thrice) (H'.map thrice) cases fun τ => thrice (t τ) := by
  refine ⟨h.mask.lift, h.trivial.imp fun _ hτ => ⟨hτ.1, Law.mem_support_map.2 ⟨_, hτ.2, rfl⟩⟩, fun g hg => ?_⟩
  obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hg
  exact (h.permuted g mem).imp fun _ hπ τ => Law.mem_support_map.2 ⟨_, hπ τ, rfl⟩

/-! ## Spreading and splitting -/

variable [Finite S] [DecidableEq S] (x) (H' : Law G) (cases : Finset (Option S)) (t : Option S → G)

/-- A mask from `H'` for each entry, and a random order of the `cases`. -/
def spreadMask : Law (Wreath (Option S) G) :=
  (unif (Perm {τ // τ ∈ cases})).bind fun π => (Law.pi fun _ => H').map fun keys => ⟨keys, Perm.ofSubtype π⟩

/-- The literal that Bob holds once he has spread a holding of `P`. -/
def Literal.spread (P : Literal G) : Literal (Wreath (Option S) G) :=
  ⟨spreadMask H' cases, fun b => ⟨fun τ => if τ ∈ cases then t τ * P.side b else 1, 1⟩⟩

/-- Alice pairs each entry of Bob's tuple with the public point, and Bob finds the pairs again by their order. -/
def Inference.split : Inference (Wreath (Option S) G) (Option S → X) (Option S) where
  either := 0
  slots := cases
  mask := H'.map .diagonal
  pair _ q τ j _ := if j = 0 then x else q 0 τ
  slot h τ := h.right τ
  undo _ := .diagonal 1

variable {x H' cases t} {P : Literal G}

theorem mem_support_spreadMask {g : Wreath (Option S) G} : g ∈ (spreadMask H' cases).support ↔
    ∃ (π : Perm {τ // τ ∈ cases}) (keys : Option S → G), (∀ τ, keys τ ∈ H'.support) ∧ ⟨keys, Perm.ofSubtype π⟩ = g := by
  simp [spreadMask]

theorem isMask_spreadMask (h : IsMask H') : IsMask (spreadMask H' cases) := by
  intro g hg
  obtain ⟨π₀, keys₀, mem, rfl⟩ := mem_support_spreadMask.1 hg
  conv_rhs => rw [spreadMask, ← law_mul_right π₀, law_bind]
  rw [spreadMask, Law.bind_map]
  refine Law.bind_congr _ fun π => ?_
  conv_rhs => rw [← funext fun σ => h _ (mem ((Perm.ofSubtype π).symm σ)), Law.pi_map, map_mul]
  rfl

/-- Spreading is non-interactive. -/
theorem Cosets.heldBy_spread (h : Cosets P.mask H' cases t) {p : F2 → X} {v : F2} (held : P.HeldBy x p v) :
    (P.spread H' cases t).HeldBy (fun _ : Option S => x) (fun j τ => if τ ∈ cases then t τ • p j else x) v := by
  intro j
  obtain ⟨g, hg, eq⟩ := held j
  obtain ⟨π, hπ⟩ := h.permuted g hg
  have entries (τ : Option S) : Masked H' (((P.spread H' cases t).side (v + j)).left (Perm.ofSubtype π τ) • x)
      (if τ ∈ cases then t τ • p j else x) := by
    by_cases mem : τ ∈ cases
    · exact ⟨_, hπ ⟨τ, mem⟩, by simp [Literal.spread, Perm.ofSubtype_apply_of_mem π mem, mem, eq, mul_smul]⟩
    · simpa [Literal.spread, Perm.ofSubtype_apply_of_not_mem π mem, mem] using h.mask.masked_self x
  choose keys mem masked using entries
  exact ⟨_, mem_support_spreadMask.2 ⟨π⁻¹, keys, mem, rfl⟩, funext masked⟩

/-- **Refine:** from the spread of `1 ∼ z` infer that `1 ∼ t τ * z` under `H'`, for some case `τ`. -/
theorem Cosets.valid_split (h : Cosets P.mask H' cases t) (first : P.side 0 = 1) {R : Option S → Literal G}
    (hR : ∀ τ, (R τ).mask = H' ∧ (R τ).side 0 = 1 ∧ (R τ).side 1 = t τ * P.side 1) :
    (Inference.split x H' cases).Valid (fun _ => x) (P.spread H' cases t) (P.spread H' cases t)
      fun τ => (R τ).everywhere := by
  have order {g} (hg : g ∈ (spreadMask H' cases).support) (τ) : g.right τ ∈ cases ↔ τ ∈ cases := by
    obtain ⟨π, keys, -, rfl⟩ := mem_support_spreadMask.1 hg
    exact Perm.ofSubtype_apply_mem_iff_mem π τ
  -- The entry to which Bob's order has moved the case `τ` is a masked copy of that case.
  have entry {g} (hg : g ∈ (spreadMask H' cases).support) {τ} (hτ : τ ∈ cases) (b : F2) :
      Masked H' ((t τ * P.side b) • x) ((g • (P.spread H' cases t).side b • fun _ : Option S => x) (g.right τ)) := by
    obtain ⟨π, keys, mem, rfl⟩ := mem_support_spreadMask.1 hg
    exact ⟨_, mem (Perm.ofSubtype π τ), by simp [Wreath.smul_apply, Literal.spread, hτ]⟩
  obtain ⟨τ₀, hτ₀, trivial⟩ := h.trivial
  refine ⟨h.mask.everywhere, ⟨τ₀, hτ₀⟩, fun g hg => g.right.bijOn (order hg), ?_, ?_⟩
  · intro u hu _ q _ hq
    obtain rfl := hu rfl
    obtain ⟨g, hg, eq⟩ := hq 0
    refine ⟨g.right τ₀, (order hg τ₀).2 hτ₀, Masked.everywhere (x := x) (y := q 0 _) ?_⟩
    exact eq ▸ (h.mask.masked_iff ⟨_, trivial, by rw [first, mul_one]⟩).1 (entry hg hτ₀ 0)
  · intro u hu p q _ _ g hg eq τ hτ _ hk j
    obtain rfl := hu rfl
    obtain ⟨k, fresh, rfl⟩ := Law.mem_support_map.1 hk
    obtain ⟨mask, zero, one⟩ := hR τ
    refine Masked.everywhere (x := (R τ).side (1 + 1 + j) • x)
      (y := (1 : G) • k • if j = 0 then x else q 0 (g.right τ)) ?_
    rw [mask, F2.module_add_self, zero_add, one_smul]
    rcases F2.eq_zero_or_one j with rfl | rfl
    · exact ⟨k, fresh, by simp [zero]⟩
    · rw [one, ite_eq_right one_ne_zero, eq]
      exact (h.mask.masked_iff (entry hg hτ 1)).1 ⟨k, fresh, rfl⟩

end KeysThatCompose.Derivations

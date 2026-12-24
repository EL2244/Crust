import Nechiporuk.Definitions.Functions
import Nechiporuk.Models.Subfunctions

/-!
# Connectivity, matching and nonsingularity at once (Step 5 of Section 8.2)

*Close up* a graph with a source `s` and a sink `t`: add an arc from `t` to `s`, and a loop at each other vertex. If the
new adjacency matrix is nonsingular, then it has a perfect matching, and if it has a perfect matching, then the graph had
a path from `s` to `t`. Our lower bounds hold for every function that lies between the first property and the last.
-/

noncomputable section

namespace Nechiporuk.Connectivity

open Finset Function

variable {V W L : Type} [Field L] {s t : V} {x : V × V → Bool}

/-- The graph `x` has a path from `s` to `t`. -/
def Reaches (s t : V) (x : V × V → Bool) : Prop := Relation.ReflTransGen (fun u w => x (u, w)) s t

variable [DecidableEq V]

/-- The closed-up graph. The new arc is the only one that leaves `t` or enters `s`. -/
def closeUp (s t : V) (x : V × V → Bool) : V × V → Bool :=
  fun (u, w) => if u = t ∨ w = s then u = t ∧ w = s else u = w || x (u, w)

theorem isSubstitution_closeUp (s t : V) : IsSubstitution (closeUp s t) := fun (u, w) => by
  by_cases ends : u = t ∨ w = s
  · exact .inl ⟨_, fun _ => ite_eq_left ends⟩
  by_cases loop : u = w
  · exact .inl ⟨true, fun _ => (ite_eq_right ends).trans (by simp [loop])⟩
  · exact .inr ⟨(u, w), fun _ => (ite_eq_right ends).trans (by simp [loop])⟩

variable [Fintype V]

/-- A non-zero determinant has a non-zero term. -/
theorem exists_matching_of_det_ne_zero (h : (bitMatrix L x).det ≠ 0) : ∃ σ : Equiv.Perm V, ∀ u, x (u, σ u) := by
  rw [← Matrix.det_transpose, Matrix.det_apply'] at h
  obtain ⟨σ, -, term⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ, fun u => by simpa [bitMatrix] using prod_ne_zero_iff.1 (right_ne_zero_of_mul term) u (mem_univ u)⟩

/-- In a cycle cover of the closed-up graph, the cycle through `s` can return only by way of `t`. -/
theorem reaches_of_matching {σ : Equiv.Perm V} (cover : ∀ u, closeUp s t x (u, σ u)) : Reaches s t x := by
  by_contra cut
  have step (u : {u // Reaches s u x}) : σ u ≠ s ∧ Reaches s (σ u) x := by
    have : u.1 ≠ t := fun h => cut (h ▸ u.2)
    obtain ⟨ne, loop | arc⟩ : σ u ≠ s ∧ (u = σ u ∨ x (u, σ u)) := by simpa [closeUp, this] using cover u
    exacts [⟨ne, loop ▸ u.2⟩, ⟨ne, u.2.tail arc⟩]
  have injective : Injective fun u : {u // Reaches s u x} => (⟨σ u, (step u).2⟩ : {u // Reaches s u x}) :=
    fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))
  obtain ⟨u, hu⟩ := Finite.injective_iff_surjective.1 injective ⟨s, .refl⟩
  exact (step u).1 (congrArg Subtype.val hu)

/-! ## Nonsingularity, by way of the kernel -/

/-- `z` lies in the kernel of the adjacency matrix of the closed-up graph. -/
structure InKernel (s t : V) (x : V × V → Bool) (z : V → L) : Prop where
  source : z s = 0
  row : ∀ u ≠ t, z u + ∑ w, (if u ≠ w ∧ x (u, w) then z w else 0) = 0

variable (L) in
/-- The adjacency matrix of the closed-up graph is nonsingular over `L`. -/
def Nonsingular (s t : V) (x : V × V → Bool) : Prop := ∀ z : V → L, InKernel s t x z → ∀ u, z u = 0

theorem mulVec_eq_zero_iff (z : V → L) : (bitMatrix L (closeUp s t x)).mulVec z = 0 ↔ InKernel s t x z := by
  have last : (bitMatrix L (closeUp s t x)).mulVec z t = z s := by simp [Matrix.mulVec, dotProduct, bitMatrix, closeUp]
  have other (source : z s = 0) (u : V) (hu : u ≠ t) :
      (bitMatrix L (closeUp s t x)).mulVec z u = z u + ∑ w, if u ≠ w ∧ x (u, w) then z w else 0 := by
    rw [show z u = ∑ w, if u = w then z w else 0 by simp, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases ws : w = s
    · simp [ws, source]
    · obtain rfl | loop := eq_or_ne u w <;> simp [bitMatrix, closeUp, *]
  refine ⟨fun h => ?_, fun h => funext fun u => ?_⟩
  · have source := last.symm.trans (congrFun h t)
    exact ⟨source, fun u hu => (other source u hu).symm.trans (congrFun h u)⟩
  · obtain rfl | hu := eq_or_ne u t
    exacts [last.trans h.source, (other h.source u hu).trans (h.row u hu)]

theorem nonsingular_iff : Nonsingular L s t x ↔ (bitMatrix L (closeUp s t x)).det ≠ 0 := by
  simp only [Ne, ← Matrix.exists_mulVec_eq_zero_iff, mulVec_eq_zero_iff]
  exact ⟨fun h ⟨z, ne, hz⟩ => ne (funext (h z hz)), fun h z hz => congrFun (by_contra fun ne => h ⟨z, ne, hz⟩)⟩

theorem Nonsingular.reaches (h : Nonsingular L s t x) : Reaches s t x :=
  have ⟨_, cover⟩ := exists_matching_of_det_ne_zero (nonsingular_iff.1 h)
  reaches_of_matching cover

variable (L) in
/-- The function `g` lies between nonsingularity and connectivity. -/
structure DetectsPaths (s t : V) (g : BooleanFunction (V × V)) : Prop where
  of_nonsingular : ∀ x, Nonsingular L s t x → g x
  reaches : ∀ x, g x → Reaches s t x

theorem detectsPaths_reaches : DetectsPaths L s t (Reaches s t) := ⟨fun _ h => h.reaches, fun _ h => h⟩

theorem detectsPaths_matching : DetectsPaths L s t fun x => ∃ σ : Equiv.Perm V, ∀ u, closeUp s t x (u, σ u) :=
  ⟨fun _ h => exists_matching_of_det_ne_zero (nonsingular_iff.1 h), fun _ ⟨_, cover⟩ => reaches_of_matching cover⟩

theorem detectsPaths_nonsingular : DetectsPaths L s t (Nonsingular L s t) := ⟨fun _ h => h, fun _ h => h.reaches⟩

/-! ## Isolated vertices change nothing -/

section Padding

variable {U : Type} (e : U ↪ W) {x : U × U → Bool} {s t : U}

/-- The graph `x`, placed among more vertices. -/
def pad (x : U × U → Bool) : W × W → Bool := extend (Prod.map e e) x fun _ => false

@[simp] theorem pad_apply (u w : U) : pad e x (e u, e w) = x (u, w) :=
  (e.injective.prodMap e.injective).extend_apply x _ (u, w)

theorem exists_of_pad {a b : W} (h : pad e x (a, b)) : ∃ u w, e u = a ∧ e w = b := by
  by_contra none
  rw [pad, extend_apply' _ _ _ fun ⟨(u, w), h⟩ => none ⟨u, w, Prod.mk.inj h⟩] at h
  cases h

theorem isSubstitution_pad : IsSubstitution (pad e) := fun arc => by
  by_cases h : ∃ a, Prod.map e e a = arc
  · obtain ⟨a, rfl⟩ := h
    exact .inr ⟨a, fun _ => pad_apply e a.1 a.2⟩
  · exact .inl ⟨false, fun _ => extend_apply' _ _ _ h⟩

theorem reaches_of_pad (h : Reaches (e s) (e t) (pad e x)) : Reaches s t x := by
  generalize ht : e t = b at h
  induction h generalizing t with
  | refl => exact e.injective ht ▸ .refl
  | tail _ arc ih =>
    subst ht
    obtain ⟨u, -, rfl, -⟩ := exists_of_pad e arc
    exact (ih rfl).tail (by simpa using arc)

variable [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

theorem inKernel_pad (z : W → L) :
    InKernel (e s) (e t) (pad e x) z ↔ InKernel s t x (z ∘ e) ∧ ∀ a ∉ Set.range e, z a = 0 := by
  have inside (u : U) :
      ∑ b, (if e u ≠ b ∧ pad e x (e u, b) then z b else 0) = ∑ w, if u ≠ w ∧ x (u, w) then z (e w) else 0 := by
    rw [← sum_subset (subset_univ (univ.map e)) fun b _ hb => ite_eq_right fun h => hb ?_]
    · simp
    · obtain ⟨-, w, -, rfl⟩ := exists_of_pad e h.2
      simp
  have outside (a : W) (ha : a ∉ Set.range e) : ∑ b, (if a ≠ b ∧ pad e x (a, b) then z b else 0) = 0 :=
    sum_eq_zero fun b _ => ite_eq_right fun h => have ⟨u, _, hu, _⟩ := exists_of_pad e h.2; ha ⟨u, hu⟩
  refine ⟨fun h => ⟨⟨h.source, fun u hu => ?_⟩, fun a ha => ?_⟩, fun ⟨h, zero⟩ => ⟨h.source, fun a ne => ?_⟩⟩
  · simpa only [inside, comp_apply] using h.row (e u) (e.injective.ne hu)
  · simpa only [outside a ha, add_zero] using h.row a fun h => ha ⟨t, h.symm⟩
  · by_cases ha : a ∈ Set.range e
    · obtain ⟨u, rfl⟩ := ha
      rw [inside]
      exact h.row u (mt (congrArg e) ne)
    · rw [outside a ha, zero a ha, add_zero]

theorem nonsingular_pad : Nonsingular L (e s) (e t) (pad e x) ↔ Nonsingular L s t x := by
  simp only [Nonsingular, inKernel_pad]
  refine ⟨fun h z hz u => ?_, fun h z ⟨hz, zero⟩ a => ?_⟩
  · rw [← e.injective.extend_apply z 0 u]
    exact h (extend e z 0) ⟨by rwa [extend_comp e.injective], fun a ha => extend_apply' _ _ _ ha⟩ _
  · by_cases ha : a ∈ Set.range e
    · obtain ⟨u, rfl⟩ := ha
      exact h _ hz u
    · exact zero a ha

theorem DetectsPaths.pad {g : BooleanFunction (W × W)} (h : DetectsPaths L (e s) (e t) g) :
    DetectsPaths L s t fun x => g (pad e x) :=
  ⟨fun _ hx => h.of_nonsingular _ ((nonsingular_pad e).2 hx), fun _ hx => reaches_of_pad e (h.reaches _ hx)⟩

end Padding

/-- A smaller set of vertices can be placed in a larger one, source on source and sink on sink. -/
theorem exists_embedding {U : Type} [Fintype U] {s' t' : U} (ne' : s' ≠ t') (ne : s ≠ t)
    (room : Fintype.card U ≤ Fintype.card V) : ∃ e : U ↪ V, e s' = s ∧ e t' = t := by
  obtain ⟨e₀⟩ := Embedding.nonempty_of_card_le room
  obtain ⟨e, rfl⟩ : ∃ e : U ↪ V, e s' = s := ⟨e₀.trans (Equiv.swap (e₀ s') s).toEmbedding, Equiv.swap_apply_left _ _⟩
  exact ⟨e.trans (Equiv.swap (e t') t).toEmbedding, Equiv.swap_apply_of_ne_of_ne (e.injective.ne ne') ne,
    Equiv.swap_apply_left _ _⟩

end Nechiporuk.Connectivity

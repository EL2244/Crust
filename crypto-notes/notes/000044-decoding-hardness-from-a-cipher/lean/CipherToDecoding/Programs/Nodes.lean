import CipherToDecoding.Programs.Defs

/-!
# Describing a program by the values of its nodes

We never write down the edges of a program. We say what each node computes, and check that this is an affine combination
of the values of earlier nodes (`HasProgram.of_values`).
-/

namespace CipherToDecoding
open Complexity Matrix Fintype

/-- An additive map on bit vectors is given by a matrix. -/
theorem exists_matrix_of_additive {V L : Type} [Fintype V] {φ : (V → F2) → L → F2}
    (additive : ∀ u v, φ (u + v) = φ u + φ v) : ∃ M : Matrix L V F2, ∀ v, φ v = M *ᵥ v := by
  classical
  exact ⟨_, fun v => (LinearMap.toMatrix'_mulVec (F2.linearMap (AddMonoidHom.mk' φ additive)) v).symm⟩

variable {X X' V V' J K L : Type} [Bits X] [Bits X'] {c c' m m' : ℕ}

/-- The functions that a new node can compute from the source and from the nodes that satisfy `earlier`. -/
inductive Next (value : X → V → F2) (earlier : V → Prop) : (X → F2) → Prop
  | source {ℓ} : IsAffine ℓ → Next value earlier ℓ
  | edge {ℓ} (u : V) : IsAffine ℓ → earlier u → Next value earlier fun x => ℓ x * value x u
  | add {f g} : Next value earlier f → Next value earlier g → Next value earlier fun x => f x + g x

namespace Next
variable {value : X → V → F2} {earlier : V → Prop} {f g : X → F2}

theorem congr (h : Next value earlier f) (e : ∀ x, g x = f x) : Next value earlier g := funext e ▸ h

theorem sum (S : Finset J) {f : J → X → F2} (h : ∀ j, Next value earlier (f j)) :
    Next value earlier fun x => ∑ j ∈ S, f j x := by
  induction S using Finset.cons_induction with
  | empty => exact source (.const 0)
  | cons j S hj ih => exact ((h j).add ih).congr fun _ => Finset.sum_cons hj

/-- An additive operator `T` preserves `Next` if it does so on single edges. -/
theorem map {value' : X' → V' → F2} {earlier' : V' → Prop} (h : Next value earlier f) (T : (X → F2) → X' → F2)
    (additive : ∀ f g x, T (fun x => f x + g x) x = T f x + T g x)
    (source : ∀ ℓ, IsAffine ℓ → Next value' earlier' (T ℓ))
    (edge : ∀ ℓ u, IsAffine ℓ → earlier u → Next value' earlier' (T fun x => ℓ x * value x u)) :
    Next value' earlier' (T f) := by
  induction h with
  | source hℓ => exact source _ hℓ
  | edge u hℓ hu => exact edge _ u hℓ hu
  | add _ _ hf hg => exact (hf.add hg).congr (additive _ _)

/-- Parallel edges can be merged, which leaves one label for the source and for each earlier node. -/
theorem exists_labels [Fintype V] (h : Next value earlier f) :
    ∃ label : Option V → X → F2, (∀ u, IsAffine (label u)) ∧ (∀ u x, ¬earlier u → label (some u) x = 0) ∧
      ∀ x, f x = label none x + ∑ u, label (some u) x * value x u := by
  classical
  induction h with
  | @source ℓ hℓ =>
    exact ⟨fun o x => (if o = none then 1 else 0) * ℓ x, fun _ => hℓ.const_mul _, by simp, by simp⟩
  | @edge ℓ u hℓ hu =>
    refine ⟨fun o x => (if o = some u then 1 else 0) * ℓ x, fun _ => hℓ.const_mul _, fun v x hv => ?_, by simp⟩
    simp [show v ≠ u from fun e => hv (e ▸ hu)]
  | add _ _ hf hg =>
    obtain ⟨a, affine, zero, sum⟩ := hf
    obtain ⟨b, affine', zero', sum'⟩ := hg
    refine ⟨fun o x => a o x + b o x, fun o => (affine o).add (affine' o), fun u x hu => ?_, fun x => ?_⟩
    · simp only [zero u x hu, zero' u x hu, add_zero]
    · simp only [sum x, sum' x, add_mul, Finset.sum_add_distrib]
      ring

end Next

theorem Program.next (P : Program X c m) (v : P.Node) : Next P.value (P.depth · < P.depth v) (P.value · v) := by
  refine ((Next.source (P.affine v none)).add (.sum Finset.univ (f := fun u x => P.label v (some u) x * P.value x u)
    fun u => ?_)).congr (P.value_eq · v)
  by_cases h : P.depth u < P.depth v
  · exact .edge u (P.affine _ _) h
  · exact (Next.source (.const 0)).congr fun x => by rw [P.acyclic v u x (not_lt.1 h), zero_mul]

namespace HasProgram

/-- Functions form a program if each can be computed from those of smaller depth. -/
theorem of_values [Fintype V] (value : X → V → F2) (depth : V → ℕ)
    (next : ∀ v, Next value (depth · < depth v) (value · v)) (depth_lt : ∀ v, depth v < c)
    (sparse : ∀ x, hammingNorm (value x) ≤ c) (card_le : card V ≤ m) : HasProgram value c m := by
  classical
  choose label affine zero sum using fun v => (next v).exists_labels
  exact ⟨⟨V, label, value, depth, affine, fun v u x h => zero v u x (not_lt.2 h), fun x v => sum v x, depth_lt,
    sparse, card_le⟩, (1 : Matrix V V F2), fun x => (one_mulVec (value x)).symm⟩

variable {f g : X → K → F2}

theorem mono (h : HasProgram f c m) (hc : c ≤ c') (hm : m ≤ m') : HasProgram f c' m' :=
  let ⟨P, out, e⟩ := h
  ⟨⟨P.Node, P.label, P.value, P.depth, P.affine, P.acyclic, P.value_eq, fun v => (P.depth_lt v).trans_le hc,
    fun x => (P.sparse x).trans hc, P.card_le.trans hm⟩, out, e⟩

theorem congr (h : HasProgram f c m) (e : ∀ x, g x = f x) : HasProgram g c m := funext e ▸ h

/-- Linear maps of the outputs are free. -/
theorem linear (h : HasProgram f c m) (φ : (K → F2) → L → F2) (additive : ∀ u v, φ (u + v) = φ u + φ v) :
    HasProgram (fun x => φ (f x)) c m := by
  obtain ⟨P, out, e⟩ := h
  obtain ⟨M, hM⟩ := exists_matrix_of_additive (φ := fun v => φ (out *ᵥ v)) fun u v => by rw [mulVec_add, additive]
  exact ⟨P, M, fun x => (congrArg φ (e x)).trans (hM _)⟩

/-- Affine maps of the input are free. -/
theorem comp_affine (h : HasProgram f c m) {φ : X' → X} (affine : IsAffine φ) : HasProgram (fun x => f (φ x)) c m :=
  let ⟨P, out, e⟩ := h
  ⟨⟨P.Node, fun v u x => P.label v u (φ x), fun x => P.value (φ x), P.depth, fun v u => (P.affine v u).comp affine,
    fun v u _ => P.acyclic v u _, fun _ => P.value_eq _, P.depth_lt, fun _ => P.sparse _, P.card_le⟩,
    out, fun _ => e _⟩

end HasProgram

end CipherToDecoding

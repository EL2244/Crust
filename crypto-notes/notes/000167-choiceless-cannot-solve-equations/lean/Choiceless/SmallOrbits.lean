import Choiceless.GridFamilies
import Choiceless.Grid
import Choiceless.Model.Renaming
import Choiceless.SmallOrbits.CheckPositions
/-!
# Objects with small orbits

Section 6. The first step is algebraic. An object fixed by two automorphisms is fixed by their commutator, so the
boundaries of most faces fix an object with a small orbit, however deeply it is nested. The other faces are its
*obstacles*. The second step is topological: every cycle in the planes that avoid the obstacles fixes the object.
-/
namespace Choiceless
open Finset
noncomputable section

variable {p m : ℕ} {A : Type} [GridAtoms p m A]

/-- **Definition 6.1.** The faces that move `x`, or the *obstacles* of `x`. -/
def M (x : HF A) : Finset (Face m) := {f | T (f.boundary p) • x ≠ x}

theorem mem_M {x : HF A} {f : Face m} : f ∈ M x ↔ T (f.boundary p) • x ≠ x := by simp [M]

@[simp] theorem M_translate (φ : C₁ p m) (x : HF A) : M (T φ • x) = M x := by
  ext f
  rw [mem_M, mem_M, ← mul_smul, T_central, mul_smul, Ne, smul_left_cancel_iff]

instance [NeZero p] : Finite (H p m) :=
  .of_injective (fun g => (g.a, g.b, g.φ)) fun _ _ h => by simpa [H.ext_iff] using h

/-! ## Few faces move an object with a small orbit -/

/-- **Lemma 6.2.** An object with `n` obstacles has an orbit of size at least `p ^ (n / 2)`. If `p` is not prime, its
least prime factor takes its place. -/
theorem few_faces_move [NeZero p] (x : HF A) : p.minFac ^ (M x).card ≤ (MulAction.orbit (G p m) x).ncard ^ 2 := by
  have cosets (γ : AddChar (C₂ p m) (H p m)) (h : ∀ a, γ a ∈ G p m) :
      (fixing γ x).index ≤ (MulAction.orbit (G p m) x).ncard :=
    (index_fixing γ x).trans_le <|
      Set.ncard_le_ncard (Set.range_subset_iff.2 fun a => ⟨⟨γ a, h a⟩, rfl⟩) (Set.finite_range _)
  -- Take check positions `B` for the `U a` that fix `x`, and then, outside `B`, check positions `B'` for the `V b`.
  obtain ⟨B, -, size, byU⟩ := exists_check_positions (fixing (U (p := p) (m := m)) x) univ
  obtain ⟨B', apart, size', byV⟩ := exists_check_positions (fixing (V (p := p) (m := m)) x) Bᶜ
  have fixed (f : Face m) (hB : f ∉ B) (hB' : f ∉ B') : T (f.boundary p) ∈ MulAction.stabilizer (H p m) x := by
    -- Any other face `f` can be completed to codewords `a` and `b`, which have only `f` in common.
    obtain ⟨a, Ua : U a ∈ MulAction.stabilizer _ x, ha⟩ := byU f (mem_univ f)
    obtain ⟨b, Vb : V b ∈ MulAction.stabilizer _ x, hb⟩ := byV f (mem_compl.2 hB)
    have meet : a * b = Pi.single f 1 := funext fun g => by
      by_cases same : g = f
      · simp [same, ha f hB, hb f hB']
      by_cases h : g ∈ B'
      · simp [same, ha g (mem_compl.1 (apart h))]
      · simp [same, hb g h]
    -- So the commutator of `U a` and `V b`, which fixes `x`, is the translation by the boundary of `f`.
    rw [← boundary₂_single, ← meet, ← commutator_U_V]
    exact mul_mem (mul_mem (mul_mem Ua Vb) (inv_mem Ua)) (inv_mem Vb)
  have inside : M x ⊆ B ∪ B' := fun f moves => by_contra fun out => by
    rw [mem_union, not_or] at out
    exact mem_M.1 moves (fixed f out.1 out.2)
  calc p.minFac ^ (M x).card
      ≤ p.minFac ^ (B.card + B'.card) :=
        Nat.pow_le_pow_right p.minFac_pos ((card_le_card inside).trans (card_union_le _ _))
    _ ≤ _ := by grw [pow_add, sq, size, size', cosets U fun _ => map_zero ∂₁, cosets V fun _ => map_zero ∂₁]

/-- In particular, for every modulus, an object with `n` obstacles has an orbit of size at least `2 ^ (n / 2)`. -/
theorem large_orbit [Fact (1 < p)] (x : HF A) : 2 ^ (M x).card ≤ (MulAction.orbit (G p m) x).ncard ^ 2 :=
  (Nat.pow_le_pow_left (Nat.minFac_prime (Fact.out : 1 < p).ne').two_le _).trans (few_faces_move x)

/-! ## The planes that avoid the obstacles -/

/-- **Definition 6.4.** The planes that touch no face of `B`. The *planes of* an object `x` are `K (M x)`, and the
paper's `K(x, y)` is the union of `K (M x ∪ M y)`. -/
def K (B : Finset (Face m)) : Set (Plane m) := {P | ∀ f ∈ B, ∀ v ∈ f.vertices, v P.1 ≠ P.2}

theorem K_anti {B B' : Finset (Face m)} (sub : B ⊆ B') : K B' ⊆ K B := fun _ h f hf => h f (sub hf)

/-- **Lemma 6.5(a).** A face touches at most two of the `m + 1` planes in each direction, so `m / 2` faces leave one. -/
theorem allDirections_K {B : Finset (Face m)} (few : 2 * B.card ≤ m) : AllDirections (K B) := fun i => by
  have size := card_biUnion_le_card_mul B (fun f => {f.corner i, f.corner i + 1}) 2 fun _ _ => card_le_two
  obtain ⟨t, -, free⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (size.trans_lt (by simp; omega))
  refine ⟨t, fun f hf v hv (e : v i = t) => free (mem_biUnion.2 ⟨f, hf, e ▸ ?_⟩)⟩
  simp only [Face.vertices, mem_insert, mem_singleton] at hv
  by_cases hi : i = f.i
  · rcases hv with rfl | rfl | rfl | rfl <;> simp [shift, hi, f.lt.ne]
  · by_cases hj : i = f.j <;> rcases hv with rfl | rfl | rfl | rfl <;> simp [shift, hi, hj, f.lt.ne']

/-- **Lemma 6.5(b).** An object with at most `m / 2` obstacles is fixed by every cycle in its planes, because the cycle
can be filled in without leaving them. -/
theorem cycle_fixes [NeZero p] {x : HF A} (few : 2 * (M x).card ≤ m) {ζ : C₁ p m} (inside : ζ ∈ chainsIn p (K (M x)))
    (cycle : ∂₁ ζ = 0) : T ζ • x = x := by
  refine (Submodule.span_le (p := (fixing (T (p := p) (m := m)) x).toZModSubmodule p)).2 ?_
    (cycle_is_boundary (allDirections_K few) inside cycle)
  rintro _ ⟨f, ⟨P, avoids, contains⟩, rfl⟩
  have corner : f.corner ∈ f.vertices := mem_insert_self _ _
  exact by_contra fun moves => avoids f (mem_M.2 moves) _ corner (contains _ corner)

variable [Fact (1 < p)] {a : A}

/-- The planes of an atom avoid every edge that contains its cell, because a face at that edge moves the atom. -/
private theorem K_avoids_edge {e : Edge m} (he : cell a ⊆ e.vertices) {σ : Finset (Vertex m)}
    (inside : LiesIn σ (K (M (.atom a)))) {v : Vertex m} (hσ : v ∈ σ) : v ∉ e.vertices := fun hv => by
  obtain ⟨f, sub, nonzero⟩ := e.exists_face p
  obtain ⟨P, avoids, contains⟩ := inside
  refine avoids f (mem_M.2 fun fixed => nonzero ?_) v (sub hv) (contains v hσ)
  exact (GridAtoms.translation_fixes _ a).1 (by simpa using fixed) e he

/-- **Lemma 6.5(c).** The planes of an atom are disjoint from its cell, -/
theorem K_avoids_cell {v : Vertex m} (inside : LiesIn {v} (K (M (.atom a)))) : v ∉ cell a := fun hv =>
  let ⟨_, he⟩ := GridAtoms.exists_edge a
  K_avoids_edge he inside (mem_singleton_self v) (he hv)

/-- and every chain in them fixes the atom. -/
theorem chain_fixes_atom {π : C₁ p m} (inside : π ∈ chainsIn p (K (M (.atom a)))) : T π • a = a :=
  (GridAtoms.translation_fixes π a).2 fun e he =>
    have tail : e.tail ∈ e.vertices := mem_insert_self _ _
    inside e fun h => K_avoids_edge he h tail tail

end
end Choiceless

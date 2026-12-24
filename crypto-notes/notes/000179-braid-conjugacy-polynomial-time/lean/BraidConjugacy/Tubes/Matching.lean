import BraidConjugacy.Tubes.Assemble
import BraidConjugacy.Tubes.Auction

/-!
# Matching the tubes in the flexible case

When the tuples are rotations outside the tubes, any equivariant bijection of the tubes can be realized. To find one
that respects the contents we match the orbits of tubes of one tuple with those of the other. This is case (iii) of
Section 18.4 of the paper.
-/

noncomputable section

namespace BraidConjugacy.Problem

open Finset Complexity

variable {I : Problem} {T T' : Frame} {A B C : Finset ℕ} {k k' : Finset ℕ × Finset ℕ} {R : TubePairs} {φ : Braid}

/-- Where the tube `B` has to go if the tube `k.1` of its orbit goes to `k.2`. -/
def follow (I : Problem) (k : Finset ℕ × Finset ℕ) (B : Finset ℕ) : Finset ℕ := braid (I.path k.1 B).2 • k.2

/-- The representative `k.1` may go to `k.2`: its orbit then follows it equivariantly, to distinct tubes of `T'`. -/
structure MayMatch (I : Problem) (T T' : Frame) (k : Finset ℕ × Finset ℕ) : Prop where
  tube : k.1 ∈ T.tubes
  represents : I.representative k.1 = k.1
  card_eq : #k.2 = #k.1
  start : I.follow k k.1 = k.2
  mem : ∀ B ∈ I.orbit k.1, I.follow k B ∈ T'.tubes
  equivariant : ∀ f ∈ I.2, ∀ B ∈ I.orbit k.1, I.follow k (braid f.1 • B) = braid f.2 • I.follow k B
  injective : ∀ B ∈ I.orbit k.1, ∀ C ∈ I.orbit k.1, I.follow k B = I.follow k C → B = C

/-- The edge from a representative to an orbit of the second tuple. -/
def edge (I : Problem) (k : Finset ℕ × Finset ℕ) : Finset ℕ × Finset (Finset ℕ) :=
  (k.1, (I.orbit k.1).image (I.follow k))

open Classical in
/-- The bipartite graph that joins two orbits if a pair from `R` does. -/
def edges (I : Problem) (T T' : Frame) (R : TubePairs) : List (Finset ℕ × Finset (Finset ℕ)) :=
  (R.filter (I.MayMatch T T' ·)).map I.edge

open Classical in
/-- The pairs of `R` that give the edges of a matching of the orbits. -/
def matchedPairs (I : Problem) (T T' : Frame) (R : TubePairs) : TubePairs :=
  R.filter fun k => I.MayMatch T T' k ∧ I.edge k ∈ Auction.matching (I.edges T T' R)

/-- The matched pair for the orbit of the tube `B`. -/
def pairFor (I : Problem) (T T' : Frame) (R : TubePairs) (B : Finset ℕ) : Finset ℕ × Finset ℕ :=
  ((I.matchedPairs T T' R).find? (·.1 = I.representative B)).getD (∅, ∅)

/-- The tube of `T'` that is matched with the tube `B` of `T`. -/
def partner (I : Problem) (T T' : Frame) (R : TubePairs) (B : Finset ℕ) : Finset ℕ := I.follow (I.pairFor T T' R B) B

theorem mem_edges {e : Finset ℕ × Finset (Finset ℕ)} :
    e ∈ I.edges T T' R ↔ ∃ k, (k ∈ R ∧ I.MayMatch T T' k) ∧ I.edge k = e := by
  simp only [edges, List.mem_map, List.mem_filter, decide_eq_true_eq]

theorem mem_matchedPairs :
    k ∈ I.matchedPairs T T' R ↔ k ∈ R ∧ I.MayMatch T T' k ∧ I.edge k ∈ Auction.matching (I.edges T T' R) := by
  simp only [matchedPairs, List.mem_filter, decide_eq_true_eq]

/-! ## A conjugator shows that the orbits can be matched -/

theorem HasTubes.permutes (h : I.HasTubes T T') : I.Permutes T := ⟨h.valid, h.preserved⟩

theorem HasTubes.card_tubes_le (h : I.HasTubes T T') (hφ : I.Conjugator φ) : #T'.tubes ≤ #T.tubes := by
  refine (card_le_card fun A' hA' => ?_).trans (card_image_le (f := (φ • ·)))
  obtain ⟨i, hi⟩ := Frame.tube_nonempty hA'
  obtain ⟨A, hA, mem⟩ :=
    h.valid.exists_tube (perm_mem_interval (inv_mem hφ.mem) i.zero_le (h.valid'.lt_of_mem_tube hA' hi)).2
  exact mem_image.2 ⟨A, hA, Frame.tube_eq (h.canonical φ hφ A hA) hA' (mem_smul_strands.2 mem) hi⟩

theorem Conjugator.follow_eq (hφ : I.Conjugator φ) (hB : B ∈ I.orbit A) : I.follow (A, φ • A) B = φ • B := by
  conv_rhs => rw [← path_smul hB, ← mul_smul]
  exact (mul_smul ..).symm.trans (congrArg (· • A) (hφ.pair (path_mem I A B)).symm)

theorem Conjugator.mayMatch (hφ : I.Conjugator φ) (h : I.HasTubes T T') (hA : A ∈ T.tubes)
    (rep : I.representative A = A) : I.MayMatch T T' (A, φ • A) where
  tube := hA
  represents := rep
  card_eq := card_smul_strands φ A
  start := hφ.follow_eq (self_mem_orbit I A)
  mem B hB := by rw [hφ.follow_eq hB]; exact h.canonical φ hφ B (h.permutes.orbit_subset hA hB)
  equivariant f hf B hB := by
    rw [hφ.follow_eq hB, hφ.follow_eq ((h.permutes.smul_mem_orbit hA (braid_mem hf)).2 hB), ← mul_smul, hφ.conj f hf,
      mul_smul]
  injective B hB C hC := by rw [hφ.follow_eq hB, hφ.follow_eq hC]; exact smul_left_cancel φ

/-- The graph has a matching of all the representatives, so the auction finds one. -/
theorem exists_matchedPair (h : I.HasTubes T T') (hφ : I.Conjugator φ) (good : ∀ A ∈ T.tubes, (A, φ • A) ∈ R)
    (hB : B ∈ T.tubes) : ∃ k ∈ I.matchedPairs T T' R, k.1 = I.representative B := by
  have hp := h.permutes
  have mem {A} (hA : A ∈ T.tubes) (rep : I.representative A = A) : I.edge (A, φ • A) ∈ I.edges T T' R :=
    mem_edges.2 ⟨_, ⟨good A hA, hφ.mayMatch h hA rep⟩, rfl⟩
  have joined : ∀ e ∈ I.edges T T' R, (e.1, (I.edge (e.1, φ • e.1)).2) ∈ I.edges T T' R := fun e he => by
    obtain ⟨k, ⟨-, may⟩, rfl⟩ := mem_edges.1 he
    exact mem may.tube may.represents
  have distinct : ∀ e ∈ I.edges T T' R, ∀ e' ∈ I.edges T T' R,
      (I.edge (e.1, φ • e.1)).2 = (I.edge (e'.1, φ • e'.1)).2 → e.1 = e'.1 := fun e he e' he' eq => by
    obtain ⟨k, ⟨-, may⟩, rfl⟩ := mem_edges.1 he
    obtain ⟨k', ⟨-, may'⟩, rfl⟩ := mem_edges.1 he'
    simp only [edge] at eq ⊢
    obtain ⟨C, hC, e⟩ := mem_image.1 (eq ▸ mem_image_of_mem _ (self_mem_orbit I k.1))
    rw [hφ.follow_eq hC, hφ.follow_eq (self_mem_orbit _ _), smul_left_cancel_iff] at e
    rw [← may.represents, ← e, hp.representative_eq may'.tube hC, may'.represents]
  obtain ⟨e, he, eq⟩ := Auction.exists_mem_matching (m := fun A => (I.edge (A, φ • A)).2) joined distinct
    (mem (hp.representative_mem_tubes hB) (hp.representative_eq hB (representative_mem I B)))
  obtain ⟨k, ⟨hk, may⟩, rfl⟩ := mem_edges.1 (Auction.mem_of_mem_matching he)
  exact ⟨k, mem_matchedPairs.2 ⟨hk, may, he⟩, eq⟩

theorem pairFor_spec (h : I.HasTubes T T') (hφ : I.Conjugator φ) (good : ∀ A ∈ T.tubes, (A, φ • A) ∈ R)
    (hB : B ∈ T.tubes) : I.pairFor T T' R B ∈ I.matchedPairs T T' R ∧ (I.pairFor T T' R B).1 = I.representative B := by
  obtain ⟨k, hk, e⟩ := exists_matchedPair h hφ good hB
  rw [pairFor]
  generalize I.matchedPairs T T' R = l, I.representative B = A at hk e ⊢
  generalize found : List.find? _ _ = o
  cases o
  · exact (List.find?_eq_none.1 found k hk (decide_eq_true e)).elim
  · exact ⟨List.mem_of_find?_eq_some found, of_decide_eq_true (List.find?_some found :)⟩

/-! ## A matching of the orbits gives a matching of the tubes -/

theorem MayMatch.follow_smul (h : I.MayMatch T T' k) (hp : I.Permutes T) {γ : Braid × Braid} (hγ : γ ∈ I.pairs)
    (hB : B ∈ I.orbit k.1) : I.follow k (γ.1 • B) = γ.2 • I.follow k B :=
  equivariant_pairs (fun _ hβ _ => (hp.smul_mem_orbit h.tube hβ).2) h.equivariant hγ B hB

/-- Two edges that reach a common tube lead to the same orbit. -/
theorem MayMatch.edge_subset (h : I.MayMatch T T' k) (h' : I.MayMatch T T' k') (hp : I.Permutes T)
    (hB : B ∈ I.orbit k.1) (hC : C ∈ I.orbit k'.1) (e : I.follow k B = I.follow k' C) :
    (I.edge k).2 ⊆ (I.edge k').2 := by
  refine image_subset_iff.2 fun D hD => ?_
  rw [← hp.orbit_eq h.tube hB] at hD
  have path := path_mem I B D
  refine mem_image.2 ⟨_, (hp.smul_mem_orbit h'.tube (fst_mem path)).2 hC, ?_⟩
  rw [h'.follow_smul hp path hC, ← e, ← h.follow_smul hp path hB, braids, path_smul hD]

/-- Pick an edge for each orbit of `T`, with distinct ends, and let every tube follow the edge of its orbit. -/
theorem isMatching_follow (hp : I.Permutes T) (count : #T'.tubes ≤ #T.tubes) {pick : Finset ℕ → Finset ℕ × Finset ℕ}
    (may : ∀ B ∈ T.tubes, I.MayMatch T T' (pick B)) (orbit : ∀ B ∈ T.tubes, B ∈ I.orbit (pick B).1)
    (constant : ∀ f ∈ I.2, ∀ B ∈ T.tubes, pick (braid f.1 • B) = pick B)
    (distinct : ∀ B ∈ T.tubes, ∀ C ∈ T.tubes, (I.edge (pick B)).2 = (I.edge (pick C)).2 → pick B = pick C) :
    I.IsMatching T T' fun B => I.follow (pick B) B := by
  have maps : Set.MapsTo (fun B => I.follow (pick B) B) T.tubes T'.tubes := fun B hB => (may B hB).mem B (orbit B hB)
  have inj : Set.InjOn (fun B => I.follow (pick B) B) T.tubes := by
    intro B hB C hC (e : I.follow (pick B) B = I.follow (pick C) C)
    have same := distinct B hB C hC <| ((may B hB).edge_subset (may C hC) hp (orbit B hB) (orbit C hC) e).antisymm
      ((may C hC).edge_subset (may B hB) hp (orbit C hC) (orbit B hB) e.symm)
    rw [same] at e
    exact (may C hC).injective B (by rw [← same]; exact orbit B hB) C (orbit C hC) e
  have onto := eq_of_subset_of_card_le (image_subset_iff.2 maps) (by rwa [card_image_of_injOn inj])
  refine ⟨⟨maps, inj, fun A' hA' => mem_image.1 (onto.symm ▸ hA')⟩, fun B hB => ?_, fun f hf B hB => ?_⟩
  · rw [follow, card_smul_strands, (may B hB).card_eq, ← card_smul_strands _ (pick B).1, path_smul (orbit B hB)]
  · rw [constant f hf B hB, (may B hB).equivariant f hf B (orbit B hB)]

/-- **If the tuples are conjugate, the partners form a matching of the tubes that respects their contents.** -/
theorem partner_spec (h : I.HasTubes T T') (hφ : I.Conjugator φ) (good : ∀ A ∈ T.tubes, (A, φ • A) ∈ R) :
    I.IsMatching T T' (I.partner T T' R) ∧
      ∀ B ∈ T.tubes, (I.representative B, I.partner T T' R (I.representative B)) ∈ R := by
  have hp := h.permutes
  have matched {B} (hB : B ∈ T.tubes) := mem_matchedPairs.1 (pairFor_spec h hφ good hB).1
  have first {B} (hB : B ∈ T.tubes) := (pairFor_spec h hφ good hB).2
  have same {B C} (e : I.representative B = I.representative C) : I.pairFor T T' R B = I.pairFor T T' R C := by
    rw [pairFor, pairFor, e]
  unfold partner
  generalize I.pairFor T T' R = pick, I.edges T T' R = E at matched first same ⊢
  refine ⟨isMatching_follow hp (h.card_tubes_le hφ) (fun B hB => (matched hB).2.1) (fun B hB => ?_)
    (fun f hf B hB => same (hp.representative_smul hB (braid_mem hf))) fun B hB C hC e => same ?_, fun B hB => ?_⟩
  · rw [first hB]
    exact hp.mem_orbit_representative hB
  · rw [← first hB, ← first hC]
    exact (Prod.mk.inj (Auction.eq_of_mem_matching (matched hB).2.2 (matched hC).2.2 e)).1
  · rw [same (hp.representative_eq hB (representative_mem I B)), ← first hB, (matched hB).2.1.start]
    exact (matched hB).1

end BraidConjugacy.Problem

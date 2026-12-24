import BraidConjugacy.Tubes.Contents

/-!
# Assembling a conjugator

A braid that conjugates the tuples outside the tubes, and takes one tube of each orbit to a tube with conjugate
contents, can be corrected inside the tubes to a true conjugator. This is González-Meneses's criterion, Lemma 18.6 of
the paper. As we work with braids throughout, and never modulo the full twist, exponent sums are not needed.

The braid outside has the form `ψ * g ^ t`, where `t` may be exponentially large, so the result is a product of powers.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset Complexity

variable {I : Problem} {T : Frame} {A : Finset ℕ} {γ : Braid × Braid} {φ ψ g : Braid} {n : ℕ}

/-! ## Conjugating outside the tubes -/

namespace Problem

theorem ConjugatesOutside.mul (hψ : I.ConjugatesOutside T ψ) (mem : g ∈ T.preserving I.1) (hg : I.CommutesOutside T g) :
    I.ConjugatesOutside T (ψ * g) := fun f hf => by
  simpa [mul_assoc] using mul_mem (((Frame.MapsTubes.inv mem).conj_mem _).2 (hψ f hf)) (hg f hf)

theorem ConjugatesOutside.mul_pow (hψ : I.ConjugatesOutside T ψ) (mem : g ∈ T.preserving I.1)
    (hg : I.CommutesOutside T g) (t : ℕ) : I.ConjugatesOutside T (ψ * g ^ t) := by
  induction t with
  | zero => simpa
  | succ t ih => rw [pow_succ, ← mul_assoc]; exact ih.mul mem hg

/-- What a braid does inside the tubes has no bearing on whether it conjugates outside them. -/
theorem ConjugatesOutside.congr (hψ : I.ConjugatesOutside T ψ) (h : I.Permutes T) (same : ψ⁻¹ * φ ∈ T.inside I.1) :
    I.ConjugatesOutside T φ := by
  simpa using hψ.mul (Frame.inside_le_preserving same) fun f hf => by
    simpa [mul_assoc] using mul_mem (inv_mem same) (((Frame.MapsTubes.inv (h.preserved f hf)).conj_mem _).2 same)

/-- A map of tubes that respects the members of the tuples respects all their products. -/
theorem equivariant_pairs {S : Finset (Finset ℕ)} {ω : Finset ℕ → Finset ℕ} (closed : ∀ β ∈ I.group, ∀ A ∈ S, β • A ∈ S)
    (h : ∀ f ∈ I.2, ∀ A ∈ S, ω (braid f.1 • A) = braid f.2 • ω A) (hγ : γ ∈ I.pairs) :
    ∀ A ∈ S, ω (γ.1 • A) = γ.2 • ω A := by
  induction hγ using Subgroup.closure_induction with
  | mem _ hf => obtain ⟨f, hf, rfl⟩ := hf; exact h f hf
  | one => simp
  | mul _ _ _ hδ a b => exact fun A hA => by simp [mul_smul, a _ (closed _ (fst_mem hδ) A hA), b A hA]
  | inv _ hγ a =>
    exact fun A hA => eq_inv_smul_iff.2 (by simpa using (a _ (closed _ (inv_mem (fst_mem hγ)) A hA)).symm)

theorem ConjugatesOutside.smul (hψ : I.ConjugatesOutside T ψ) (h : I.Permutes T) (hγ : γ ∈ I.pairs) (hA : A ∈ T.tubes) :
    ψ • γ.1 • A = γ.2 • ψ • A :=
  equivariant_pairs (ω := (ψ • ·)) (fun _ hβ _ => h.smul_mem hβ) (fun f hf A hA => by
    have := Frame.smul_tube (hψ f hf) hA
    rwa [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul] at this) hγ A hA

/-- A tube and its image have the same stabilizer. -/
theorem ConjugatesOutside.returns_iff (hψ : I.ConjugatesOutside T ψ) (h : I.Permutes T) (hγ : γ ∈ I.pairs)
    (hA : A ∈ T.tubes) : γ.2 • ψ • A = ψ • A ↔ γ.1 • A = A := by
  rw [← hψ.smul h hγ hA, smul_left_cancel_iff]

/-- **The criterion.** Inside each tube, use the conjugator of its representative, moved along the path between them. -/
theorem ConjugatesOutside.conjugator (hφ : I.ConjugatesOutside T φ) (h : I.Permutes T) (mem : φ ∈ Br 0 I.1)
    (β : Finset ℕ → Braid) (inner : ∀ B ∈ T.tubes, ∀ A, A = I.representative B →
      (I.contents A (φ • A)).Conjugator (β A) ∧ delete B φ = moveConjugator A (φ • A) (β A) (braids (I.path A B))) :
    I.Conjugator φ := by
  refine ⟨mem, fun f hf => (h.valid.eq_of_delete_eq (hφ f hf) fun B hB => ?_).symm⟩
  obtain ⟨conj, here⟩ := inner B hB _ rfl
  obtain ⟨-, there⟩ := inner _ (h.smul_mem (braid_mem hf) hB) _ (h.representative_smul hB (braid_mem hf)).symm
  have hA := h.representative_mem_tubes hB
  have orbit := h.mem_orbit_representative hB
  generalize I.representative B = A at *
  have trip := ((h.conjugator_contents_iff hA fun γ hγ => (hφ.returns_iff h hγ hA).2).1 conj).2 _ (roundTrip_mem hf)
    (h.roundTrip_smul hA orbit hf)
  rw [← moveConjugator_mul trip, braids_roundTrip, mul_assoc, mul_inv_cancel_left] at there
  have image := hφ.smul h (path_mem I A B) hA
  simp only [braids, path_smul orbit] at image
  simp [delete_mul, here, there, moveConjugator, braids, path_smul orbit, image, mul_assoc]

end Problem

/-! ## Products of powers -/

/-- A product of powers of words, with the exponents in binary. -/
abbrev PowerWord : Type := List (Word × Binary ℕ)

/-- The word that a product of powers stands for. -/
def expand (p : PowerWord) : Word := p.flatMap fun f => powWord f.1 f.2.val

/-- A power, moved `k` strands to the right. -/
def shiftPower (k : ℕ) (f : Word × Binary ℕ) : Word × Binary ℕ := (shiftWord k f.1, f.2)

theorem expand_shift (k : ℕ) (p : PowerWord) : expand (p.map (shiftPower k)) = shiftWord k (expand p) := by
  simp [expand, shiftPower, shiftWord, powWord, List.flatMap_map, List.map_flatMap]

/-- The number of times that `g` must be repeated to return the tube `A` to its place. -/
def period (n : ℕ) (g : Word) (A : Finset ℕ) : ℕ :=
  ((List.range n).find? fun k => braid (powWord g (k + 1)) • A = A).getD 0 + 1

theorem Frame.Valid.card_tubes_le (hT : T.Valid n) : #T.tubes ≤ n :=
  (card_eq_sum_ones _).trans_le ((sum_le_sum fun _ h => (Frame.tube_nonempty h).card_pos).trans hT.sum_card_tubes.le)

/-- The search for the period succeeds, since two of the first `n + 1` images of a tube coincide. -/
theorem pow_mod_period_smul (hT : T.Valid n) {g : Word} (hg : braid g ∈ T.preserving n) (hA : A ∈ T.tubes) (t : ℕ) :
    braid g ^ (t % period n g A) • A = braid g ^ t • A := by
  have back : braid g ^ period n g A • A = A := by
    rw [period]
    generalize found : List.find? _ _ = o
    obtain _ | k := o
    swap
    · simpa using List.find?_some found
    obtain ⟨i, hi, j, hj, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range (n + 1)) (t := T.tubes)
      (f := fun k => braid g ^ k • A) (by simpa [Nat.lt_succ_iff] using hT.card_tubes_le)
      fun k _ => Frame.MapsTubes.smul_mem_tubes (pow_mem hg k) hT hT hA
    wlog lt : i < j generalizing i j
    · exact this j hj i hi ne.symm e.symm (by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
    rw [Nat.add_assoc, pow_add, mul_smul, smul_left_cancel_iff] at e
    exact (List.find?_eq_none.1 found k (by simp at hj ⊢; omega) (by simpa using e.symm)).elim
  simpa only [smul_iterate] using (MulAction.isPeriodicPt_smul_iff.2 back).iterate_mod_apply t

/-- A list of pairs of tubes, those whose contents have been found to be conjugate. -/
abbrev TubePairs : Type := List (Finset ℕ × Finset ℕ)

/-- A choice `(ψ, g, t)` of the braid `ψ * g ^ t` outside the tubes. -/
abbrev Choice : Type := Word × Word × Binary ℕ

/-- The braid that has been chosen. -/
def Choice.value (c : Choice) : Braid := braid c.1 * braid c.2.1 ^ c.2.2.val

/-- The number of steps by which `g ^ t` turns the cycle of the tube `A`. -/
def Choice.steps (n : ℕ) (c : Choice) (A : Finset ℕ) : ℕ := c.2.2.val % period n c.2.1 A

/-- The image of a tube under the chosen braid, found without writing out the power. -/
def Choice.target (n : ℕ) (c : Choice) (A : Finset ℕ) : Finset ℕ := braid (c.1 ++ powWord c.2.1 (c.steps n A)) • A

/-- The conditions, independent of `t`, under which `ψ * g ^ t` conjugates the tuples outside the tubes. -/
structure Problem.Admissible (I : Problem) (T : Frame) (ψ g : Word) : Prop where
  onStrands : OnStrands 0 I.1 ψ
  conjugates : I.ConjugatesOutside T (braid ψ)
  onStrands' : OnStrands 0 I.1 g
  preserves : braid g ∈ T.preserving I.1
  commutes : I.CommutesOutside T (braid g)

theorem Problem.Admissible.target_eq {c : Choice} (hc : I.Admissible T c.1 c.2.1) (hT : T.Valid I.1)
    (hA : A ∈ T.tubes) : c.target I.1 A = c.value • A := by
  simp [Choice.target, Choice.steps, Choice.value, mul_smul, pow_mod_period_smul hT hc.preserves hA]

/-! ## The conjugator -/

/-- Hollowing out `ψ` and `g` leaves `ψ * g ^ t` as it is outside the tubes, and makes it trivial inside them. So the
interior braids of the long power never have to be computed. -/
theorem Frame.Valid.hollow_mul_pow (hT : T.Valid n) (ψ : Word) {g : Word} (hg : braid g ∈ T.preserving n) (t : ℕ) :
    (braid ψ * braid g ^ t)⁻¹ * (braid (T.hollow ψ) * braid (T.hollow g) ^ t) ∈ T.inside n ∧
      ∀ B ∈ T.tubes, delete B (braid (T.hollow ψ) * braid (T.hollow g) ^ t) = 1 := by
  induction t with
  | zero => simpa using ⟨hT.inv_mul_hollow _, fun _ => hT.delete_hollow _⟩
  | succ t ih =>
    have mem : braid (T.hollow g) ∈ T.preserving n := by
      simpa using mul_mem hg (Frame.inside_le_preserving (hT.inv_mul_hollow g))
    refine ⟨?_, fun B hB => ?_⟩
    · simpa [pow_succ, mul_assoc] using mul_mem (((Frame.MapsTubes.inv hg).conj_mem _).2 ih.1) (hT.inv_mul_hollow g)
    · rw [pow_succ, ← mul_assoc, delete_mul, ih.2 _ (Frame.MapsTubes.smul_mem_tubes mem hT hT hB),
        hT.delete_hollow _ hB, one_mul]

namespace Problem

/-- The pair of tubes whose contents are compared on behalf of the tube `B`. -/
def comparedFor (I : Problem) (c : Choice) (B : Finset ℕ) : Finset ℕ × Finset ℕ :=
  (I.representative B, c.target I.1 (I.representative B))

/-- The words that come before and after the conjugator of the contents, for the tube of the block `b`. -/
def wrapping (I : Problem) (T : Frame) (c : Choice) (b : ℕ × ℕ) : Word × Word :=
  let B := braid T.1 • Ico b.1 b.2
  let A := I.comparedFor c B
  let χ := deleteWord (Ico b.1 b.2) T.1
  (T.1 ++ shiftWord b.1 (invRev χ ++ deleteWord A.2 (I.path A.1 B).2),
    shiftWord b.1 (invRev (deleteWord A.1 (I.path A.1 B).1) ++ χ) ++ invRev T.1)

/-- The conjugator that is made from the choice `c` outside the tubes and the conjugators `inner` of their contents. -/
def assemble (I : Problem) (T : Frame) (c : Choice) (inner : Finset ℕ × Finset ℕ → PowerWord) : PowerWord :=
  (T.hollow c.1, ⟨1⟩) :: (T.hollow c.2.1, c.2.2) :: (sorted (blocks T.2)).flatMap fun b =>
    [((I.wrapping T c b).1, ⟨1⟩)] ++ (inner (I.comparedFor c (braid T.1 • Ico b.1 b.2))).map (shiftPower b.1) ++
      [((I.wrapping T c b).2, ⟨1⟩)]

theorem expand_assemble (c : Choice) (inner : Finset ℕ × Finset ℕ → PowerWord) :
    expand (I.assemble T c inner) = T.hollow c.1 ++ powWord (T.hollow c.2.1) c.2.2.val ++ T.implant fun B =>
      deleteWord (I.comparedFor c B).2 (I.path (I.representative B) B).2 ++ expand (inner (I.comparedFor c B)) ++
        invRev (deleteWord (I.representative B) (I.path (I.representative B) B).1) := by
  have shift := expand_shift
  have once (w : Word) : powWord w 1 = w := by simp [powWord]
  simp only [expand] at shift
  simp only [expand, assemble, List.flatMap_cons, List.flatMap_assoc, List.flatMap_append, shift, once]
  simp [Frame.implant, Frame.implantOne, wrapping, shiftWord, comparedFor]

/-- **The assembled word is a conjugator**, if the words inside the tubes are. -/
theorem assemble_correct (h : I.Permutes T) {c : Choice} (hc : I.Admissible T c.1 c.2.1)
    {inner : Finset ℕ × Finset ℕ → PowerWord} (solved : ∀ B ∈ T.tubes, ∀ k, k = I.comparedFor c B →
      OnStrands 0 #k.1 (expand (inner k)) ∧ (I.contents k.1 k.2).Conjugator (braid (expand (inner k)))) :
    OnStrands 0 I.1 (expand (I.assemble T c inner)) ∧ I.Conjugator (braid (expand (I.assemble T c inner))) := by
  have hT := h.valid
  rw [expand_assemble]
  generalize hW : (fun B => _ ++ _ ++ _ : Finset ℕ → Word) = W
  have fits (B) (hB : B ∈ T.tubes) : OnStrands 0 #B (W B) := by
    rw [← hW, ← h.card_representative hB]
    exact onStrands_append.2 ⟨onStrands_append.2 ⟨(onStrands_deleteWord _ _).mono le_rfl (card_smul_strands ..).le,
      (solved B hB _ rfl).1⟩, onStrands_invRev.2 (onStrands_deleteWord _ _)⟩
  have on := onStrands_append.2 ⟨onStrands_append.2 ⟨hT.onStrands_hollow hc.onStrands,
    (hT.onStrands_hollow hc.onStrands').powWord c.2.2.val⟩, hT.onStrands_implant fits⟩
  -- Outside the tubes the word is the chosen braid.
  have hollow := hT.hollow_mul_pow c.1 hc.preserves
  have inside := hT.implant_mem_inside fits
  have same : c.value⁻¹ * braid (T.hollow c.1 ++ powWord (T.hollow c.2.1) c.2.2.val ++ T.implant W) ∈ T.inside I.1 := by
    simpa [Choice.value, mul_assoc] using mul_mem (hollow c.2.2.val).1 inside
  refine ⟨on, ((hc.conjugates.mul_pow hc.preserves hc.commutes _).congr h same).conjugator h on.mem
    (fun A => braid (expand (inner (A, c.target I.1 A)))) ?_⟩
  -- Inside the tube `B` it is `W B`, which is what the criterion asks for.
  rintro B hB _ rfl
  have hA := h.representative_mem_tubes hB
  have target := Frame.smul_tube same hA
  rw [mul_smul, inv_smul_eq_iff, ← hc.target_eq hT hA] at target
  rw [target, braid_append, delete_mul, Frame.smul_tube inside hB, hT.delete_implant fits hB, braid_append,
    braid_powWord, (hollow _).2 B hB, ← hW]
  exact ⟨(solved B hB _ rfl).2, by simp [moveConjugator, braids, comparedFor, mul_assoc]⟩

end Problem

end BraidConjugacy

import ShiftConjugacy.EdgeShifts
/-!
# Conjugacy is topological conjugacy

Both kinds of shift in `Definitions` are compact subshifts in Mathlib's sense. Between such subshifts, the sliding block
codes are the continuous maps that commute with the shift map. This is the theorem of Curtis, Hedlund and Lyndon. The
other proofs do not use it.
-/
namespace ShiftConjugacy
open Filter Topology SymbolicDynamics.FullShift
variable {α β ι : Type}

/-! ## Commuting with the shift map -/

section
variable {X : Set (ℤ → α)} {Y : Set (ℤ → β)} {h : X → Y}

def CommutesWithShift (h : X → Y) : Prop := ∀ x y : X, y.1 = shift 1 x.1 → (h y).1 = shift 1 (h x).1

theorem IsBlockCode.commutesWithShift : IsBlockCode h → CommutesWithShift h :=
  fun ⟨_, rule⟩ x y shifted => funext fun i => rule y x i (1 + i) fun d _ => by simp [shifted, add_assoc]

variable [TopologicalSpace α] [TopologicalSpace β]

@[fun_prop] theorem continuous_symbol (i : ℤ) : Continuous fun x : X => x.1 i :=
  (continuous_apply i).comp continuous_subtype_val

theorem IsBlockCode.continuous [DiscreteTopology α] (code : IsBlockCode h) : Continuous h := by
  obtain ⟨w, rule⟩ := code
  refine continuous_induced_rng.2 (continuous_pi fun i => IsLocallyConstant.continuous ?_)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have near (d : ℤ) : ∀ᶠ y in 𝓝 x, y.1 (i + d) = x.1 (i + d) :=
    ((IsLocallyConstant.iff_continuous _).2 (continuous_symbol _)).eventually_eq x
  filter_upwards [(Finset.Icc (-w : ℤ) w).eventually_all.2 fun d _ => near d] with y same
  exact rule y x i i fun d hd => same d (Finset.mem_Icc.2 (abs_le.1 hd))

end

/-! ## Compact subshifts -/

section
variable [TopologicalSpace α] [TopologicalSpace β] {X : Subshift α ℤ} {Y : Subshift β ℤ} {h : X.carrier → Y.carrier}

/-- The rule at position 0 gives the rule at every position. -/
theorem CommutesWithShift.apply_eq (commutes : CommutesWithShift h) (x : X.carrier) (i : ℤ) :
    (h x).1 i = (h ⟨shift i x.1, X.mapsTo i x.2⟩).1 0 := by
  have constant : Function.Periodic (fun a => (h ⟨shift a x.1, X.mapsTo a x.2⟩).1 (i - a)) 1 := fun a => by
    dsimp only
    rw [commutes ⟨shift a x.1, X.mapsTo a x.2⟩ ⟨shift (a + 1) x.1, _⟩ (shift_add ..), shift_apply]
    ring_nf
  simpa using (constant.int_mul_eq i).symm

variable [DiscreteTopology α] [DiscreteTopology β]

/-- The pairs of points on which a window of width `w` gives the right answer form an open set. By compactness, one of
these sets holds all pairs. -/
theorem CommutesWithShift.isBlockCode [CompactSpace X.carrier] (commutes : CommutesWithShift h)
    (continuous : Continuous h) : IsBlockCode h := by
  let U (w : ℕ) : Set (X.carrier × X.carrier) :=
    {p | (h p.1).1 0 = (h p.2).1 0} ∪ ⋃ (d : ℤ) (_ : |d| ≤ w), {p | p.1.1 d ≠ p.2.1 d}
  have isOpen (w) : IsOpen (U w) :=
    ((isOpen_discrete {q : β × β | q.1 = q.2}).preimage (f := fun p : _ × _ => ((h p.1).1 0, (h p.2).1 0))
      (((continuous_symbol 0).comp continuous).prodMap ((continuous_symbol 0).comp continuous))).union
      (isOpen_biUnion fun d _ => isOpen_ne_fun (continuous_symbol d).fst' (continuous_symbol d).snd')
  have mono : Monotone U := fun v w le =>
    Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left fun d (hd : |d| ≤ v) => hd.trans (Nat.cast_le.2 le))
  have cover : Set.univ ⊆ ⋃ w, U w := fun ⟨x, y⟩ _ => Set.mem_iUnion.2 <| by
    obtain rfl | ne := eq_or_ne x y
    · exact ⟨0, .inl rfl⟩
    · obtain ⟨d, differ⟩ := Function.ne_iff.1 (Subtype.val_injective.ne ne)
      exact ⟨d.natAbs, .inr (Set.mem_iUnion₂.2 ⟨d, by simp, differ⟩)⟩
  obtain ⟨w, all⟩ := isCompact_univ.elim_directed_cover U isOpen cover mono.directed_le
  refine ⟨w, fun x y i j same => ?_⟩
  rw [commutes.apply_eq x, commutes.apply_eq y]
  refine (all (Set.mem_univ (⟨_, X.mapsTo i x.2⟩, ⟨_, X.mapsTo j y.2⟩))).resolve_right fun differ => ?_
  obtain ⟨d, hd, ne⟩ := Set.mem_iUnion₂.1 differ
  exact ne (same d hd)

/-- **The theorem of Curtis, Hedlund and Lyndon.** -/
theorem isConjugacy_iff_isHomeomorph (compact : IsCompact X.carrier) (h : X.carrier ≃ Y.carrier) :
    IsConjugacy h ↔ IsHomeomorph h ∧ CommutesWithShift h := by
  refine ⟨fun c => ⟨h.isHomeomorph_iff.2 ⟨c.1.continuous, c.2.continuous⟩, c.1.commutesWithShift⟩, ?_⟩
  rintro ⟨homeomorph, commutes⟩
  have := isCompact_iff_compactSpace.1 compact
  have := homeomorph.homeomorph.compactSpace
  have back : CommutesWithShift h.symm := fun x y shifted => by
    have := commutes (h.symm x) ⟨_, X.mapsTo 1 (h.symm x).2⟩ rfl
    rw [h.apply_symm_apply, ← shifted] at this
    rw [← Subtype.ext this, h.symm_apply_apply]
  exact ⟨commutes.isBlockCode homeomorph.continuous, back.isBlockCode (h.isHomeomorph_iff.1 homeomorph).2⟩

end

/-! ## The two kinds of shift -/

instance : DiscreteTopology (Edge ι) := ⟨rfl⟩

def edgeSubshift (A : Matrix ι ι ℕ) : Subshift (Edge ι) ℤ where
  carrier := edgeShift A
  isClosed := by
    rw [edgeShift, Set.ofPred_forall]
    exact isClosed_iInter fun s =>
      (isClosed_discrete {e : Edge ι × Edge ι | e.1.num < A e.1.src e.1.tgt ∧ e.1.tgt = e.2.src}).preimage
        (f := fun x : ℤ → Edge ι => (x s, x (s + 1))) (by fun_prop)
  mapsTo a _ mem := shift_mem mem a

/-- An edge shift uses only finitely many edges. -/
theorem isCompact_edgeShift [Fintype ι] (A : Matrix ι ι ℕ) : IsCompact (edgeShift A) :=
  (isCompact_univ_pi fun _ => (Set.finite_range (Arc.toEdge (A := A))).isCompact).of_isClosed_subset
    (edgeSubshift A).isClosed fun x mem i _ => ⟨arcAt ⟨x, mem⟩ i, rfl⟩

/-- Forbidden words define a subshift too. It is compact because its alphabet is finite. -/
def avoidingSubshift (n : ℕ) (words : List (List ℕ)) : Subshift (Fin n) ℤ where
  carrier := avoiding n words
  isClosed := by
    simp only [avoiding, Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_iInter fun i =>
      (isClosed_discrete {u : Fin w.length → Fin n | ¬ ∀ j, (u j).val = w[j]}).preimage
        (f := fun (x : ℤ → Fin n) (j : Fin w.length) => x (i + j)) (by fun_prop)
  mapsTo a x avoids w hw i := by simpa only [shift, add_assoc] using avoids w hw (a + i)

theorem isConjugacy_avoiding_iff {n m : ℕ} {words words' : List (List ℕ)} (h : avoiding n words ≃ avoiding m words') :
    IsConjugacy h ↔ IsHomeomorph h ∧ CommutesWithShift h :=
  isConjugacy_iff_isHomeomorph (Y := avoidingSubshift m words') (avoidingSubshift n words).isClosed.isCompact h

end ShiftConjugacy

import Froberg.GrowthOfQuotients.Defect
/-!
# The layers of a quotient

The glued module is filtered by adding the vertices one at a time, in any order of nondecreasing depth. A quotient `Q`
inherits the filtration. Its first layer `Q.map (entry none)` is a quotient of A. After the vertices in `I`, the layer
of a further vertex `w` is `(beyond Q I).map (entry (some w))`.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {σ V : Type} {v : σ → End F M} {j : ℕ}

/-- The entry at a vertex. -/
abbrev entry (o : Option V) : (Option V → M) →ₗ[F] M := LinearMap.proj o

/-- What is left of `Q` after the layers of the root and of the vertices in `I`. -/
def beyond (Q : Submodule F (Option V → M)) (I : Finset V) : Submodule F (Option V → M) :=
  jointKernel (Q ⊓ LinearMap.ker (entry none)) fun w : {w // w ∈ I} => entry (some w.1)

theorem mem_beyond {Q : Submodule F (Option V → M)} {I : Finset V} {ξ : Option V → M} :
    ξ ∈ beyond Q I ↔ ξ ∈ Q ∧ ξ none = 0 ∧ ∀ w ∈ I, ξ (some w) = 0 :=
  ⟨fun h => ⟨h.1.1, h.1.2, fun w hw => h.2 ⟨w, hw⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun w => h.2.2 w.1 w.2⟩⟩

instance (Q : Submodule F (Option V → M)) [FiniteDimensional F Q] (I : Finset V) : FiniteDimensional F (beyond Q I) :=
  Submodule.finiteDimensional_of_le fun _ h => (mem_beyond.1 h).1

/-! ## The dimensions of the layers add up -/

theorem dim_eq_beyond_add_root (Q : Submodule F (Option V → M)) [FiniteDimensional F Q] :
    dim Q = dim (beyond Q ∅) + dim (Q.map (entry none)) := by
  rw [dim_split Q (entry none)]
  congr 2
  ext
  simp [mem_beyond]

theorem dim_beyond_insert [DecidableEq V] (Q : Submodule F (Option V → M)) [FiniteDimensional F Q] (I : Finset V)
    (w : V) : dim (beyond Q I) = dim (beyond Q (insert w I)) + dim ((beyond Q I).map (entry (some w))) := by
  rw [dim_split (beyond Q I) (entry (some w))]
  congr 2
  ext
  simp only [Submodule.mem_inf, mem_beyond, Finset.forall_mem_insert, LinearMap.mem_ker, LinearMap.proj_apply]
  tauto

theorem dim_beyond_univ [Fintype V] (Q : Submodule F (Option V → M)) : dim (beyond Q Finset.univ) = 0 := by
  have : beyond Q Finset.univ = ⊥ := by
    simp +contextual [Submodule.eq_bot_iff, mem_beyond, funext_iff, Option.forall]
  rw [this, dim_bot]

/-- If `f` falls by at most `b` whenever a vertex is added after all those of smaller depth, then it falls by at
most a b over `a` vertices. -/
theorem telescope_by_length [DecidableEq V] (len : V → ℕ) (f : Finset V → ℝ) (b : ℝ)
    (h : ∀ I w, (∀ w', len w' < len w → w' ∈ I) → f I ≤ f (insert w I) + b) (I' : Finset V)
    (hI' : ∀ w ∈ I', ∀ w', len w' < len w → w' ∈ I') (a : ℕ) :
    ∀ I : Finset V, I ⊆ I' → I.card + a = I'.card → f I ≤ f I' + a * b := by
  induction a with
  | zero =>
    intro I hI hc
    rw [Finset.eq_of_subset_of_card_le hI (by omega), Nat.cast_zero, zero_mul, add_zero]
  | succ a ih =>
    intro I hI hc
    obtain ⟨w, hw, hmin⟩ := (I' \ I).exists_min_image len (Finset.sdiff_nonempty_of_card_lt_card (by omega))
    obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
    have step := h I w fun w' hl => by
      by_contra hn
      have := hmin w' (Finset.mem_sdiff.2 ⟨hI' w hw1 w' hl, hn⟩)
      omega
    have rest := ih (insert w I) (Finset.insert_subset hw1 hI)
      (by rw [Finset.card_insert_of_notMem hw2]; omega)
    rw [Nat.cast_succ]
    linarith

/-! ## The layers are modules -/

theorem map_entry_lowerBy (Q : Submodule F (Option V → M)) (o : Option V) :
    (lowerBy (fun q => diag (Option V) (v q)) j Q).map (entry o) = lowerBy v j (Q.map (entry o)) :=
  lowerBy_map (v' := v) (Θ := entry o) (fun _ _ => rfl) j Q

theorem lowerBy_beyond_le (Q : Submodule F (Option V → M)) (I : Finset V) :
    lowerBy (fun q => diag (Option V) (v q)) j (beyond Q I) ≤ beyond (lowerBy (fun q => diag (Option V) (v q)) j Q) I :=
  lowerBy_le (fun j => beyond (lowerBy (fun q => diag (Option V) (v q)) j Q) I) le_rfl (fun j q ξ hξ =>
    have ⟨inQ, root, others⟩ := mem_beyond.1 hξ
    mem_beyond.2 ⟨mem_lowerOnce (fun q => diag (Option V) (v q)) q inQ, by simp [root],
      fun w hw => by simp [others w hw]⟩) j

end Froberg.Dual

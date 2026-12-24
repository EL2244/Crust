import QuantumLubyRackoff.TwoRounds.Map

/-! # A query to a public permutation (Lemma 9.1, Step 2)

In both worlds the query adds or removes a lone edge. This goes wrong if the queried vertex lies on an edge of another kind,
either in the ideal database or because it happens to be a hidden word. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Matrix Finset Shared.Quantum IdealOracle
variable {G : Type} [Fintype G] [DecidableEq G] {D : Graph G} {s d : Bool} {x : G} {t : ℕ} {h : Ket (Graph G)}

local notation "N" => Fintype.card G

/-- The vertex of `p` lies on no edge of another kind, in `D` or in its reading. -/
def Clear (p : Endpoint G) (D : Graph G) : Prop := Free D (link p) ∧ Free (reading D) (link p)

instance (p : Endpoint G) : DecidablePred (Clear p) := Classical.decPred _

/-- The part of Ψ h on the databases that are clear at `p`. -/
def clearPart (p : Endpoint G) (h : Ket (Graph G)) : Ket (Graph G) := fun D => if Clear p D then (Ψ G *ᵥ h) D else 0

theorem normSq_sub_clearPart (small : ∀ {I}, h I ≠ 0 → #I ≤ t) :
    normSq (Ψ G *ᵥ h - clearPart (some s, d, x) h) ≤ meeting (some s, d, x) h + t / N * normSq h := by
  calc _ = outcomeProb (Ψ G *ᵥ h) fun D => ¬Clear (some s, d, x) D :=
        sum_congr rfl fun D _ => by by_cases clear : Clear (some s, d, x) D <;> simp [clearPart, clear]
    _ = outcomeProb (Ψ G *ᵥ h) fun D => IsReal D ∧ ¬Clear (some s, d, x) D :=
        outcomeProb_congr _ fun D ne => (and_iff_right (of_Ψ_mulVec_ne_zero ne).1).symm
    _ ≤ outcomeProb (Ψ G *ᵥ h) fun D => ¬Free (reading D) (link (some s, d, x)) ∨ Hidden D x :=
        outcomeProb_mono _ fun D ⟨real, unclear⟩ => not_or_of_imp fun free => real.hidden (unclear ⟨·, free⟩) free
    _ ≤ _ := (outcomeProb_or_le _ _ _).trans <|
        add_le_add (outcomeProb_reading_le h fun I => ¬Free I (link (some s, d, x))) (outcomeProb_hidden_le small x)

/-- If the queried vertex is isolated in `D`, then the block of `D` is a copy of the block of its reading. The answers that
are not isolated are left out. -/
theorem clearPart_insert (real : IsReal D) (hx : Isolated D (some s, d, x)) (h : Ket (Graph G)) (y : G) :
    clearPart (some s, d, x) h (insert (edge (some s, d, x) y) D) =
      if y ∈ isolated D s (!d) then weight D * h (insert (edge (some s, d, x) y) (reading D)) else 0 := by
  split_ifs with hy
  · have hy := mem_isolated.1 hy
    refine (ite_eq_left (((real.insert_iff hx.1).2 hy.1).free_link (y := y) ?_)).trans (Ψ_insert_lone real hx hy h)
    rw [reading_insert_lone hx hy]
    exact mem_insert_self _ _
  · refine ite_eq_right_iff.2 fun clear => not_not.1 fun ne => hy ?_
    have free := (real.insert_iff hx.1).1 (of_Ψ_mulVec_ne_zero ne).1
    cases d
    · exact mem_isolated.2 ⟨free, fun z mem =>
        clear.2 z (edge_mem_reading.2 ⟨y, mem_insert_self _ _, mem_insert_of_mem mem⟩)⟩
    · exact real.mem_isolated_outer.2 free

theorem compress_clearPart (ideal : IdealState (triangle G) (some s, d, x) t h) (small : 4 * t ≤ N) :
    normSq ((triangle G).compress (some s, d, x) *ᵥ clearPart (some s, d, x) h -
      clearPart (some s, d, x) ((triangle G).compress (some s, d, x) *ᵥ h)) ≤ 20 * t / N * normSq h := by
  refine le_trans ?_ (sum_weight_blocks (some s, d, x) h (by positivity))
  refine normSq_le_of_blocks (fun D => D) (fun D => ?_) fun I ne => ⟨_, rfl, ?_⟩
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) onBlock_nonneg)
  have support {h} (ne : clearPart (some s, d, x) h I ≠ 0) : Clear (some s, d, x) I ∧ IsReal I :=
    (ite_ne_right_iff.1 ne).imp_right fun ne => (of_Ψ_mulVec_ne_zero ne).1
  obtain ⟨clear, realI⟩ := ne.elim support support
  have real := realI.mono ((triangle G).forget_subset (some s, d, x) I)
  have hx : Isolated ((triangle G).forget (some s, d, x) I) (some s, d, x) :=
    ⟨realI.free_forget _, clear.1.mono (forget_subset _ _ _)⟩
  generalize (triangle G).forget (some s, d, x) I = D at real hx ⊢
  refine onBlock_copy_le ideal (clearPart (some s, d, x)) ⟨real.isDatabase, hx.1.not_defined⟩
    ⟨real.isDatabase_reading, hx.1.reading.not_defined⟩ (fun y hy => ?_)
    ((real.card_compl_isolated s (!d)).trans real.card_le) small (fun h => (ite_eq_left ⟨hx.2, ?_⟩).trans (Ψ_mulVec h D))
    (clearPart_insert real hx)
  · have real' := (real.insert_iff hx.1).2 (mem_isolated.1 hy).1
    exact ⟨real'.isDatabase, reading_insert_lone hx (mem_isolated.1 hy) ▸ real'.isDatabase_reading⟩
  · cases d
    exacts [hx.1.reading_cipher, Free.reading hx.2]

/-- **Step 2.** -/
theorem public_query (ideal : IdealState (triangle G) (some s, d, x) t h) (small : 4 * t ≤ N) :
    normSq ((triangle G).compress (some s, d, x) *ᵥ Ψ G *ᵥ h - Ψ G *ᵥ (triangle G).compress (some s, d, x) *ᵥ h) ≤
      2 * meeting (some s, d, x) h + 42 * (t / N * normSq h) := by
  -- After decompression the reading has an edge at the queried point, and so it has no other edge at that vertex.
  have clear : Ψ G *ᵥ (triangle G).compress (some s, d, x) *ᵥ h =
      clearPart (some s, d, x) ((triangle G).compress (some s, d, x) *ᵥ h) := by
    refine funext fun D => (ite_eq_left_iff.2 fun unclear => ?_).symm
    exact (Ψ_compress_eq_zero ideal.valid fun real y mem => unclear (real.free_link mem)).symm
  rw [clear]
  exact (normSq_mulVec_sub_le (isUnitary_compress _ _) (normSq_sub_clearPart ideal.card_le)
    (compress_clearPart ideal small)).trans_eq (by ring)

end QuantumLubyRackoff.EvenMansour

import QuantumLubyRackoff.Xor
import QuantumLubyRackoff.TwoRounds.Graph
import QuantumLubyRackoff.Method.IdealWorld
import Shared.Quantum.Permutation.Symmetry

/-! # The key

The key only says which points are linked, and so it only renames the entries of a database. In the names that it gives
them, linked points are equal. If it is drawn after the state is fixed, then the point that is linked to the query is
uniform, and so it is unlikely to be recorded. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Matrix Finset Shared.Quantum IdealOracle
variable {G : Type} [AddCommGroup G] (k : Fin 3 → G)

/-- The word that is added to a point to get the name of its vertex. -/
@[simp] def mask : Option Bool → Bool → G
  | none, _ => 0
  | some false, false => k 0
  | some false, true => 0
  | some true, true => k 1
  | some true, false => k 2

def masked (p : Endpoint G) : Endpoint G := (p.1, p.2.1, p.2.2 + mask k p.1 p.2.1)

/-- The masks rename the permutations and their entries. -/
def masking : Kim.Symmetry (triangle G) where
  oracle := Equiv.piCongrRight fun m => (Equiv.addRight (mask k m false)).equivCongr (Equiv.addRight (mask k m true))
  entry := Equiv.prodCongrRight fun m => (Equiv.addRight (mask k m false)).prodCongr (Equiv.addRight (mask k m true))
  has φ := fun (m, x, y) => by simp [family, permutation]

theorem masking_oracle (φ : Option Bool → Equiv.Perm G) (m : Option Bool) : (masking k).oracle φ m =
    (Equiv.addRight (mask k m false)).symm.trans ((φ m).trans (Equiv.addRight (mask k m true))) := rfl

variable [Module (ZMod 2) G]

theorem masking_edge (p : Endpoint G) (y : G) :
    edge p (y + mask k p.1 !p.2.1) = (masking k).entry (edge (masked k p) y) := by
  obtain ⟨m, _ | _, x⟩ := p <;> simp [masking, masked, -mask]

theorem masking_maps (p : Endpoint G) : (masking k).Maps (masked k p) p :=
  ⟨Equiv.addRight (mask k p.1 !p.2.1), masking_edge k p⟩

/-- Two linked points differ by one of the round keys. -/
theorem exists_linked (p : Endpoint G) : ∃ m d i, ∀ k : Fin 3 → G, link (masked k p) = masked k (m, d, p.2.2 + k i) := by
  obtain ⟨_ | _ | _, _ | _, x⟩ := p
  · exact ⟨some false, false, 0, by simp [masked]⟩
  · exact ⟨some true, false, 2, by simp [masked]⟩
  · exact ⟨none, false, 0, by simp [masked]⟩
  · exact ⟨some true, true, 1, by simp [masked]⟩
  · exact ⟨none, true, 2, by simp [masked]⟩
  · exact ⟨some false, true, 1, by simp [masked]⟩

variable [Fintype G] [DecidableEq G] {p : Endpoint G} {t : ℕ} {h : Ket (Graph G)}

/-- Writes a database as a graph. -/
def rename : Op (Graph G) := basisMap (masking k).database.symm

omit [Module (ZMod 2) G] in
theorem isUnitary_rename : IsUnitary (rename k) := isIsometry_basisMap (Equiv.injective _)

omit [Module (ZMod 2) G] in
theorem rename_mulVec (h : Ket (Graph G)) : rename k *ᵥ h = h ∘ (masking k).database := basisMap_equiv_mulVec _ h

theorem rename_compress (p : Endpoint G) (h : Ket (Graph G)) :
    rename k *ᵥ (triangle G).compress p *ᵥ h = (triangle G).compress (masked k p) *ᵥ rename k *ᵥ h := by
  rw [rename_mulVec, rename_mulVec]
  exact funext <| compressAlong_mulVec_map (forget_forget _ _) (forget_forget _ _) (masking k).database.toEmbedding
    (masking_maps k p).forget (fun I _ _ => (masking k).database.surjective I) h

theorem ideal_rename (ideal : IdealState (triangle G) p t h) : IdealState (triangle G) (masked k p) t (rename k *ᵥ h) := by
  rw [rename_mulVec]
  refine ⟨fun J => ?_, fun ne => ((masking k).isDatabase _).1 (ideal.isDatabase ne),
    fun ne => ((masking k).card_database _).ge.trans (ideal.card_le ne)⟩
  have valid := ideal.valid ((masking k).database.toEmbedding J)
  rwa [extensions_map _ (masking_maps k p).forget fun I _ _ => (masking k).database.surjective I, sum_map] at valid

/-- **Draw the key last.** The query meets one of `t` entries with probability at most t / N. -/
theorem meeting_is_rare {keys : Law (Fin 3 → G)} (uniform : ∀ i, keys.map (· i) = unif G) (size : ∀ {I}, h I ≠ 0 → #I ≤ t)
    (p : Endpoint G) : (keys.ex fun k => meeting (masked k p) (rename k *ᵥ h)) ≤ t / Fintype.card G * normSq h := by
  classical
  obtain ⟨m, d, i, linked⟩ := exists_linked p
  have rare {I : Graph G} (ne : h I ≠ 0) :
      (keys.pr fun k => (triangle G).Defined (m, d, p.2.2 + k i) I) ≤ t / Fintype.card G := by
    rw [← keys.pr_map (· i) fun c => (triangle G).Defined (m, d, p.2.2 + c) I, uniform i]
    calc _ ≤ (unif G).pr (· ∈ I.image fun e => p.2.2 + if d then e.2.2 else e.2.1) :=
          Law.pr_mono _ fun c ⟨y, mem⟩ => mem_image.2 ⟨_, mem, by cases d <;> simp⟩
      _ ≤ _ := (pr_unif_mem _).trans_le (div_le_div_of_nonneg_right (mod_cast card_image_le.trans (size ne)) (by positivity))
  have expand (k : Fin 3 → G) : meeting (masked k p) (rename k *ᵥ h) =
      ∑ I, (if (triangle G).Defined (m, d, p.2.2 + k i) I then 1 else 0) * ‖h I‖ ^ 2 := by
    rw [meeting, outcomeProb_eq, rename_mulVec]
    refine Fintype.sum_equiv (masking k).database _ _ fun I => ?_
    simp only [(masking_maps k _).defined, linked, free_iff, not_not, Function.comp_apply, ite_mul, one_mul, zero_mul]
  simp only [expand, Law.ex_sum, Law.ex_mul_const, ← Law.pr_eq, normSq, mul_sum]
  refine sum_le_sum fun I _ => ?_
  by_cases zero : h I = 0
  · simp [zero]
  · exact mul_le_mul_of_nonneg_right (rare zero) (sq_nonneg _)

end QuantumLubyRackoff.EvenMansour

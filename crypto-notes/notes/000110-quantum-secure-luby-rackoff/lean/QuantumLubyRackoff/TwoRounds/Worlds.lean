import QuantumLubyRackoff.TwoRounds.Key
import QuantumLubyRackoff.TwoRounds.Map
import QuantumLubyRackoff.TwoRounds.RealWorld

/-! # The two worlds of Theorem 1.1 (Section 9.1)

The ideal world is the family `triangle G`, with the second public permutation turned around. The real world is the cipher
without a key, with masks on its questions and answers. -/

noncomputable section
namespace QuantumLubyRackoff.EvenMansour
open Matrix Equiv Shared.Quantum IdealOracle
variable {G : Type}

/-- The attacker's query as an endpoint. A forward query to P₂ starts in the middle. -/
@[simp] def orient : Point 2 G → Endpoint G
  | (none, z) => (none, z)
  | (some i, d, x) => if i = 0 then (some false, d, x) else (some true, !d, x)

/-- The cipher, P₁ and P₂. -/
def components : (Option Bool → Perm G) ≃ Perm G × (Fin 2 → Perm G) where
  toFun φ := (φ none, ![φ (some false), (φ (some true)).symm])
  invFun := fun (E, P) m => m.elim E fun s => if s then (P 1).symm else P 0
  left_inv _ := funext fun | none | some false | some true => rfl
  right_inv _ := Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

variable [Fintype G]

theorem law_ideal : (law fun φ z => (triangle G).answer φ (orient z)) = evenMansourIdeal := by
  rw [evenMansourIdeal, unif_map, ← law_equiv components]
  refine law_congr fun φ => funext ?_
  rintro ⟨_ | i, d, x⟩
  · rfl
  · fin_cases i <;> cases d <;> rfl

variable [AddCommGroup G] [Module (ZMod 2) G] (k : Fin 3 → G)

/-- Turns the vertex `y` into the answer to the query `z`. -/
def unmask (z : Point 2 G) (y : G) : G := y + mask k (orient z).1 !(orient z).2.1

theorem law_real : (law fun φ z => unmask k z (realAnswer φ (masked k (orient z)))) = evenMansourReal k := by
  rw [evenMansourReal, unif_map, ← law_snd (Ξ := Perm G) fun P => cipherAndRounds (evenMansour P k) P,
    ← law_equiv ((masking k).oracle.trans components)]
  refine law_congr fun φ => funext ?_
  rintro ⟨_ | i, d, x⟩
  · cases d <;> simp [unmask, masked, realAnswer, family, permutation, bothWays, cipherAndRounds, components, masking_oracle,
      evenMansour, Fin.tail, Perm.one_def]
  · fin_cases i <;> cases d <;>
      simp [unmask, masked, realAnswer, family, permutation, bothWays, cipherAndRounds, components, masking_oracle, Perm.one_def]

variable [DecidableEq G]

/-- The image of an ideal database gives the answers that this database records. -/
theorem keepsAnswers : KeepsAnswers ((databases (triangle G)).wrap orient fun _ y => y)
    ((realOracle G).wrap (fun z => masked k (orient z)) (unmask k)) (Ψ G * rename k) where
  empty := by
    rw [← mulVec_mulVec, rename, basisMap_mulVec_ket]
    exact Ψ_empty
  lookup D I ne z y found := by
    obtain ⟨I, rfl⟩ := (masking k).database.surjective I
    rw [rename, mul_basisMap, submatrix_apply, symm_apply_apply] at ne
    obtain ⟨rfl, occurs⟩ := ite_ne_right_iff.1 ne
    have real : IsReal D := not_not.1 (mt weight_of_not_real occurs)
    have mem : edge (masked k (orient z)) (unmask k z y) ∈ reading D := by
      rw [← (masking k).mem_database, ← masking_edge, unmask, cancel_xor_right]
      exact entry_mem_of_lookup (Option.map_id'.symm.trans found)
    exact Option.map_eq_some_iff.2 ⟨_, real.realLookup_eq mem, cancel_xor_right _ _⟩

/-- The translation of the ideal world into real databases: Kim's embedding W, followed by Ψ for the key `k`. -/
def translation (W : (triangle G).Embedding) : Translation (fun φ z => (triangle G).answer φ (orient z))
    ((realOracle G).wrap (fun z => masked k (orient z)) (unmask k)) :=
  ((embed W).wrap orient fun _ y => y).followedBy (Ψ G * rename k) (keepsAnswers k)

omit [Module (ZMod 2) G] in
theorem opNorm_Ψ_rename_le : (Ψ G * rename k).opNorm ≤ 1 :=
  opNorm_mul_le_one (opNorm_le_one_iff.2 norm₂_Ψ_le) (opNorm_le_one_of_isometry (isUnitary_rename k))

theorem opNorm_translation_le (W : (triangle G).Embedding) : (translation k W).map.opNorm ≤ 1 :=
  opNorm_mul_le_one (opNorm_Ψ_rename_le k) (opNorm_le_one_of_isometry W.isIsometry)

end QuantumLubyRackoff.EvenMansour

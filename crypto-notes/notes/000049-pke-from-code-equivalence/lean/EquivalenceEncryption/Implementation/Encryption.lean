import EquivalenceEncryption.Definitions.Reductions
import EquivalenceEncryption.Implementation.Noise

/-! # Encryption takes polynomial time

A uniform clean table is `Aᵀ R A'`, where `A` and `A'` are the bases of the two codes and `R` is a uniform matrix. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography

section Clean
variable {p : OddPrime} {n : ℕ}

/-- The combination, with the coefficients `R`, of the multiplication tables of the basis vectors. -/
def combineTables (I : Instance p n) : Table p n →ₗ[𝔽 p] Table p n := .mulLeftRight (𝔽 p) ((basis I.1)ᵀ, basis I.2)

theorem range_combineTables (I : Instance p n) : LinearMap.range (combineTables I) = cleanTables I := by
  have expand (R : Table p n) : combineTables I R = ∑ j, ∑ i, R i j • vecMulVec (basis I.1 i) (basis I.2 j) := by
    ext k l
    simp only [combineTables, LinearMap.mulLeftRight_apply, Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul,
      Matrix.smul_apply, vecMulVec_apply, transpose_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨R, rfl⟩
    rw [expand]
    exact sum_mem fun j _ => sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, basis_mem I.1 i, _, basis_mem I.2 j, rfl⟩)
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := mem_iff_basis.1 hu
    obtain ⟨y, rfl⟩ := mem_iff_basis.1 hv
    refine ⟨vecMulVec x y, show (basis I.1)ᵀ * vecMulVec x y * basis I.2 = _ from ?_⟩
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_transpose]

/-- A noisy table, made from the bases of the two codes. -/
theorem noisyTable_eq_bases (B : ℕ) (I : Instance p n) : noisyTable B I = (unif (Table p n)).bind fun R =>
    (((noise p B).iid (Fin n)).iid (Fin n)).map fun E => (basis I.1)ᵀ * R * basis I.2 + of E := by
  let combine := (combineTables I).codRestrict (cleanTables I) fun R => range_combineTables I ▸ LinearMap.mem_range_self _ R
  have onto : Function.Surjective combine := fun W => ((range_combineTables I).ge W.2).imp fun _ eq => Subtype.ext eq
  rw [noisyTable, ← law_of_surjective combine.toAddMonoidHom onto, law_bind]
  rfl

end Clean

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {n B t : α → ℕ} {I : ∀ a, Instance (p a) (n a)} {m : α → List Bool}

theorem papprox_tableFor (small : ∀ a, 2 * B a < (p a).val) (hp : PTime e p) (hn : PTime e n) (hB : PTime e B) (hI : PTime e I) :
    PApprox (ext e fun _ => Bool) fun x => tableFor (B x.1) (I x.1) x.2 := by
  have noise := papprox_noise small hp hB
  simp only [tableFor, noisyTable_eq_bases]
  polytime

/-- **Encryption.** One sampler makes the tables for a bit, with the error `4⁻ⁿ`, and it is run for each bit of the message. -/
theorem exists_ciphertext (small : ∀ a, 2 * B a < (p a).val) (hp : PTime e p) (hn : PTime e n) (hB : PTime e B) (ht : PTime e t)
    (hI : PTime e I) (hm : PTime e m) : ∃ ρ : ∀ a, Law (Ciphertext (p a) (n a) (t a)), PSample e ρ ∧
      ∀ a, Close ((m a).length / 4 ^ n a) (ρ a) (encrypt (B a) (t a) (I a) (m a)) := by
  obtain ⟨oneBit, fast, close⟩ := ((papprox_tableFor small hp hn hB hI).iid (Listed.fin ht.weaken)).exists_sample
    (k := fun x => 2 * n x.1) (by polytime)
  let allBits (a : α) : Law (Fin (m a).length → Fin (t a) → Table (p a) (n a)) := Law.pi fun i => oneBit ⟨a, (m a)[i]⟩
  have sampler : PSample e allBits := by polytime
  have errors (a : α) : Close ((m a).length / 4 ^ n a) (allBits a)
      (Law.pi fun i : Fin (m a).length => (tableFor (B a) (I a) (m a)[i]).iid (Fin (t a))) := by
    refine (Close.pi (e := fun _ => 1 / 2 ^ (2 * n a)) fun i : Fin (m a).length => close ⟨a, (m a)[i]⟩).mono (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div, pow_mul]
    norm_num
  exact ⟨_, sampler.map (f := fun _ tables => List.ofFn tables) (by polytime), fun a => (errors a).map _⟩

/-- The reduction can prepare its challenges. -/
theorem papprox_encryptOverwritten {Z : ∀ a, Finset (Fin (n a) × Fin (n a))} (small : ∀ a, 2 * B a < (p a).val) (hp : PTime e p)
    (hn : PTime e n) (hB : PTime e B) (ht : PTime e t) (hI : PTime e I) (hZ : PTime e Z) (hm : PTime e m) :
    PApprox e fun a => encryptOverwritten (B a) (t a) (I a) (Z a) (m a) := by
  have table := papprox_tableFor small hp hn hB hI
  polytime

end EquivalenceEncryption

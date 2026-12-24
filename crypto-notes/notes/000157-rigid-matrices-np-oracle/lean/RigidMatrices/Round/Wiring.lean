import RigidMatrices.Round.Cost

/-!
# The old system in registers

Each unknown of the old system is put into a register. So is each known family, with no factors. The translate of a
register needs no new decomposition: the low bits of the offset permute the blocks, and the others translate the new
unknowns. This is where the invariance of the system is used, as in the paper's thin operation "Combination".
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

open Finset Matrix

variable {K : Type} [Field K] {φ : Format} {ν W V : ℕ} {S : Stage K φ ν}

theorem exists_append {j κ : ℕ} (x : BitVec (j + κ)) : ∃ (ℓ : BitVec j) (σ : BitVec κ), x = ℓ ++ σ :=
  ⟨x.extractLsb' κ j, x.extractLsb' 0 κ, BitVec.extractLsb'_append_extractLsb'.symm⟩

/-- The register holds the family `X` of the old system. -/
def Register.Holds (H : Register S) (X : Family K ν S.n (S.j + S.κ)) : Prop := ∀ σ, H.value σ = fun ℓ => X (ℓ ++ σ)

theorem Register.exists_holds (H : Register S) : ∃ X, H.Holds X :=
  ⟨fun x => H.value (x.extractLsb' 0 S.κ) (x.extractLsb' S.κ S.j), fun σ => funext fun ℓ => by
    simp only [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]⟩

/-! ## Translates -/

/-- A permutation matrix translates the blocks. -/
theorem exists_block_permutation {R : Type} [CommRing R] {κ : ℕ} (le : κ ≤ ν) (c : BitVec κ) :
    ∃ P : Square (2 ^ ν) R, Sparse 1 P ∧ ∀ σ, P * Δ σ * P = Δ (σ ^^^ c) := by
  let π : Equiv.Perm (Fin (2 ^ ν)) := .xor (Fin.castLE (Nat.pow_le_pow_right two_pos le) c.toFin)
  have block (u) : BitVec.ofNat κ (π u) = c ^^^ BitVec.ofNat κ u :=
    BitVec.eq_of_toNat_eq (by simp [π, Fin.xor_val_of_two_pow, Nat.xor_mod_two_pow])
  refine ⟨π.permMatrix R, .permMatrix π, fun σ => ?_⟩
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, show π.symm = π from rfl, submatrix_submatrix,
    Function.comp_id, Function.id_comp, Δ, submatrix_diagonal_equiv]
  simp only [Δ, Function.comp_def, block, xor_eq_iff_right_eq, BitVec.xor_comm σ]

/-- `Z` is shown to be `H`, translated by `c`. -/
def Translates (c : BitVec (S.j + S.κ)) (H Z : Register S) : Prop :=
  ∃ (high : BitVec S.j) (low : BitVec S.κ) (P : S.Known),
    (c = high ++ low ∧ (∀ σ, P.toMatrix * Δ σ * P.toMatrix = Δ (σ ^^^ low)) ∧
      ∀ σ ℓ, (Z.sparse σ ℓ).toMatrix = (H.sparse (σ ^^^ low) (ℓ ^^^ high)).toMatrix) ∧
    (Z.left = fun ℓ => H.left (ℓ ^^^ high) * P.toMatrix) ∧ Z.right = fun ℓ => P.toMatrix * H.right (ℓ ^^^ high)

theorem Translates.holds {c} {H Z : Register S} {X} (h : Translates c H Z) (holds : H.Holds X) :
    Z.Holds fun x => X (x ^^^ c) := by
  obtain ⟨high, low, P, ⟨rfl, permutes, sparse⟩, left, right⟩ := h
  refine fun σ => funext fun ℓ => ?_
  simp only [BitVec.xor_append, ← congrFun (holds _) _, Register.value, sparse, left, right, ← permutes, mul_assoc]

theorem exists_translates (c) (H : Register S) : ∃ Z, Translates c H Z := by
  obtain ⟨high, low, rfl⟩ := exists_append c
  obtain ⟨M, sparse, permutes⟩ := exists_block_permutation (R := Fin S.n → K) (ν := ν) (by have := S.κ_le; omega) low
  obtain ⟨P, rfl⟩ := KnownMatrix.exists_eq (sparse.mono Nat.one_le_two_pow)
  exact ⟨⟨fun σ ℓ => H.sparse (σ ^^^ low) (ℓ ^^^ high), _, _⟩, high, low, P, ⟨rfl, permutes, fun _ _ => rfl⟩, rfl, rfl⟩

/-! ## The whole system -/

/-- The register `H (0, i)` stands for the unknown `i`, and has the prescribed value if there is one. The registers
`H (1, i)` and `H (2, i)` hold the translate and the known family in the equations with the number `i`. -/
def Wired (s : System K φ ν S.n (S.j + S.κ) W V) (H : Fin 3 × Fin W → Register S) : Prop :=
  (∀ i, Translates (s.equations i).offset (H (0, (s.equations i).original)) (H (1, i)) ∧ (H (2, i)).left = 0 ∧
    ∀ σ ℓ, ((H (2, i)).sparse σ ℓ).toMatrix = ((s.equations i).value (ℓ ++ σ)).toMatrix) ∧
  ∀ i, (H (0, (s.boundary i).1)).Holds (s.boundary i).2

/-- Values that have decompositions can be put into such registers. -/
theorem exists_wired (s : System K φ ν S.n (S.j + S.κ) W V) {X : Fin W → Family K ν S.n (S.j + S.κ)}
    (boundary : ∀ i, X (s.boundary i).1 = (s.boundary i).2)
    (split : ∀ i (σ : BitVec S.κ) (ℓ : BitVec S.j), Splits S.κ (X i (ℓ ++ σ))) :
    ∃ H, Wired s H ∧ ∀ i, (H (0, i)).Holds (X i) := by
  choose H holds _ using fun i => Register.exists_of_splits (split i)
  choose Z translates using fun i => exists_translates (s.equations i).offset (H (s.equations i).original)
  exact ⟨fun a => ![H a.2, Z a.2, ⟨fun σ ℓ => (s.equations a.2).value (ℓ ++ σ), 0, 0⟩] a.1,
    ⟨fun i => ⟨translates i, rfl, fun _ _ => rfl⟩, fun i => boundary i ▸ congrFun (holds _)⟩,
    fun i => congrFun (holds i)⟩

/-! ## The cost -/

variable [Fintype K] {Γ : Type} [Context Γ] {S : Stages K φ Γ} {W V w v : Γ → ℕ}

/-- A translate takes a constant number of equations. -/
theorem expressible_translates {c : ∀ γ, BitVec ((S γ).j + (S γ).κ)} {G G' : ∀ γ, (S γ).SparsePart} {a b a' b' : Γ → ℕ}
    (hS : Accessible S) (hc : Accessible c) (hG : Accessible G) (ha : Accessible a) (hb : Accessible b)
    (hG' : Accessible G') (ha' : Accessible a') (hb' : Accessible b') :
    Expressible (fun γ => (S γ).language) w v fun γ y =>
      Translates (c γ) ⟨G γ, y (a γ), y (b γ)⟩ ⟨G' γ, y (a' γ), y (b' γ)⟩ := by
  dsimp only [Translates]
  refine .exists_known (by checkable) (.exists_known (by checkable) (.exists_known (by checkable) ?_))
  refine .and (expressible_known (by checkable)) (.and ?_ ?_) <;> refine .eq (.unknown (by checkable)) ?_
  · exact .mul_apply (by checkable) (.translate (by checkable) (by checkable) (.unknown (by checkable)))
      (isTerm_known _)
  · exact .mul_apply (by checkable) (isTerm_known _)
      (.translate (by checkable) (by checkable) (.unknown (by checkable)))

/-- The wiring takes polylog(`k`) equations for each old one, and `k` dense equations for each old dense one. -/
theorem expressibleBy_wired {H : ∀ γ, (S γ).Unknowns → Fin 3 × Fin (W γ) → Register (S γ)} (hH : IsArray S H)
    (s : ∀ γ, System K φ (logOrder γ) (S γ).n ((S γ).j + (S γ).κ) (W γ) (V γ)) (few : ∀ γ, W γ ≤ (S γ).steps)
    (few_dense : ∀ γ, 2 ^ (S γ).κ * V γ ≤ (S γ).steps) (hS : Accessible S := by checkable)
    (hW : Accessible W := by checkable) (hV : Accessible V := by checkable) (hs : Accessible s := by checkable) :
    ∃ c : ℕ, ExpressibleBy (fun γ => (S γ).language) (fun γ => ((S γ).κ + 2) ^ c * ((S γ).steps + 1))
      (fun γ => 2 ^ (S γ).κ * V γ) fun γ y => Wired (s γ) (H γ y) := by
  obtain ⟨c, boundary⟩ := expressibleBy_values (hH.reindex fun γ i => (0, ((s γ).boundary i).1))
    fun γ i σ ℓ => ((s γ).boundary i).2 (ℓ ++ σ)
  obtain ⟨d, equations⟩ : Expressible (fun γ => (S γ).language) (fun γ => (S γ).steps) (fun _ => 0) fun γ y => ∀ i,
      Translates ((s γ).equations i).offset (H γ y (0, ((s γ).equations i).original)) (H γ y (1, i)) ∧
      (H γ y (2, i)).left = 0 ∧
      ∀ σ ℓ, ((H γ y (2, i)).sparse σ ℓ).toMatrix = (((s γ).equations i).value (ℓ ++ σ)).toMatrix := by
    obtain ⟨G, a, b, hG, ha, hb, rfl⟩ := hH
    refine expressible_all few (.and ?_ (.and (.eq (.unknown (by checkable)) (.zero (by checkable))) ?_)) <;> dsimp only
    · apply expressible_translates <;> checkable
    · exact expressible_known (by checkable)
  refine ⟨d + c + 1, (equations.and boundary).mono (fun γ => le_trans ?_ (pow_add_pow_le ..)) (by simp)⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ_of_le (few_dense γ))) _

end RigidMatrices.Round

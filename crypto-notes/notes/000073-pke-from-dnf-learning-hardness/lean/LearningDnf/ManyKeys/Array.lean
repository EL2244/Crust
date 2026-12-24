import LearningDnf.ManyKeys.IndependentKey
import LearningDnf.ManyKeys.TwoParts

/-! # The array

Draw the public data once and a key for each row. These are Steps 5 and 6 of the paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace LearningDnf.ManyKeys
open Pke Finset

variable {T f μ ν C A B L L' L'' ℓ n : ℕ} {Piece κ : Type} [Fintype Piece] [NeZero T]

/-- The column (y, y', m), where y and y' are the two halves of 2T blocks. -/
def column {M : Type} (y : Blocks (T + T) f) (m : M) : Blocks T f × Blocks T f × M :=
  (fun j => y (Fin.castAdd T j), fun j => y (Fin.natAdd T j), m)

/-- **The outputs for many keys have two parts.** Here A bounds the small numbers, and B the sizes of the tables as well. -/
theorem output_hasTwoParts {R M : Type} [Fintype M] (Γ : Garbling T f ν (Blocks T f × M) A L')
    (key : R → Γ.Ω × (Fin ν → Labels T f μ C Piece (Slot T f ν Γ.View) M)) (tables) {Q} (mem : Q ∈ published Γ.view M)
    (two : 2 ≤ A) (short : ν ≤ A) (monomials : (ν + 1) ^ T ≤ A) (pieces : Fintype.card Piece ≤ A) (cylinders : C ≤ A)
    (small_le : A ≤ B) (views : 2 ^ ν ≤ B) (digests : 2 ^ μ ≤ B) :
    HasTwoParts (B ^ 8) (A ^ 5) fun r y m => output Γ (key r) (tables, Q) (column y m) := by
  classical
  obtain ⟨P, degree, _, is_lookup, rfl⟩ := Submodule.mem_sup.1 mem
  choose coefficient expand using fun α => (degree α).exists_tuple
  obtain ⟨entry, lookup⟩ := exists_of_mem_lookups is_lookup
  let s (r : R) := Γ.point (key r).1
  let first (y : Blocks (T + T) f) : Blocks T f := fun j => y (Fin.castAdd T j)
  let second (y : Blocks (T + T) f) : Blocks T f := fun j => y (Fin.natAdd T j)
  have apart (i j : Fin T) : Fin.castAdd T i ≠ Fin.natAdd T j := fun e => by
    have : i.1 = T + j.1 := congrArg Fin.val e
    omega
  -- A table that ignores r, read at a pointer that ignores m, is a sum of one product for each pointer.
  have read (E : R → Blocks (T + T) f → F2) (pointer : R → Blocks (T + T) f → V ν) (W : V ν → Blocks (T + T) f → M → F2) :
      HasTwoParts B 0 fun r y m => E r y * W (pointer r y) y m :=
    ((HasTwoParts.sum fun u => .product (fun r y => if u = pointer r y then E r y else 0) (W u)).mono (by simpa using views)
      (by simp)).congr fun r y m => by simp [ite_mul]
  have polynomial := HasTwoParts.sum fun J =>
    .product (fun r (_ : Blocks (T + T) f) => monVal J (s r)) fun y (m : M) => coefficient (column y m) J
  have lookups := HasTwoParts.sum fun v => read (fun _ _ => 1) (fun r y => Γ.view (first y) v (s r)) fun u y m =>
    entry (column y m) v u
  -- The remainder of the garbled circuit consists of cylinder intersections for the first half of the blocks.
  have remainder : HasTwoParts 0 A fun r y (m : M) => Γ.table (key r).1 (column y m) (s r) := .of_cylinders 0 fun r m =>
    IsCylinderSum.of_part (Fin.castAdd_injective T T) (rest := second)
      (fun j y y' same => funext fun i => same _ (apart j i).symm) fun y' => Γ.remainder (key r).1 (y', m)
  -- In a mask, the main part has the first form, and the rest consists of cylinder intersections for the second half.
  have masks := HasTwoParts.sum fun k : Fin ν => .sum fun v : Γ.View => .sum fun I : Fin T → Option (Fin ν) => .add
    (.sum fun i : Piece => .sum fun q : V μ =>
      read (fun r y => ((key r).2 k).1 (first y, v, I, tail k (Γ.view (first y) v (s r))) (second y) i q)
        (fun r y => tail k (Γ.view (first y) v (s r))) fun u y m => tables k ((first y, v, I, u), m) (second y) i q)
    (.of_cylinders (n := C) (Θ := fun r y m => ∑ c, ∏ j,
        ((key r).2 k).2 ((first y, v, I, tail k (Γ.view (first y) v (s r))), m) c j
          (Function.update (second y) j 0)) 0 fun r m =>
      IsCylinderSum.of_part (Fin.natAdd_injective T T) (rest := first)
        (ψ := fun y y' => ∑ c, ∏ j, ((key r).2 k).2 ((y, v, I, tail k (Γ.view y v (s r))), m) c j (Function.update y' j 0))
        (fun j y y' same => funext fun i => same _ (apart i j)) fun y =>
          isCylinderSum_update (((key r).2 k).2 ((y, v, I, tail k (Γ.view y v (s r))), m)) 0)
  have few_monomials := Γ.few_monomials
  have few_views := Γ.few_views
  replace monomials : Fintype.card (Fin T → Option (Fin ν)) ≤ A := by simpa using monomials
  refine (((polynomial.add lookups).add (remainder.add masks)).mono ?_ ?_).congr fun r y m => ?_
  · replace few_monomials := few_monomials.trans small_le
    replace few_views := few_views.trans small_le
    replace monomials := monomials.trans small_le
    replace short := short.trans small_le
    replace pieces := pieces.trans small_le
    replace digests : Fintype.card (V μ) ≤ B := by simpa using digests
    simp only [Fintype.card_fin, mul_one, add_zero, zero_add]
    monomial_bound (two.trans small_le)
  · simp only [Fintype.card_fin, mul_zero, add_zero, zero_add]
    monomial_bound two
  · refine congrArg₂ (· + ·) ?_ rfl
    simp only [Pi.add_apply, expand, lookup, one_mul, mul_comm (coefficient _ _)]
    rfl

/-- **The array, from the first stage.** The moderate numbers are at most 2^ℓ. -/
theorem array_of_garbling (Γ : Garbling T f ν (Blocks T f × V n × V n) A L')
    (generators : ∀ (Ad : Type) [Fintype Ad], Fintype.card Ad ≤ (2 ^ ℓ) ^ 5 → Nonempty (SplitGenerator T f μ C Piece κ Ad L''))
    (two : 2 ≤ A) (short : ν ≤ A) (monomials : (ν + 1) ^ T ≤ A) (pieces : Fintype.card Piece ≤ A) (cylinders : C ≤ A)
    (small_le : A ≤ B) (views : 2 ^ ν ≤ B) (digests : 2 ^ μ ≤ B) (moderate : B ≤ 2 ^ ℓ)
    (blocks : Fintype.card (Blocks T f) ≤ 2 ^ ℓ) (rows : n + n ≤ ℓ) (le : L + 22 * ℓ + 4 ≤ L') (le' : L + 55 * ℓ + 8 ≤ L'') :
    HasArray n (T + T) f (B ^ 8) (A ^ 5) L := by
  have bounds : Fintype.card (Slot T f ν Γ.View × V n × V n) ≤ (2 ^ ℓ) ^ 5 ∧
      len (Slot T f ν Γ.View × V n × V n → Blocks T f → F2) + 1 ≤ (2 ^ ℓ) ^ 11 ∧ ν ≤ (2 ^ ℓ) ^ 11 ∧
      len (Fin ν → Slot T f ν Γ.View × V n × V n → Blocks T f → Piece → V μ → F2) + 2 ≤ (2 ^ ℓ) ^ 11 := by
    replace small_le := small_le.trans moderate
    replace two := two.trans small_le
    replace short := short.trans small_le
    replace pieces := pieces.trans small_le
    have := Γ.few_views.trans small_le
    have : Fintype.card (Fin T → Option (Fin ν)) ≤ 2 ^ ℓ := by simpa using monomials.trans small_le
    have : Fintype.card (V ν) ≤ 2 ^ ℓ := by simpa using views.trans moderate
    have : Fintype.card (V μ) ≤ 2 ^ ℓ := by simpa using digests.trans moderate
    have : Fintype.card (V n × V n) ≤ 2 ^ ℓ := by simpa [pow_add] using Nat.pow_le_pow_right two_pos rows
    simp only [len_fun, len_F2, Fintype.card_fin, mul_one, Fintype.card_prod (Slot ..), Fintype.card_prod (Blocks T f),
      Fintype.card_prod Γ.View, Fintype.card_prod (Fin T → Option (Fin ν))]
    generalize 2 ^ ℓ = Z at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> monomial_bound two
  rw [← pow_mul 2 ℓ 11] at bounds
  obtain ⟨addresses, pads, few, tables⟩ := bounds
  obtain ⟨G⟩ := generators _ addresses
  have one_key := independent_key (L := L + 2 * (ℓ * 11) + 2) Γ G pads few tables (by omega) (by omega)
  have many := RandomGiven.many_keys (R := V n) (Φ := output Γ)
    (X := fun p : (Fin ν → G.Ω) × published Γ.view (V n × V n) => (fun k => G.table (p.1 k), p.2.1))
    one_key (output_circuit Γ tables) (by simpa using Nat.pow_le_pow_right two_pos (show n ≤ ℓ * 11 by omega)) le_rfl
  let halves : (Blocks T f × Blocks T f × V n × V n → F2) ≃ (Blocks (T + T) f → V n × V n → F2) :=
    ⟨fun v y m => v (column y m), fun v α => v (Fin.append α.1 α.2.1) α.2.2,
      fun v => funext fun α => by simp only [column, Fin.append_left, Fin.append_right],
      fun v => funext₂ fun y m => congrArg (v · m) Fin.append_castAdd_natAdd⟩
  exact ⟨.of _, _, many.map_proj (f := fun v r y m => v r (column y m)) (by fun_prop)
    (law_pi_unif fun _ => law_bijective halves.bijective),
    fun p => output_hasTwoParts Γ p.2 _ p.1.2.2 two short monomials pieces cylinders small_le views digests⟩

end LearningDnf.ManyKeys

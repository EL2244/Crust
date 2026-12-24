import NoQuantumKEM.BlackBox.RandomPermutation

/-!
# A length-preserving function as a random oracle

Theorem 1.1 is about an oracle whose values all have one length. We pad the values of `F` to the length `L`, and
truncate them to go back. One query to either oracle implements one query to the other.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Function Shared.Quantum
open Fintype (card)

variable {L m : ℕ}

/-! ## Padding and truncating -/

/-- Cut a string to `n` bits, or fill it up with zeros. -/
def resize (n : ℕ) (y : BitString m) : BitString n := fun i => if h : i.1 < m then y ⟨i, h⟩ else 0

theorem resize_add (n : ℕ) (y z : BitString m) : resize n (y + z) = resize n y + resize n z :=
  funext fun i => by by_cases h : i.1 < m <;> simp [resize, h]

@[simp] theorem resize_resize {ℓ : Fin (L + 1)} (y : BitString ℓ) : resize ℓ (resize L y) = y :=
  funext fun i => by simp [resize, show i.1 < L by omega]

/-- The points of the oracle are the strings of at most `L` bits. -/
abbrev StringsUpTo (L : ℕ) : Register := { Basis := Σ ℓ : Fin (L + 1), BitString ℓ, nonempty := ⟨⟨0, 0⟩⟩ }

/-- Its values are the strings of exactly `L` bits. -/
abbrev Strings (L : ℕ) : Register := ⟨BitString L⟩

theorem card_strings_le (L : ℕ) : card (StringsUpTo L × Strings L) ≤ card (QueryUpTo L) ^ 2 := by
  rw [Fintype.card_prod, sq]
  exact Nat.mul_le_mul
    (Fintype.card_le_of_surjective (fun q : QueryUpTo L => ⟨q.1, q.2.1⟩) fun x => ⟨⟨x.1, x.2, 0⟩, rfl⟩)
    (Fintype.card_le_of_surjective (fun q : QueryUpTo L => resize L q.2.1) fun y =>
      ⟨⟨⟨L, L.lt_succ_self⟩, y, 0⟩, funext fun i => dite_eq_left i.2⟩)

/-- `F` with its values padded by zeros. -/
def padded (L : ℕ) (F : LengthPreserving) : StringsUpTo L → Strings L := fun x => resize L (F x.1 x.2)

/-- An oracle with each value cut to the length of its point. -/
def truncated (L : ℕ) : (StringsUpTo L → Strings L) →+ OnLengthsBelow (L + 1) :=
  .mk' (fun H ℓ x => resize ℓ (H ⟨ℓ, x⟩)) fun _ _ => funext fun _ => funext fun _ => resize_add ..

@[simp] theorem truncated_padded (F : LengthPreserving) (ℓ : Fin (L + 1)) : truncated L (padded L F) ℓ = F ℓ :=
  funext fun _ => resize_resize _

/-- The function that takes its values on the lengths from `a` to `L` from the oracle `H`, and the others from `F₀`. -/
def ofOracle (a : ℕ) (F₀ : LengthPreserving) (H : StringsUpTo L → Strings L) : LengthPreserving :=
  onLengths a F₀ (truncated L H)

/-- A random oracle is a random function together with independent padding, and some fixed padding does as well. -/
theorem exists_padding (a : ℕ) (F₀ : LengthPreserving) (loss : LengthPreserving → (StringsUpTo L → Strings L) → ℝ) :
    ∃ pad, (redrawLengths uniformFunction a (L + 1) F₀).ex (fun F => loss F (padded L F + pad)) ≤
      (unif (StringsUpTo L → Strings L)).ex fun H => loss (ofOracle a F₀ H) H := by
  -- The function of `H` with the padding of `H₀`.
  let mix (H₀ H : StringsUpTo L → Strings L) := padded L (ofOracle a F₀ H) + (H₀ - padded L (ofOracle a F₀ H₀))
  have same (H₀ H) : ofOracle a F₀ (mix H₀ H) = ofOracle a F₀ H := funext fun ℓ => by
    by_cases long : a ≤ ℓ ∧ ℓ < L + 1
    · simp only [ofOracle, mix, map_add, map_sub, onLengths, dite_eq_left long, Pi.add_apply, Pi.sub_apply,
        truncated_padded _ ⟨ℓ, long.2⟩, sub_self, add_zero]
    · simp only [ofOracle, onLengths, dite_eq_right long]
  have back (H₀ H) : mix (mix H₀ H) (mix H H₀) = H₀ := by
    change padded L (ofOracle a F₀ (mix H H₀)) + (mix H₀ H - padded L (ofOracle a F₀ (mix H₀ H))) = H₀
    rw [same, same]
    simp [mix]
  have swap : Involutive fun p : (StringsUpTo L → Strings L) × _ => (mix p.1 p.2, mix p.2 p.1) := fun _ =>
    Prod.ext (back _ _) (back _ _)
  rw [← ex_unif_comp (law_fst_of_bijective swap.bijective), ex_unif_pair]
  obtain ⟨H₀, best⟩ := (unif _).exists_le_ex fun H₀ => (unif _).ex fun H => loss (ofOracle a F₀ (mix H₀ H)) (mix H₀ H)
  refine ⟨H₀ - padded L (ofOracle a F₀ H₀), le_of_eq_of_le ?_ best⟩
  have onto : Surjective (truncated L) := fun g =>
    ⟨padded L (onLengths 0 F₀ g), funext fun ℓ => (truncated_padded _ ℓ).trans (dite_eq_left ⟨ℓ.1.zero_le, ℓ.2⟩)⟩
  rw [redrawLengths, ← unif_pi, ← law_of_surjective _ onto]
  simp only [same]
  rfl

/-! ## Passing between the two kinds of queries -/

/-- One query implements another if the second register embeds in the first, with some workspace. -/
private theorem implements_of_embedding {K Q R Work : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    [Fintype Work] [DecidableEq Work] {f : K → Q → Q} {g : K → R → R} (embed : R → Q × Work) (recover : Q × Work → R)
    (inverse : LeftInverse recover embed) (commutes : ∀ k r, (f k (embed r).1, (embed r).2) = embed (g k r)) :
    QueryImplements (fun k => basisMap (f k)) (fun k => basisMap (g k)) 1 := by
  have isometry := isIsometry_basisMap inverse.injective
  refine ((QueryImplements.oracle _).kronecker_one Work).of_ancillas isometry isometry fun k => ext_ket fun r => ?_
  simp only [← mulVec_mulVec, basisMap_mulVec_ket, ← commutes]
  obtain ⟨q, work⟩ := embed r
  rw [← tensor_ket q, kronecker_mulVec_tensor, basisMap_mulVec_ket, one_mulVec, tensor_ket]

theorem implements_padded (pad : StringsUpTo L → Strings L) :
    QueryImplements (fun F => oracleOf F (L := L)) (fun F => standardOracle (padded L F + pad)) 1 := by
  have zeros : QueryImplements (fun F => oracleOf F (L := L)) (fun F => standardOracle (padded L F)) 1 :=
    implements_of_embedding
      (fun q : StringsUpTo L × Strings L => ((⟨q.1.1, q.1.2, resize q.1.1 q.2⟩ : QueryUpTo L),
        q.2 - resize L (resize q.1.1 q.2)))
      (fun q => (⟨q.1.1, q.1.2.1⟩, q.2 + resize L q.1.2.2)) (fun _ => by simp) fun _ _ => by simp [padded, resize_add]
  exact zeros.const_mul (isUnitary_standardOracle pad) |>.congr fun _ => standardOracle_mul _ _

theorem implements_ofOracle (a : ℕ) (F₀ : LengthPreserving) :
    QueryImplements standardOracle (fun H : StringsUpTo L → Strings L => oracleOf (ofOracle a F₀ H) (L := L)) 1 := by
  have unpad : QueryImplements (fun F => standardOracle (padded L F)) (fun F => oracleOf F (L := L)) 1 :=
    implements_of_embedding
      (fun q : QueryUpTo L => (((⟨q.1, q.2.1⟩, resize L q.2.2) : StringsUpTo L × Strings L), ()))
      (fun q => ⟨q.1.1.1, q.1.1.2, resize _ q.1.2⟩) (fun _ => by simp) fun _ ⟨_, _, _⟩ => by simp [padded, resize_add]
  refine (unpad.comp (ofOracle a F₀)).substitute (c := 1) <|
    (QueryImplements.affine (fun H : StringsUpTo L → Strings L => H) id
      (fun x y => if a ≤ x.1.1 then resize L (resize x.1 y) else 0) (fun _ _ _ => by split_ifs <;> simp [resize_add])
      fun x => if a ≤ x.1.1 then 0 else padded L F₀ x).congr fun H => congrArg standardOracle (funext fun x => ?_)
  by_cases long : a ≤ x.1.1
  · simp only [ite_eq_left long, add_zero, padded, ofOracle, onLengths, dite_eq_left (And.intro long x.1.2)]
    rfl
  · simp [padded, ofOracle, onLengths, long]

/-- An algorithm for the padded oracle is an algorithm for `F`. -/
theorem Costs.exists_unpadded {In Out : Type} [Fintype In] [DecidableEq In] [Nonempty In] [Fintype Out] {q : ℕ}
    {Φ : (StringsUpTo L → Strings L) → Op In → Op Out} (h : Costs Φ q) (pad : StringsUpTo L → Strings L) :
    ∃ A : QueryChannel (QueryUpTo L) In Out, A.queries ≤ q ∧ ∀ F, A.run (oracleOf F) = Φ (padded L F + pad) := by
  have : Nonempty (QueryUpTo L) := ⟨⟨0, 0⟩⟩
  obtain ⟨A, queries, run⟩ := (HasQueryChannel.comp h (padded L · + pad)).substitute (implements_padded pad)
  exact ⟨A, by omega, fun F => funext (run F)⟩

/-! ## Building algorithms for `F`

Our rules for building algorithms are stated for a standard oracle. We apply them to the padded oracle. -/

/-- A query to the function that `H` pads. -/
def unpadded (H : StringsUpTo L → Strings L) : Op (QueryUpTo L) := oracleOf (ofOracle 0 (fun _ => id) H)

theorem oracleOf_congr {F F' : LengthPreserving} (same : ∀ ℓ < L + 1, F ℓ = F' ℓ) : oracleOf F (L := L) = oracleOf F' :=
  congrArg basisMap <| funext fun ⟨ℓ, x, y⟩ => by simp only [same ℓ ℓ.2]

theorem ofOracle_padded (F₀ F : LengthPreserving) (ℓ : ℕ) (below : ℓ < L + 1) : ofOracle 0 F₀ (padded L F) ℓ = F ℓ :=
  (dite_eq_left ⟨ℓ.zero_le, below⟩).trans (truncated_padded F ⟨ℓ, below⟩)

@[simp] theorem unpadded_padded (F : LengthPreserving) : unpadded (padded L F) = oracleOf F :=
  oracleOf_congr (ofOracle_padded _ F)

variable {In Out : Type} [Fintype In] [DecidableEq In] [Nonempty In] [Fintype Out] {q : ℕ}

theorem costs_unpadded {A : QueryChannel (QueryUpTo L) In Out} (queries : A.queries ≤ q) :
    Costs (fun H => A.run (unpadded H)) q :=
  ((A.hasQueryChannel _).substitute (implements_ofOracle 0 _)).mono ((one_mul _).trans_le queries)

theorem stateCosts_unpadded {A : QueryChannel (QueryUpTo L) Unit Out} (queries : A.queries ≤ q) :
    StateCosts (fun H => A.run (unpadded H) 1) q :=
  ⟨_, costs_unpadded queries, fun _ => rfl⟩

theorem Costs.exists_run_eq {Φ : (StringsUpTo L → Strings L) → Op In → Op Out} (h : Costs Φ q) :
    ∃ A : QueryChannel (QueryUpTo L) In Out, A.queries ≤ q ∧ ∀ F, A.run (oracleOf F) = Φ (padded L F) := by
  simpa only [add_zero] using h.exists_unpadded 0

end NoQuantumKEM

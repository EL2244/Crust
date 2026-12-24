import Mathlib
import Shared.Probability.RandomLinear
import ShannonKEM.Quantum.Simulation.HashQuery.Prefix
/-!
# Fingerprints of points and pre-keys

The cost of a shared look-up grows with the length of its addresses, so the table is not indexed by whole
points and pre-keys. It has at most 2^21 of them, and they are constants. Hence some linear map to 42 bits
keeps them apart.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation.HashQuery
open Classical Sum Function Params
variable {ι J : Type} [Fintype ι] [Fintype J] {P : Params}

/-- A random matrix confuses two vectors with probability `2^-n`, and there are fewer than `2^n` pairs. -/
theorem exists_separating {n : ℕ} (few : Fintype.card J * Fintype.card J ≤ 2 ^ n) (v : J → ι → ZMod 2) :
    ∃ M : Fin n → ι → ZMod 2, ∀ i j, (∀ k, ∑ p, M k p * v i p = ∑ p, M k p * v j p) → v i = v j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases isEmpty_or_nonempty J with _ | ⟨⟨one⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have pairs : (Fintype.card {i : J × J // v i.1 ≠ v i.2} : ℝ) < 2 ^ n := by
    exact_mod_cast (Fintype.card_subtype_lt (p := fun i : J × J => v i.1 ≠ v i.2) (x := (one, one))
      (not_not_intro rfl)).trans_le ((Fintype.card_prod J J).trans_le few)
  have rare := (unif (ι → Fin n → ZMod 2)).pr_exists_le_card_mul_const
    fun i : {i : J × J // v i.1 ≠ v i.2} =>
      (pr_eq_of_unif (law_sum_smul (V := Fin n → ZMod 2) (sub_ne_zero.2 i.2)) 0).le
  obtain ⟨M, -, -, apart⟩ := Law.exists_of_pr_lt _ (E := fun _ => True) (rare.trans_lt (by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Law.pr_true, mul_one_div, Nat.cast_pow]
    exact (div_lt_one (by positivity)).2 (by exact_mod_cast pairs)))
  refine ⟨fun k p => M p k, fun i j same =>
    by_contra fun other => apart ⟨⟨(i, j), other⟩, funext fun k => ?_⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    mul_comm (v _ _), same k, sub_self, Pi.zero_apply]

/-- A query to the final hash function is about a pre-key, and every other query is about a point. -/
def subjectOf (q : Bits P.HashInput) : P.Point ⊕ Seed :=
  if useOf q = 20 then inr (seedOf q) else inl (pointOf q)

theorem exists_fingerprint (sizes : Sizes P) (few : Fintype.card J ≤ 2 ^ 21) (list : J → P.Point ⊕ Seed) :
    ∃ print : P.Point ⊕ Seed → Bits (Fin 42), (∀ i j, print (list i) = print (list j) → list i = list j) ∧
      ∀ {Ω : Type} (R : Ω → RandomFunction) (K : Set (Item Ω)),
        Makes R K 10600 860 fun _ q => print (subjectOf q) := by
  obtain ⟨long, short, -⟩ := sizes
  obtain ⟨asPoint⟩ : Nonempty (Fin 320 ↪ Fin 256 ⊕ Fin P.m) :=
    Embedding.nonempty_of_card_le (by count_positions)
  obtain ⟨groups⟩ : Nonempty (Unit ⊕ Fin 256 ⊕ Fin P.m ↪ Fin 131 × Fin 4) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_prod]; count_positions)
  let encode : P.Point ⊕ Seed → Bits (Unit ⊕ Fin 256 ⊕ Fin P.m) :=
    Sum.elim (fun x => (fun _ => 0) ⧺ x) fun key => (fun _ => 1) ⧺ extend asPoint key 0
  have faithful : Injective encode := by
    rintro (x | x) (y | y) h
    · exact congrArg inl (congrArg (· ∘ inr) h)
    · exact absurd (show (0 : Bit) = 1 from congrFun h (inl ())) (by decide)
    · exact absurd (show (1 : Bit) = 0 from congrFun h (inl ())) (by decide)
    · exact congrArg inr (extend_injective asPoint.injective 0 (congrArg (· ∘ inr) h))
  obtain ⟨M, apart⟩ : ∃ M : Fin 42 → Bits (Fin 131 × Fin 4), _ :=
    exists_separating (n := 42) ((Nat.mul_le_mul few few).trans (by omega))
      fun j => (extend groups (encode (list j)) 0 : Bits _)
  refine ⟨fun x k => ∑ p, M k p * extend groups (encode x) 0 p,
    fun i j h => faithful (extend_injective groups.injective 0 (apart i j (congrFun h))), fun R K => ?_⟩
  have final := decides_use (P := P) (R := R) (K := K) 20 (by omega)
  have subject : Makes R K 2950 70 fun _ q => encode (subjectOf q) := by
    refine (Makes.pair final (final.ite ((Makes.field (fun i => inl (inl (inr i)))
      fun _ _ h => by simpa using h).padded asPoint asPoint.injective) (.field inr inr_injective)
      (by count_positions))).congr (by count_positions) fun _ q _ => ?_
    unfold subjectOf truth
    split_ifs <;> rfl
  have product : Makes R K 7640 788 fun _ x k => ∑ p, M k p * x p := by
    refine .of_gadget (writes_product 8 (by count_positions) M) (by norm_num) (by norm_num)
      (fun _ _ => rfl) fun _ _ x hx => ?_
    have terms (k) := (hx.append (.const fun _ : Unit => 0)).select (v := fun ω p => M k p * x ω p) le_rfl
      fun p => ((by decide : ∀ a : Bit, (∀ b, b = a * b) ∨ ∀ b, 0 = a * b) (M k p)).elim
        (fun h => ⟨inl p, fun _ => h _⟩) fun h => ⟨inr (), fun _ => h _⟩
    exact (Known.bitwise (u := fun ω k => ∑ p, M k p * x ω p) le_rfl fun k => (terms k).sum).le (by simp)
  exact ((subject.padded groups groups.injective).into product).le (by omega)

end ShannonKEM.KEM.Simulation.HashQuery

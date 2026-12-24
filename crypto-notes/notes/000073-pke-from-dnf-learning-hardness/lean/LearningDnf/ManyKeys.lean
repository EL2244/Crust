import LearningDnf.ManyKeys.Array
import LearningDnf.ManyKeys.HardInstances

/-! # From one key to many (Section 10.2)

The scheme needs an array with a key for each row, but the table of a lookup generator fits only one key. We build a new
generator whose key is independent of its public data.

1. The identity writes each output as a few single lookups plus cylinder intersections (`split_generator`).
2. The hint problem has a hard distribution of instances (`hard_instances`).
3. Garbling such an instance with the generator gives a function that vanishes at a hidden point, up to cylinder
   intersections, and whose terms of low degree look uniform (`exists_garbling`).
4. Masks from further samples of the generator make the other terms look uniform too (`masks_hide`). So the function
   is independent of the hidden point, which becomes the new key (`independent_key`).
5. The outputs for many keys form the array (`array_of_garbling`).

This is the paper's plan. The files for the steps say where the details are simpler. Here we only choose the numbers. -/

noncomputable section
namespace LearningDnf
open Pke ManyKeys

/-- The proposition with three exponents: a for the small numbers, b for the tables of the lookups, and ℓ for the moderate
numbers. -/
theorem array_of_generator {K z n f T μ r size nodes a b ℓ L : ℕ} [NeZero T] (pos : 0 < K) (short : z ≤ f)
    (identity : Identity K f T μ r size) (generator : HasLookupGenerator (6 * ℓ) K z (L + 55 * ℓ + 12 + size + 3))
    (instances : HardInstances (V z × Fin K × Fin z) (2 ^ nodes) (L + 55 * ℓ + 12))
    (keys : Fintype.card (V z × Fin K × Fin z) ≤ 2 ^ (2 * z))
    (pieces : z + r ≤ a) (monomials : (nodes + 2 * z + 2) * (T + 2) ≤ a) (in_views : (T + 2 + μ + 1) ^ T ≤ 2 ^ a)
    (a_le : a * 4 ≤ b) (views : T + 2 + μ ≤ b) (b_le : b ≤ ℓ) (columns : f * T + (n + n) ≤ ℓ) :
    HasArray n (T + T) f (2 ^ (b * 8)) (2 ^ (a * 4 * 5)) L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have base : nodes + 2 * z + 2 ≤ a := (Nat.le_mul_of_pos_right _ (by omega)).trans monomials
  have : Nonempty (Fin K) := ⟨⟨0, pos⟩⟩
  have blocks : Fintype.card (Blocks T f) = 2 ^ (f * T) := by simp [pow_mul]
  have few_blocks := blocks.trans_le (pow (show f * T ≤ ℓ by omega))
  have generators (Ad : Type) [Fintype Ad] (few : Fintype.card Ad ≤ (2 ^ ℓ) ^ 5) :
      Nonempty (SplitGenerator T f μ (2 ^ z * 2 ^ r) (V z × V r) (V z × Fin K × Fin z) Ad (L + 55 * ℓ + 12)) := by
    obtain ⟨G⟩ := generator
    obtain ⟨G⟩ := G.resize (A' := Ad × Blocks T f) (by
      rw [Fintype.card_prod]
      exact (Nat.mul_le_mul few few_blocks).trans (by rw [← pow_succ, ← pow_mul, Nat.mul_comm]; simp)) le_rfl le_rfl le_rfl le_rfl
    exact split_generator G identity short le_rfl
  have cylinders : 2 ^ z * 2 ^ r ≤ 2 ^ a := pow_add 2 z r ▸ pow pieces
  have few_pieces : Fintype.card (V z × V r) ≤ 2 ^ a := by simpa using cylinders
  obtain ⟨Γ⟩ := exists_garbling (Rest := Blocks T f × V n × V n) (L := L + 22 * ℓ + 4) (A := 2 ^ a) instances generators
    (pow (i := 1) (by omega)) (pow (by omega)) (keys.trans (pow (by omega))) few_pieces cylinders
    (le_trans (pow_le_pow_mul (by rw [pow_add, pow_add]; nlinarith [Nat.two_pow_pos nodes, Nat.two_pow_pos (2 * z)]) _)
      (pow monomials))
    (pow (by omega)) (pow (by omega)) few_blocks (by rw [Fintype.card_prod, blocks]; simpa [pow_add] using pow columns) (by omega)
  have larger : 2 ^ a ≤ (2 ^ a) ^ 4 := Nat.le_self_pow (by omega) _
  rw [pow_mul, pow_mul, pow_mul]
  exact array_of_garbling Γ generators ((pow (i := 1) (by omega)).trans larger)
    ((Nat.le_succ _).trans <| (Nat.le_self_pow (NeZero.ne T) _).trans <| in_views.trans larger) (in_views.trans larger)
    (few_pieces.trans larger) (cylinders.trans larger) (pow_mul 2 a 4 ▸ pow a_le) (pow views) (pow (by omega))
      (pow b_le) few_blocks
    (by omega) le_rfl (by omega)

/-- **Proposition 10.3.** An identity with overhead τ, a lookup generator and a hard hint problem give a pseudorandom
array with two parts. All losses are a fixed power of τ. -/
theorem many_keys : ∃ c, ∀ K z n f T τ L, 2 ≤ τ → 0 < T → T ≤ τ → 0 < K → K * z ≤ 2 ^ z → 0 < z →
    z ≤ f → f ≤ 2 * n → n ≤ 2 ^ z →
    Nonempty (Identity K f T (τ * f) (τ * z) (τ * n)) → HasLookupGenerator (τ ^ c * n) K z (L + τ ^ c * n) →
    Generic.HintIsHard (2 * z) (L + τ ^ c * n) → HasArray n (T + T) f (2 ^ (τ ^ c * f)) (2 ^ (τ ^ c * z)) L := by
  obtain ⟨c, instances⟩ := hard_instances
  refine ⟨1000 * (4 * c + 8) + 2,
    fun K z n f T τ L two T_pos T_le K_pos key z_pos z_le f_le n_le ⟨identity⟩ generator hints => ?_⟩
  have : NeZero T := ⟨T_pos.ne'⟩
  -- The three exponents are e z, 4 e f and 8 e n.
  obtain ⟨e, he⟩ : ∃ e, e = (4 * c + 8) * τ ^ 2 := ⟨_, rfl⟩
  have room (x : ℕ) : 1000 * (e * x) ≤ τ ^ (1000 * (4 * c + 8) + 2) * x := by
    rw [he, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.lt_pow_self two).le)
  have square : τ ≤ τ ^ 2 := Nat.le_self_pow two_ne_zero τ
  have τ_le (x : ℕ) : 8 * (τ * x) ≤ e * x := by
    rw [he, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) square)
  have double (x : ℕ) : 2 * x ≤ τ * x := Nat.mul_le_mul_right x two
  generalize τ ^ (1000 * (4 * c + 8) + 2) = τ' at *
  have facts := And.intro (And.intro (room z) (And.intro (room f) (room n))) <|
    And.intro (And.intro (τ_le z) (And.intro (τ_le f) (τ_le n))) (And.intro (double z) (double n))
  have : e * z ≤ e * f := Nat.mul_le_mul_left e z_le
  have : e * f ≤ 2 * (e * n) := Nat.mul_left_comm e 2 n ▸ Nat.mul_le_mul_left e f_le
  have : τ ≤ τ * f := Nat.le_mul_of_pos_right τ (by omega)
  have : f * T ≤ 2 * (τ * n) := (Nat.mul_le_mul f_le T_le).trans_eq (by ring)
  have keys : Fintype.card (V z × Fin K × Fin z) ≤ 2 ^ (2 * z) := by simpa [two_mul, pow_add] using key
  obtain ⟨H⟩ := instances (2 * z) (L + 55 * (8 * (e * n)) + 12) (L + τ' * n) _ (by omega) keys hints (by omega)
  rw [← pow_mul] at H
  have monomials : (2 * z * c + 2 * z + 2) * (T + 2) ≤ e * z :=
    calc _ ≤ (2 * z * c + 4 * z) * (2 * τ ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = e * z := by rw [he]; ring
  have in_views : (T + 2 + τ * f + 1) ^ T ≤ 2 ^ (e * z) := by
    have one : T + 2 + τ * f + 1 ≤ 2 ^ (τ + z + 3) := by
      have := Nat.mul_le_mul (Nat.lt_two_pow_self (n := τ)).le (f_le.trans (Nat.mul_le_mul_left 2 n_le))
      rw [Nat.mul_left_comm] at this
      rw [pow_add, pow_add]
      omega
    have := Nat.le_mul_of_pos_right τ z_pos
    refine (pow_le_pow_mul one T).trans (Nat.pow_le_pow_right two_pos ?_)
    calc _ ≤ (4 * c + 8) * (τ * z) * τ := Nat.mul_le_mul (by rw [Nat.add_mul]; omega) T_le
      _ = e * z := by rw [he]; ring
  obtain ⟨Ω, Θ, random, parts⟩ := array_of_generator (n := n) (b := 4 * (e * f)) K_pos z_le identity
    (generator.mono K_pos (by omega) le_rfl le_rfl (by omega)) H keys (by omega) monomials in_views (by omega) (by omega)
      (by omega) (by omega)
  exact ⟨Ω, Θ, random, fun ω => (parts ω).mono (Nat.pow_le_pow_right two_pos (by omega))
    (Nat.pow_le_pow_right two_pos (by omega))⟩

end LearningDnf

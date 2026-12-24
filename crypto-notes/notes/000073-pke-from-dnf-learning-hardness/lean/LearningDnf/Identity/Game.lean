import LearningDnf.Identity.Halving
import LearningDnf.Identity.Serving

/-! # From one lookup to a product of lookups

The first team writes each lookup as a part that the referee knows plus a remainder η k. The product is then a
polynomial of degree K in these remainders, with coefficients that the referee knows. Each further team halves the
degree. After log K teams only the constant term is left, and that is a sum of single lookups. -/

noncomputable section
namespace LearningDnf.Identity
open Pke Finset Function

variable {K f T μ a : ℕ} {R B : Type} [Fintype B] [Nonempty B] [DecidableEq R] {M : Merge (Fin K) (V f) B (V f) (V μ) a}
  {τ : Teams R B f T} {r₀ : R} {v : Fin K → M.Piece → Quantity K f T}

/-- The factor by which a round multiplies the number of summands. -/
def roundCount (K : ℕ) (B : Type) [Fintype B] (a : ℕ) : ℕ := 2 ^ (2 * (K * (a + Fintype.card B + 1)) + 1)

omit [Nonempty B] in
private theorem count_le (M : Merge (Fin K) (V f) B (V f) (V μ) a) {N : ℕ} (pos : 0 < N) :
    Fintype.card (Finset (Fin K) × (Fin K → M.Piece)) * N + (2 * (Fintype.card B * 2 ^ a + 1)) ^ (K + K) ≤
      roundCount K B a * N := by
  have base : 2 * (Fintype.card B * 2 ^ a + 1) ≤ 2 ^ (a + Fintype.card B + 1) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos a))).trans_eq
      (by rw [pow_add, pow_add]; ring)
  have cylinders : (2 * (Fintype.card B * 2 ^ a + 1)) ^ (K + K) ≤ 2 ^ (2 * (K * (a + Fintype.card B + 1))) :=
    (Nat.pow_le_pow_left base _).trans_eq (by rw [← pow_mul]; exact congrArg _ (by ring))
  have lookups : Fintype.card (Finset (Fin K) × (Fin K → M.Piece)) ≤ 2 ^ (2 * (K * (a + Fintype.card B + 1))) := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left M.few K)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (K * Fintype.card B), Nat.zero_le (K * a)])
  refine (Nat.add_le_add (Nat.mul_le_mul_right N lookups) (cylinders.trans (Nat.le_mul_of_pos_right _ pos))).trans_eq ?_
  rw [roundCount, pow_succ]
  ring

/-- The remainders that the first team leaves. -/
def remainders (v : Fin K → M.Piece → Quantity K f T) (S : Fin K → V f → (Fin T → V f) → F2) (q : Fin K → V f)
    (y : Fin T → V f) : V K := fun k => S k (q k) y + ∑ i, v k i S q y

/-- With Q free teams, a single lookup times a monomial of degree below 2^Q in the remainders splits. -/
theorem splits_monomial (hv : ∀ k, Served M τ r₀ 0 (fun _ _ _ => 1) k (v k)) (free : Finset R) (used₀ : r₀ ∉ free)
    {m s : ℕ} {σ : Quantity K f T} (s_pos : 0 < s) (hσ : IsLookup τ free m s σ) {N : Finset (Fin K)} (small : #N < 2 ^ #free) :
    Splits τ (m + #free * (2 * (μ + K * a))) (roundSize K B f ^ #free * s) (roundCount K B a ^ #free)
      fun S q y => σ S q y * monom N (remainders v S q y) := by
  have : Nonempty (Fin T) := Nonempty.map (τ.slot r₀) inferInstance
  induction free using Finset.induction_on generalizing m s σ N with
  | empty =>
    obtain rfl : N = ∅ := card_eq_zero.1 (Nat.lt_one_iff.1 (by simpa only [card_empty, pow_zero] using small))
    simpa [monom] using hσ.splits
  | insert r free used ih =>
    rw [card_insert_of_notMem used] at small ⊢
    have used₀ : r₀ ∉ free := fun h => used₀ (mem_insert_of_mem h)
    have half := Nat.two_pow_pos #free
    choose z hz using exists_served M τ r hσ.circuit
    obtain ⟨Ψ, low⟩ := halve_degree (M := N) (d := 2 ^ #free - 1) (by rw [pow_succ] at small; omega)
    choose g large expansion using fun c => expand_polynomial M.Piece (low c)
    -- The pieces z + σ v add up to σ η, up to a remainder of the new team.
    refine (Splits.sum (G := fun p S q y =>
      g (σ S q y) p (fun k => z k (p.2 k) S q y + σ S q y * v k (p.2 k) S q y) * monom p.1 (remainders v S q y))
      (m := m + 2 * (μ + K * a) + #free * (2 * (μ + K * a))) (s := roundSize K B f ^ #free * (roundSize K B f * s))
      (fun p => ?_) fun S q => ?_).mono (le_of_eq (by ring)) (by rw [pow_succ, mul_assoc])
      ((count_le M (Nat.pow_pos (Nat.two_pow_pos _))).trans_eq (pow_succ' (roundCount K B a) #free).symm)
    · by_cases degree : 2 ^ #free - 1 < #p.1
      · exact .zero fun S q y => by simp only [large _ p _ degree, zero_mul]
      · exact ih used₀ (Nat.mul_pos roundSize_pos s_pos)
          (hσ.combine s_pos used used₀ hz hv p.2 fun x => g x.1 p fun k => x.2.1 k + x.1 * x.2.2 k) (by omega)
    · have players := isCylinderSum_comp (n := Fintype.card B * 2 ^ a)
        (fun x : Fin K ⊕ Fin K → F2 => Ψ (fun k => x (.inl k)) fun k => x (.inr k))
        (ψ := fun y => Sum.elim (remainders v S q y) fun k => σ S q y * S k (q k) y + ∑ i, z k i S q y)
        (Sum.rec (fun k => ((hv k).remainder S q).congr fun y => by simp [remainders]) fun k => (hz k).remainder S q)
      refine (players.congr fun y => ?_).mono (by simp)
      rw [← expansion (σ S q y) (fun k i => z k i S q y + σ S q y * v k i S q y), add_add_cancel_left]
      refine congrArg (Ψ _) (funext fun k => ?_)
      simp only [Sum.elim_inr, remainders, sum_add_distrib, ← mul_sum, mul_add]
      rw [add_add_add_comm, ZModModule.add_self, add_zero, add_comm]

/-- **A merge gives an identity,** with Q + 1 teams for fewer than 2^Q lookups. -/
theorem identity_of_merge (M : Merge (Fin K) (V f) B (V f) (V μ) a) {Q μ' r size : ℕ} (few : K < 2 ^ Q)
    (digests : (Q + 1) * (2 * (μ + K * a)) ≤ μ') (summands : (Q + 1) * (2 * (K * (a + Fintype.card B + 1)) + 1) ≤ r)
    (circuits : (Q + 1) * (3 * K + 4 + (Fintype.card B + 1) * f) ≤ size) :
    Nonempty (Identity K f ((Q + 1) * Fintype.card B) μ' r size) := by
  let τ : Teams (Fin (Q + 1)) B f ((Q + 1) * Fintype.card B) := .ofEquiv (Fintype.equivOfCardEq (by simp))
  obtain ⟨free, used, teams⟩ : ∃ free : Finset (Fin (Q + 1)), 0 ∉ free ∧ #free = Q := ⟨univ.erase 0, by simp, by simp⟩
  have one (s : ℕ) : IsLookup (K := K) τ (insert 0 free) 0 s fun _ _ _ => 1 := .const 1
  choose v hv using exists_served M τ 0 (one 0).circuit
  choose z hz using exists_served M τ 0 (one 1).circuit
  obtain ⟨g, -, expansion⟩ := expand_polynomial M.Piece (d := K) (F := fun known η : V K => ∏ k, (η k + known k))
    fun _ => .of_card_le (by simp) _
  have monomials (p : Finset (Fin K) × (Fin K → M.Piece)) :=
    splits_monomial hv free used (Nat.mul_pos roundSize_pos one_pos)
      ((one 1).combine one_pos used used hz hv p.2 fun x => g p x.2.2)
      (N := p.1) ((card_le_univ _).trans_lt (by simpa [teams] using few))
  rw [teams] at monomials
  refine Splits.identity ((Splits.sum monomials fun S q => IsCylinderSum.zero.congr fun y => ?_).mono ?_ ?_
    ((count_le M (Nat.pow_pos (Nat.two_pow_pos _))).trans ?_))
  · refine (congrArg _ (expansion (fun k i => v k i S q y) (remainders v S q y)).symm).trans ?_
    simp only [remainders, add_add_cancel_right, ZModModule.add_self]
  · exact le_trans (le_of_eq (by ring)) digests
  · rw [mul_one, ← pow_succ, roundSize, entries, ← pow_add, ← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right two_pos circuits
  · refine (pow_succ' (roundCount K B a) Q).ge.trans ?_
    rw [roundCount, ← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right two_pos summands

end LearningDnf.Identity

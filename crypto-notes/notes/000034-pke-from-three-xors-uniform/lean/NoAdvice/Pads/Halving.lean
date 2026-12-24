import NoAdvice.Pads.BlindSums
import ThreeXors.Pads.TwoPartDecomposition.HalvingTheDegree

/-! # Halving the degree, with computed coefficients

Twice in the construction of pads, a polynomial in a constant number of tables η is reduced to its constant coefficient,
at the cost of blind products. Each round halves the degree. A round applies one identity between a constant number of
bits at every point, so the new coefficients are computed as soon as the old ones are. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Pke.Keys Pke.Halving Unif Finset

section Identity
variable {L : Type} [Fintype L]

/-- Any function of σ and of the tables z lies in a graded family that contains them. -/
theorem graded_comp {X : Type} {F : ℕ → Table X → Prop} (hF : Graded F) {i j : ℕ} {σ : Table X} {z : L → Table X}
    (hσ : F i σ) (hz : ∀ l, F j (z l)) (Φ : F2 → (L → F2) → F2) :
    F (i + Fintype.card L * j) fun x => Φ (σ x) fun l => z l x := by
  classical
  have all (Ψ : (L → F2) → F2) : F (Fintype.card L * j) fun x => Ψ fun l => z l x := by
    obtain ⟨c, -, eq⟩ := (DegLE.of_card_le le_rfl Ψ).exists_coeff
    rw [show (fun x => Ψ fun l => z l x) = ∑ M : Finset L, (fun _ => c M : Table X) * ∏ l ∈ M, z l from
      funext fun x => by simp [eq, monom, Finset.sum_apply, Finset.prod_apply]]
    exact sum_induction _ _ (fun _ _ => hF.add) (hF.zero _) fun M _ => hF.mono
      (hF.mul (hF.const 0 _) (hF.prod M fun l _ => hz l)) (by simpa using Nat.mul_le_mul_right j (card_le_univ M))
  convert hF.add (hF.mul hσ (all (Φ 1))) (hF.mul (hF.add (hF.one i) hσ) (all (Φ 0))) using 1
  funext x
  rcases F2.eq_zero_or_one (σ x) with value | value <;> simp [value, CharTwo.add_self_eq_zero]

/-- A monomial of degree 2d + 1 in η is one of degree d plus a function of η and z + σ η. -/
theorem exists_halving (M : Finset L) (d : ℕ) (small : #M ≤ 2 * d + 1) :
    ∃ (c : F2 → (L → F2) → Finset L → F2) (Ψ : (L ⊕ L → F2) → F2), (∀ σ z M', d < #M' → c σ z M' = 0) ∧
      ∀ σ z η, σ * ∏ l ∈ M, η l = ∑ M', c σ z M' * ∏ l ∈ M', η l + Ψ (Sum.elim η fun l => z l + σ * η l) := by
  classical
  have shifted (z : L → F2) (c : F2) (A : Finset L) (le : #A ≤ d) :
      DegLE (fun η : L → F2 => c * ∏ l ∈ A, (η l + z l)) d := ((DegLE.const (d := 0) c).mul
        (DegLE.prod A (d := fun _ => 1) fun l _ => (DegLE.apply l).add (DegLE.const (z l)))).mono (by simpa using le)
  have low (σ : F2) (z : L → F2) : DegLE (fun η : L → F2 =>
      (∑ A ∈ M.powerset with #A ≤ d, σ * (∏ l ∈ M \ A, z l) * ∏ l ∈ A, (η l + z l)) +
      ∑ A ∈ M.powerset with ¬#A ≤ d, (1 + σ) * (∏ l ∈ A, z l) * ∏ l ∈ M \ A, (η l + z l)) d :=
    (DegLE.sum _ fun A mem => shifted _ _ _ (mem_filter.1 mem).2).add (DegLE.sum _ fun A mem => shifted _ _ _ (by
      have := card_sdiff_add_card_eq_card (mem_powerset.1 (mem_filter.1 mem).1)
      have := (mem_filter.1 mem).2
      omega))
  choose c zero eq using fun σ z => (low σ z).exists_coeff
  refine ⟨c, fun v => ∑ A ∈ M.powerset with ¬#A ≤ d, (∏ l ∈ A, v (.inr l)) * ∏ l ∈ M \ A, (v (.inl l) + v (.inr l)),
    zero, fun σ z η => (Halve.split_prod M d σ η z).trans (congrArg (· + _) (eq σ z η))⟩

end Identity

variable {α : Type} {e : α → Unif.Tree} {X : α → Type} [∀ a, Coded (X a)] [∀ a, Finite (X a)] {J L : Type} [Coded J]
  [Fintype J] [Coded L] [Fintype L] {R : ∀ a, J → (X a → F2) → (X a → F2) → Prop} {η : L → ∀ a, Table (X a)}
  {F F' : ∀ a, Table (X a) → Prop} {d : ℕ} {n N : α → ℕ} {T σ : ∀ a, Table (X a)}

/-- Up to N blind products, T is a polynomial of degree d in the tables η, with computed coefficients in F. -/
def LowDegree (e : α → Unif.Tree) (R : ∀ a, J → (X a → F2) → (X a → F2) → Prop) (η : L → ∀ a, Table (X a))
    (F : ∀ a, Table (X a) → Prop) (d : ℕ) (N : α → ℕ) (T : ∀ a, Table (X a)) : Prop :=
  ∃ (c : Finset L → ∀ a, Table (X a)) (B : ∀ a, Table (X a)), (∀ M, PTime e (c M)) ∧ (∀ M a, F a (c M a)) ∧
    (∀ M, d < #M → ∀ a x, c M a x = 0) ∧ BlindSum e R N B ∧ ∀ a x, T a x = ∑ M, c M a x * ∏ l ∈ M, η l a x + B a x

namespace LowDegree
variable {G : ∀ a, ℕ → Table (X a) → Prop} {z : L → ∀ a, Table (X a)}

theorem ptime_bits (hz : ∀ l, PTime e (z l)) : PTime (ext e fun a => X a → F2) fun p l => z l p.1 p.2 :=
  .pi_const fun l => (hz l).unlam

/-- The product of the tables v + η, as a polynomial in η. -/
theorem start (hX : Listed e fun a => X a → F2) (graded : ∀ a, Graded (G a)) (hz : ∀ l, PTime e (z l))
    (mem : ∀ l a, G a 1 (z l a)) : LowDegree e R η (fun a => G a (Fintype.card L)) (Fintype.card L) (fun _ => 0)
      fun a x => ∏ l, (z l a x + η l a x) := by
  choose c zero eq using fun v : L → F2 => (DegLE.of_card_le le_rfl fun y : L → F2 => ∏ l, (v l + y l)).exists_coeff
  refine ⟨fun M a x => c (fun l => z l a x) M, fun _ _ => 0,
    fun M => .lam hX (PTime.app _ _ (.const (c · M)) (ptime_bits hz) :),
    fun M a => ?_, fun M large _ _ => zero _ M large, .zero hX, fun a x => (eq _ _).trans (add_zero _).symm⟩
  simpa using graded_comp (graded a) ((graded a).one 0) (fun l => mem l a) fun _ v => c v M

/-- One round, for one monomial. -/
theorem halve {i j : ℕ} (graded : ∀ a, Graded (G a)) (hσ : PTime e σ) (hz : ∀ l, PTime e (z l))
    (memσ : ∀ a, G a i (σ a)) (mem : ∀ l a, G a j (z l a)) (pos : ∀ a, 0 < n a) (hη : ∀ l, BlindSum e R n (η l))
    (near : ∀ l, BlindSum e R n fun a x => z l a x + σ a x * η l a x) (M : Finset L) (small : #M ≤ 2 * d + 1) :
    LowDegree e R η (fun a => G a (i + Fintype.card L * j)) d (fun a => (2 * n a) ^ (2 * Fintype.card L))
      fun a x => σ a x * ∏ l ∈ M, η l a x := by
  obtain ⟨c, Ψ, zero, eq⟩ := exists_halving M d small
  refine ⟨fun M' a x => c (σ a x) (fun l => z l a x) M', _,
    fun M' => .lam hσ.listed
      (PTime.app _ _ (.const fun p : F2 × (L → F2) => c p.1 p.2 M') (hσ.unlam.pair (ptime_bits hz)) :),
    fun M' a => graded_comp (graded a) (memσ a) (fun l => mem l a) fun s v => c s v M',
    fun M' large _ _ => zero _ _ M' large, ?_, fun a x => eq (σ a x) (fun l => z l a x) fun l => η l a x⟩
  exact ((BlindSum.comp Ψ (T := Sum.elim η fun l a x => z l a x + σ a x * η l a x) hσ.listed pos (Sum.rec hη near)).mono
    fun a => by simp [two_mul]).congr fun a x => congrArg Ψ (funext fun k => by cases k <;> rfl)

/-- After Q rounds only the constant coefficient is left. -/
theorem rounds {Q : ℕ} (h : LowDegree e R η (fun a => G a 0) (Fintype.card L) (fun _ => 0) T)
    (enough : Fintype.card L < 2 ^ Q) (zero : ∀ a q, G a q 0) (add : ∀ a q σ σ', G a q σ → G a q σ' → G a q (σ + σ'))
    (step : ∀ q < Q, ∀ σ : ∀ a, Table (X a), PTime e σ → (∀ a, G a q (σ a)) → ∀ (d : ℕ) (M : Finset L), #M ≤ 2 * d + 1 →
      LowDegree e R η (fun a => G a (q + 1)) d N fun a x => σ a x * ∏ l ∈ M, η l a x) :
    ∃ B, BlindSum e R (fun a => Q * (2 ^ Fintype.card L * N a)) B ∧ ∀ a, G a Q (T a + B a) := by
  classical
  have hX : Listed e fun a => X a → F2 := let ⟨_, _, hc, _⟩ := h; (hc ∅).listed
  have all (q : ℕ) (le : q ≤ Q) :
      LowDegree e R η (fun a => G a q) (Fintype.card L / 2 ^ q) (fun a => q * (2 ^ Fintype.card L * N a)) T := by
    induction q with
    | zero => simpa using h
    | succ q ih =>
      obtain ⟨c, B, hc, mem, high, hB, eq⟩ := ih (by omega)
      have one (M : Finset L) : LowDegree e R η (fun a => G a (q + 1)) (Fintype.card L / 2 ^ (q + 1)) N
          fun a x => c M a x * ∏ l ∈ M, η l a x := by
        by_cases small : #M ≤ Fintype.card L / 2 ^ q
        · exact step q le _ (hc M) (mem M) _ M (by rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega)
        · exact ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ => by ptime, fun _ _ => zero .., fun _ _ _ _ => rfl, .zero hX,
            by simp [high M (not_le.1 small)]⟩
      choose c' B' hc' mem' high' hB' eq' using one
      refine ⟨fun M' a => ∑ M, c' M M' a, _, fun M' => ?_,
        fun M' a => sum_induction _ _ (add a _) (zero ..) fun M _ => mem' ..,
        fun M' large a x => by simp [Finset.sum_apply, high' _ M' large],
        ((BlindSum.sum_const univ hX hB').add hB).mono fun a => by simp [add_mul, add_comm], fun a x => ?_⟩
      · have : PTime e fun a M => c' M M' a := .pi_const fun M => hc' M M'
        exact .sum (by ptime) (.const _) this.unlam
      · simp only [eq, eq', sum_add_distrib, add_assoc, Finset.sum_apply, sum_mul]
        rw [sum_comm]
  obtain ⟨c, B, -, mem, high, hB, eq⟩ := all Q le_rfl
  rw [Nat.div_eq_of_lt enough] at high
  refine ⟨B, hB, fun a => ?_⟩
  convert mem ∅ a using 1
  funext x
  have higher (M : Finset L) (_ : M ∈ univ) (ne : M ≠ ∅) : c M a x * ∏ l ∈ M, η l a x = 0 := by
    rw [high M (card_pos.2 (nonempty_iff_ne_empty.2 ne)), zero_mul]
  rw [Pi.add_apply, eq, add_assoc, CharTwo.add_self_eq_zero, add_zero, sum_eq_single_of_mem ∅ (mem_univ _) higher,
    prod_empty, mul_one]

end LowDegree
end NoAdvice

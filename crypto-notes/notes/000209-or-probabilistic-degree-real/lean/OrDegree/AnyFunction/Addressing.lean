import OrDegree.AnyFunction.Composition
import OrDegree.Construction

/-!
# A function of many variables with low probabilistic degree

An address has `r` digits in base `s`, each written in unary as the position of a single `1`. The function returns the data
bit at that address. If no digit has two ones, this is a polynomial of degree `r + 1`, and whether some digit does is an
OR of `r s²` terms. So up to `sʳ` data bits cost degree only `O(r + log s)`.
-/

namespace OrDegree

open Finset Function

variable {r s : ℕ} {α : Type} [Fintype α] (address : α ↪ (Fin r → Fin s))

/-- Digit `j` has ones at the two positions `u` and `v`. -/
def clash (x : Fin r × Fin s ⊕ α → Bool) : Fin r × Fin s × Fin s → Bool
  | (j, u, v) => u ≠ v && x (.inl (j, u)) && x (.inl (j, v))

/-- The digits have ones at the address of `a`, and the data bit `a` is set. -/
def selected (x : Fin r × Fin s ⊕ α → Bool) (a : α) : Bool := (∀ j, x (.inl (j, address a j))) && x (.inr a)

/-- The addressing function: no digit has two ones, and some data bit is selected. -/
def addressing (x : Fin r × Fin s ⊕ α → Bool) : Bool := !OR _ (clash x) && OR α (selected address x)

theorem addressing_eq_true {x : Fin r × Fin s ⊕ α → Bool} :
    addressing address x = true ↔ ∃ a, x (.inr a) ∧ ∀ j u, x (.inl (j, u)) ↔ u = address a j := by
  simp only [addressing, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, OR_eq_true, selected, clash,
    Prod.exists, decide_eq_true_eq]
  exact ⟨fun ⟨_, a, _, _⟩ => ⟨a, by grind⟩, fun ⟨a, _, _⟩ => ⟨by grind, a, by grind⟩⟩

theorem dependsOnAll_addressing [DecidableEq α] [Nonempty α] : DependsOnAll (addressing address) := by
  -- The input with the address of `a`, on which `a` is the only data bit that is set.
  let input (a : α) : Fin r × Fin s ⊕ α → Bool := Sum.elim (fun p => p.2 = address a p.1) (· = a)
  have accepted (a) : addressing address (input a) = true := (addressing_eq_true address).2 ⟨a, by simp [input]⟩
  rintro (⟨j, u⟩ | a)
  · obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨input a, fun same => ?_⟩
    obtain ⟨b, set, digits⟩ := (addressing_eq_true address).1 (same.trans (accepted a))
    obtain rfl : b = a := by simpa [input] using set
    simpa [input] using digits j u
  · refine ⟨input a, fun same => ?_⟩
    obtain ⟨b, set, -⟩ := (addressing_eq_true address).1 (same.trans (accepted a))
    by_cases h : b = a <;> simp [input, h] at set

variable (F : Type*) [Field F]

/-- Without a clash at most one data bit is selected, so their OR is their sum. -/
theorem sum_selected {x : Fin r × Fin s ⊕ α → Bool} (h : OR _ (clash x) = false) :
    ∑ a, (bit (selected address x a) : F) = bit (OR α (selected address x)) := by
  cases value : OR α (selected address x)
  · simp [OR_eq_false.1 value, origin]
  obtain ⟨a, ha⟩ := OR_eq_true.1 value
  rw [Fintype.sum_eq_single a, ha]
  refine fun b ne => ite_eq_right fun hb => ne (address.injective (funext fun j => ?_))
  simp only [selected, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  simpa [clash, origin, ha.1 j, hb.1 j] using congrFun (OR_eq_false.1 h) (j, address b j, address a j)

theorem pdeg_addressing_le :
    pdeg F (1 / 3) (addressing address) ≤ pdeg F (1 / 3) (OR (Fin r × Fin s × Fin s)) * 2 + (r + 1) := by
  have check := pdeg_substitute_le F (ε := 1 / 3) (e := 2) (by norm_num) (OR _) (clash (r := r) (s := s) (α := α))
    fun (j, u, v) => by simpa only [clash, bit_and] using ((degree_bit _).const_mul _).mul (degree_bit _)
  have lookup (a : α) : HasCubeDegreeLE (fun x => (bit (selected address x a) : F)) (r + 1) := by
    refine (((HasDegreeLEIn.prod (I := univ) fun j _ => degree_bit (Sum.inl (j, address a j))).mul
      (degree_bit (Sum.inr a))).mono (by simp)).congr fun x => ?_
    rw [selected, bit_and]
    simp [bit, prod_boole]
  obtain ⟨p, low, error⟩ := exists_optimal F (ε := 1 / 3) (by norm_num) fun x : Fin r × Fin s ⊕ α → Bool => OR _ (clash x)
  refine pdeg_le p (fun P x => (1 - P x) * ∑ a, bit (selected address x a))
    (fun P hP => .mul (.sub (.const 1) ((low P hP).mono check)) (.sum fun a _ => lookup a))
    fun x => (p.pr_mono fun P => mt fun right => ?_).trans (error x)
  rw [right, addressing]
  cases value : OR _ (clash x)
  · simp [sum_selected address F value]
  · simp

/-- Take the base `s = 2ʳ`, and fill up with data bits to exactly `n` variables. -/
theorem exists_dependsOnAll_pdeg_le {n : ℕ} (room : r * 2 ^ r < n) (fits : n ≤ 2 ^ (r * r)) :
    ∃ f : (Fin n → Bool) → Bool, DependsOnAll f ∧ pdeg F (1 / 3) f ≤ 49 * r + 1 := by
  have : NeZero (n - r * 2 ^ r) := ⟨by omega⟩
  obtain ⟨address⟩ : Nonempty (Fin (n - r * 2 ^ r) ↪ (Fin r → Fin (2 ^ r))) :=
    Embedding.nonempty_of_card_le (by simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]; omega)
  let e : Fin r × Fin (2 ^ r) ⊕ Fin (n - r * 2 ^ r) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  refine ⟨fun x => addressing address (x ∘ e), e.surjective.forall.2 fun i => ?_, ?_⟩
  · obtain ⟨x, flips⟩ := dependsOnAll_addressing address i
    exact ⟨x ∘ e.symm, by simpa [update_comp_eq_of_injective _ e.injective, comp_assoc] using flips⟩
  have renamed := pdeg_substitute_le F (ε := 1 / 3) (by norm_num) (addressing address) (· ∘ e) fun i => degree_bit (e i)
  have check : pdeg F (1 / 3) (OR (Fin r × Fin (2 ^ r) × Fin (2 ^ r))) ≤ (r + (r + r)) * 8 :=
    pdeg_OR_le_eight_mul F (by simpa [pow_add] using Nat.lt_two_pow_self)
  have := pdeg_addressing_le address F
  omega

end OrDegree

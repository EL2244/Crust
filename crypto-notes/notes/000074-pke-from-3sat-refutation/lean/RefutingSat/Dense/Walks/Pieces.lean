import RefutingSat.Dense.Walks.Operators
import Shared.Probability.Fourier.Binary

/-!
# Splitting a function by the signs of some letters

A letter splits a function into two halves: the one that it tends to keep and the one that it tends to negate. A list
`q` of `R` letters splits it into `2 ^ R` pieces, which are the Fourier coefficients of the action of the sublists of
`q`. The paper writes `Φ(c) f` for them. However long the list is, the number of heavy strings `c` is at most four times
the number of states. This is the only way in which the small size of a state limits the number of solutions.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset

variable {V I : Type} (H : System V I) {R : ℕ}

/-- The letters `q i` with `ζ i = 1`. The first of them comes last, and so acts first. -/
def word : {R : ℕ} → (Fin R → V) → (Fin R → F2) → List V
  | 0, _, _ => []
  | _ + 1, q, ζ => word (Fin.tail q) (Fin.tail ζ) ++ if ζ 0 = 1 then [q 0] else []

theorem length_word (q : Fin R → V) (ζ : Fin R → F2) : (word q ζ).length ≤ R := by
  induction R with
  | zero => exact le_rfl
  | succ R ih =>
    rw [word, List.length_append]
    exact add_le_add (ih _ _) (by split_ifs <;> simp)

theorem total_word {M : Type} [AddCommMonoid M] (g : V → M) (q : Fin R → V) (ζ : Fin R → F2) :
    total g (word q ζ) = ∑ i, if ζ i = 1 then g (q i) else 0 := by
  induction R with
  | zero => simp [word]
  | succ R ih =>
    rw [word, total_append, ih, Fin.sum_univ_succ, add_comm]
    congr 1
    split_ifs <;> simp

theorem total_word_bits (z : V → F2) (q : Fin R → V) (ζ : Fin R → F2) :
    total z (word q ζ) = (fun i => z (q i)) ⬝ᵥ ζ := by
  have : ∀ a b : F2, (if b = 1 then a else 0) = a * b := by decide
  simp only [total_word, this, dotProduct]

theorem total_word_le {g : V → ℝ} (h : ∀ a, 0 ≤ g a) (q : Fin R → V) (ζ : Fin R → F2) :
    total g (word q ζ) ≤ ∑ i, g (q i) :=
  (total_word g q ζ).le.trans (sum_le_sum fun i _ => by split_ifs <;> simp [h])

theorem ex_sum_letters [Fintype V] [Nonempty V] (g : V → ℝ) :
    ((unif (Fin R → V)).ex fun q => ∑ i, g (q i)) = R * (unif V).ex g := by
  rw [unif_fun, Law.iid, Law.ex_pi_sum (fun _ => unif V) univ fun _ => g]
  simp

theorem ex_cons {α : Type} [Finite α] [Nonempty α] (φ : (Fin (R + 1) → α) → ℝ) :
    (unif _).ex φ = (unif α).ex fun a => (unif (Fin R → α)).ex fun q => φ (Fin.cons a q) :=
  congrArg (Law.ex · id) (law_finCons φ)

theorem sum_cons {M : Type} [AddCommMonoid M] (φ : (Fin (R + 1) → F2) → M) :
    ∑ c, φ c = ∑ c, φ (Fin.cons 0 c) + ∑ c, φ (Fin.cons 1 c) := by
  rw [← (Fin.consEquiv fun _ => F2).sum_comp, Fintype.sum_prod_type, F2.sum_univ]
  rfl

/-- The half of `f` that the letter `a` tends to multiply by the sign of `b`. -/
def half (a : V) (b : F2) (f : (I → V) → ℝ) : (I → V) → ℝ := (1 / 2 : ℝ) • (f + bitSign b • act H [a] f)

/-- The piece of `f` that each letter `q i` tends to multiply by the sign of `c i`. -/
def piece (q : Fin R → V) (c : Fin R → F2) (f : (I → V) → ℝ) (S : I → V) : ℝ :=
  Cube.coeffAt (fun ζ => act H (word q ζ) f S) c

theorem piece_eq (q : Fin R → V) (c : Fin R → F2) (f : (I → V) → ℝ) (S : I → V) :
    piece H q c f S = (unif _).ex fun ζ => act H (word q ζ) f S * bitSign (c ⬝ᵥ ζ) := rfl

theorem piece_cons (q : Fin (R + 1) → V) (b : F2) (c : Fin R → F2) (f : (I → V) → ℝ) :
    piece H q (Fin.cons b c) f = piece H (Fin.tail q) c (half H (q 0) b f) := by
  funext S
  rw [piece_eq, piece_eq, ex_cons, ex_unif_F2, ← Law.ex_add, ← Law.ex_div_const]
  refine Law.ex_congr _ fun ζ => ?_
  simp only [word, half, Fin.tail_cons, Fin.cons_zero, Fin.cons_succ, dotProduct, Fin.sum_univ_succ, bitSign_add,
    act_append, act_add, act_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_ne_one, ite_true, ite_false, act_nil,
    mul_zero, mul_one, bitSign_zero]
  ring

variable [Fintype V] [Nonempty V] [Fintype I] (q : Fin R → V) (f g : (I → V) → ℝ)

theorem dot_piece (c : Fin R → F2) :
    dot g (piece H q c f) = (unif _).ex fun ζ => dot g (act H (word q ζ) f) * bitSign (c ⬝ᵥ ζ) := by
  simp only [dot, piece_eq, ← Law.ex_const_mul, ← Law.ex_mul_const, mul_assoc]
  exact Law.ex_comm _ _ _

/-- Parseval's identity, with one side shifted by `ζ` and followed by the word `w`. -/
theorem parseval (w : List V) (ζ : Fin R → F2) :
    ((unif _).ex fun ζ' => dot (act H (word q ζ') f) (act H w (act H (word q (ζ' + ζ)) f))) =
      ∑ c, dot (piece H q c f) (act H w (piece H q c f)) * bitSign (c ⬝ᵥ ζ) := by
  let ends : Law ((I → V) × (I → V)) := (unif _).bind fun S => (run H w S).map (S, ·)
  have pairs (f g : (I → V) → ℝ) : dot f (act H w g) = ends.ex fun p => f p.1 * g p.2 := by
    simp only [ends, dot, act, Law.ex_bind, Law.ex_map, Law.ex_const_mul]
  simp only [pairs, ← Law.ex_mul_const]
  rw [← Law.ex_sum, Law.ex_comm]
  refine ends.ex_congr fun p => ?_
  rw [← Cube.plancherel_coeffAt]
  refine sum_congr rfl fun c _ => ?_
  rw [Cube.coeffAt_comp_add fun ζ => act H (word q ζ) f p.2, piece, piece]
  ring

variable {H} in
theorem Reversible.sum_pieces_le (h : Reversible H) : ∑ c, dot (piece H q c f) (piece H q c f) ≤ dot f f := by
  have := parseval H q f [] 0
  simp only [add_zero, act_nil, dotProduct_zero, bitSign_zero, mul_one] at this
  exact this.ge.trans (Law.ex_le_const _ fun ζ => h.contracts _ f)

/-- A string is heavy if its piece can be more than half of a function. -/
def Heavy (c : Fin R → F2) : Prop := ∃ f : (I → V) → ℝ, dot f f / 2 < dot f (piece H q c f)

open Classical in
/-- There are few heavy strings, since the squares of the entries of all the matrices `Φ(c)` have a small sum. -/
theorem card_heavy_le : (univ.filter (Heavy H q)).card ≤ 4 * Fintype.card V ^ Fintype.card I := by
  let entry (c : Fin R → F2) (S T : I → V) : ℝ := Cube.coeffAt (fun ζ => (run H (word q ζ) S).mass T) c
  have all : ∑ c, ∑ S, ∑ T, entry c S T ^ 2 ≤ ∑ _S : I → V, 1 := by
    rw [sum_comm]
    refine sum_le_sum fun S _ => ?_
    rw [sum_comm]
    simp only [entry, Cube.parseval_coeffAt]
    rw [← Law.ex_sum]
    refine Law.ex_le_const _ fun ζ => le_trans (sum_le_sum fun T _ => ?_) (run H (word q ζ) S).sum_mass.le
    nlinarith [(run H (word q ζ) S).mass_nonneg T, (run H (word q ζ) S).mass_le_one T]
  have each (c) (heavy : Heavy H q c) : 1 / 4 ≤ ∑ S, ∑ T, entry c S T ^ 2 := by
    obtain ⟨f, big⟩ := heavy
    have matrix (S) : piece H q c f S = ∑ T, entry c S T * f T := by
      simp only [piece, act, (run H _ S).ex_eq_sum_mass, Cube.coeffAt_sum, mul_comm _ (f _),
        Cube.coeffAt_const_mul, entry]
    have norm : dot (piece H q c f) (piece H q c f) ≤ (∑ S, ∑ T, entry c S T ^ 2) * dot f f := by
      simp only [dot, ex_unif, ← sq, matrix]
      rw [← mul_div_assoc, sum_mul]
      exact div_le_div_of_nonneg_right (sum_le_sum fun S _ => sum_mul_sq_le_sq_mul_sq _ _ _) (Nat.cast_nonneg _)
    nlinarith [two_mul_dot_le f (piece H q c f) (1 / 2), dot_self_nonneg f]
  have := ((card_nsmul_le_sum (univ.filter (Heavy H q)) _ _ fun c hc => each c (mem_filter.1 hc).2).trans
    (sum_le_univ_sum_of_nonneg fun _ => by positivity)).trans all
  rw [sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, nsmul_eq_mul] at this
  exact Nat.cast_le (α := ℝ).1 (by rw [Nat.cast_mul]; push_cast at this ⊢; linarith)

end RefutingSat.Dense.Walks

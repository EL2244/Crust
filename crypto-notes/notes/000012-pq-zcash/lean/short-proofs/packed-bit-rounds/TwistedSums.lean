import Mathlib
open Finset Polynomial
set_option linter.unusedSectionVars false
namespace Skew
open Classical
variable {F : Type*} [Field F]

/-- Ordered product of the automorphisms selected by the bits, first coordinate outermost. -/
def op : List (RingAut F) → List Bool → RingAut F
  | s :: l, b :: j => (if b then s else 1) * op l j
  | _, _ => 1

/-- Twisted sum: the product of the binomials 1 + t s, first factor outermost, applied to a table. -/
def tw : List (RingAut F × F) → (List Bool → F) → F
  | [], U => U []
  | p :: l, U => tw l (fun j => U (false :: j)) + p.2 * p.1 (tw l (fun j => U (true :: j)))

/-- The prover's table after one round with challenge r; l lists the remaining automorphisms. -/
def fold (l : List (RingAut F)) (r : F) (U : List Bool → F) : List Bool → F :=
  fun j => U (false :: j) + (op l j)⁻¹ r * U (true :: j)

theorem tw_add (l : List (RingAut F × F)) (U V : List Bool → F) :
    tw l (fun j => U j + V j) = tw l U + tw l V := by
  induction l generalizing U V with
  | nil => rfl
  | cons p l ih => simp only [tw, ih, map_add]; ring

theorem tw_smul (l : List (RingAut F × F)) (r : F) (U : List Bool → F) :
    tw l (fun j => (op (l.map Prod.fst) j)⁻¹ r * U j) = r * tw l U := by
  induction l generalizing U r with
  | nil => rfl
  | cons p l ih =>
    have h0 : ∀ j, (op (List.map Prod.fst (p :: l)) (false :: j))⁻¹ r = (op (l.map Prod.fst) j)⁻¹ r := fun j => rfl
    have h1 : ∀ j, (op (List.map Prod.fst (p :: l)) (true :: j))⁻¹ r = (op (l.map Prod.fst) j)⁻¹ (p.1⁻¹ r) := fun j => rfl
    have h2 : p.1 (p.1⁻¹ r) = r := p.1.apply_symm_apply r
    simp only [tw, h0, h1, ih, map_mul, h2]; ring

/-- Folding at r turns the twisted sum into the sum over the zero half plus r times the sum over the one half. -/
theorem tw_fold (l : List (RingAut F × F)) (r : F) (U : List Bool → F) :
    tw l (fold (l.map Prod.fst) r U) = tw l (fun j => U (false :: j)) + r * tw l (fun j => U (true :: j)) := by
  unfold fold; rw [tw_add, tw_smul]

/-- The single table entry left after all rounds; the pairs are (automorphism, challenge). -/
def foldAll : List (RingAut F × F) → (List Bool → F) → F
  | [], U => U []
  | p :: l, U => foldAll l (fold (l.map Prod.fst) p.2 U)

theorem tw_snoc (l : List (RingAut F × F)) (p : RingAut F × F) (U : List Bool → F) :
    tw (l ++ [p]) U = tw l (fun j => U (j ++ [false]) + p.2 * p.1 (U (j ++ [true]))) := by
  induction l generalizing U with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, tw, ih]

def dual (l : List (RingAut F × F)) : List (RingAut F × F) := (l.map fun p => (p.1⁻¹, p.2)).reverse

/-- What is left is a twisted sum for the reversed list of inverses. -/
theorem foldAll_eq (l : List (RingAut F × F)) (U : List Bool → F) :
    foldAll l U = tw (dual l) (fun j => op (l.map Prod.fst) j.reverse (U j.reverse)) := by
  induction l generalizing U with
  | nil => rfl
  | cons p l ih =>
    have hd : dual (p :: l) = dual l ++ [(p.1⁻¹, p.2)] := by simp [dual]
    rw [foldAll, ih, hd, tw_snoc]
    congr 1; funext j
    have h0 : ∀ k x, op (List.map Prod.fst (p :: l)) (false :: k) x = op (l.map Prod.fst) k x := fun _ _ => rfl
    have h1 : ∀ k x, op (List.map Prod.fst (p :: l)) (true :: k) x = p.1 (op (l.map Prod.fst) k x) := fun _ _ => rfl
    have h2 : ∀ x, p.1⁻¹ (p.1 x) = x := p.1.symm_apply_apply
    have h3 : ∀ (a : RingAut F) x, a (a⁻¹ x) = x := fun a => a.apply_symm_apply
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, h0, h1, h2, fold, map_add, map_mul, h3]

theorem op_snoc (l : List (RingAut F)) (j : List Bool) (h : j.length = l.length) (s : RingAut F) (b : Bool) :
    op (l ++ [s]) (j ++ [b]) = op l j * (if b then s else 1) := by
  induction l generalizing j with
  | nil => cases j with
    | nil => simp [op]
    | cons _ _ => simp at h
  | cons a l ih => cases j with
    | nil => simp at h
    | cons c j => simp only [List.cons_append, op, ih j (by simpa using h), mul_assoc]

/-- The ordered product for the reversed list of inverses at the reversed bits is the inverse of the original product. -/
theorem op_dual (l : List (RingAut F)) (j : List Bool) (h : j.length = l.length) :
    op (l.map fun s => s⁻¹).reverse j.reverse = (op l j)⁻¹ := by
  induction l generalizing j with
  | nil => cases j <;> simp [op]
  | cons a l ih => cases j with
    | nil => simp at h
    | cons c j =>
      have hl : j.length = l.length := by simpa using h
      simp only [List.map_cons, List.reverse_cons]
      rw [op_snoc _ _ (by simpa using hl), ih j hl]
      cases c <;> simp [op]

/-- The dual table: index bits reversed, each entry's own automorphism applied. -/
def dualTable (l : List (RingAut F)) (U : List Bool → F) : List Bool → F := fun j => op l j.reverse (U j.reverse)

theorem dual_dual (l : List (RingAut F × F)) : dual (dual l) = l := by
  simp [dual, List.map_reverse, Function.comp_def]

theorem dualTable_dualTable (l : List (RingAut F × F)) (U : List Bool → F) (j : List Bool) (h : j.length = l.length) :
    dualTable ((dual l).map Prod.fst) (dualTable (l.map Prod.fst) U) j = U j := by
  have e : (dual l).map Prod.fst = ((l.map Prod.fst).map fun s => s⁻¹).reverse := by
    simp [dual, List.map_reverse, Function.comp_def]
  simp only [dualTable, List.reverse_reverse, e]
  rw [op_dual _ _ (by simpa using h)]
  exact (op (l.map Prod.fst) j).symm_apply_apply _

/-- The index j < 2^k as its list of k bits, lowest first. -/
def bitsOf : (k : ℕ) → ℕ → List Bool
  | 0, _ => []
  | k + 1, j => (j % 2 == 1) :: bitsOf k (j / 2)

theorem sum_two_pow {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ j ∈ range (2 ^ (k + 1)), f j = ∑ j ∈ range (2 ^ k), f (2 * j) + ∑ j ∈ range (2 ^ k), f (2 * j + 1) := by
  rw [pow_succ, mul_comm, ← sum_add_distrib]
  generalize 2 ^ k = n
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem bitsOf_even (k j : ℕ) : bitsOf (k + 1) (2 * j) = false :: bitsOf k j := by
  simp [bitsOf]
theorem bitsOf_odd (k j : ℕ) : bitsOf (k + 1) (2 * j + 1) = true :: bitsOf k j := by
  have : (2 * j + 1) / 2 = j := by omega
  simp [bitsOf, this]

/-- The page's psi_j: the product, over the set bits b of j, of the twist at b under the automorphisms of the bits below b. -/
def psi (l : List (RingAut F × F)) (j : List Bool) : F :=
  ∏ b : Fin l.length, if j.getD b false then op ((l.map Prod.fst).take b) j l[b].2 else 1

/-- The page's phi_j: the product, over the set bits b of j, of the challenge at b under the inverse of the automorphisms of the bits above b. -/
def phi (l : List (RingAut F × F)) (j : List Bool) : F :=
  ∏ b : Fin l.length, if j.getD b false then (op ((l.map Prod.fst).drop (b + 1)) (j.drop (b + 1)))⁻¹ l[b].2 else 1

theorem psi_false (p : RingAut F × F) (l : List (RingAut F × F)) (j : List Bool) : psi (p :: l) (false :: j) = psi l j := by
  unfold psi
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  simp [op]

theorem psi_true (p : RingAut F × F) (l : List (RingAut F × F)) (j : List Bool) :
    psi (p :: l) (true :: j) = p.2 * p.1 (psi l j) := by
  unfold psi
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ, map_prod]
  congr 1
  refine prod_congr rfl fun b _ => ?_
  simp only [Fin.val_succ, List.getD_cons_succ, List.map_cons, List.take_succ_cons, op, if_true]
  split_ifs
  · rfl
  · simp

theorem phi_cons (p : RingAut F × F) (l : List (RingAut F × F)) (e : Bool) (j : List Bool) :
    phi (p :: l) (e :: j) = (if e then (op (l.map Prod.fst) j)⁻¹ p.2 else 1) * phi l j := by
  unfold phi
  simp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  congr 1

/-- The twisted sum in the closed form that the page takes as its definition. -/
theorem tw_closed (l : List (RingAut F × F)) (U : List Bool → F) :
    tw l U = ∑ j ∈ range (2 ^ l.length), psi l (bitsOf l.length j) *
      op (l.map Prod.fst) (bitsOf l.length j) (U (bitsOf l.length j)) := by
  induction l generalizing U with
  | nil => simp [tw, psi, bitsOf, op]
  | cons p l ih =>
    rw [tw, ih, ih, List.length_cons, sum_two_pow, map_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [bitsOf_even, psi_false]; rfl
    · refine sum_congr rfl fun j _ => ?_
      rw [bitsOf_odd, psi_true, map_mul, mul_assoc]; rfl

/-- The entry left after all rounds is linear in the table, with the weights phi_j. -/
theorem foldAll_closed (l : List (RingAut F × F)) (U : List Bool → F) :
    foldAll l U = ∑ j ∈ range (2 ^ l.length), phi l (bitsOf l.length j) * U (bitsOf l.length j) := by
  induction l generalizing U with
  | nil => simp [foldAll, phi, bitsOf]
  | cons p l ih =>
    rw [foldAll, ih, List.length_cons, sum_two_pow, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [bitsOf_even, bitsOf_odd, phi_cons, phi_cons]
    simp only [fold, if_true, Bool.false_eq_true, if_false]; ring

/-- The verifier's claimed value after single rounds on the list l. The prover Y sees the challenges so far. -/
def claimAll : (l : List (RingAut F × F)) → (List F → F) → (Fin l.length → F) → F → F
  | [], _, _, c => c
  | p :: l, Y, r, c => claimAll l (fun h => Y (r 0 :: h)) (Fin.tail r) (c - p.2 * p.1 (Y []) + r 0 * Y [])

/-- The list of automorphisms, each paired with its challenge. -/
def withCoins : (l : List (RingAut F × F)) → (Fin l.length → F) → List (RingAut F × F)
  | [], _ => []
  | p :: l, r => (p.1, r 0) :: withCoins l (Fin.tail r)

theorem withCoins_fst (l : List (RingAut F × F)) (r : Fin l.length → F) : (withCoins l r).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [withCoins, List.map_cons, ih]

/-- All single rounds on the list l, completeness: one prover keeps a true claim true under all challenges. -/
theorem rounds_complete (l : List (RingAut F × F)) (k : F) (U : List Bool → F) :
    ∃ Y : List F → F, ∀ r, claimAll l Y r (k + tw l U) = k + foldAll (withCoins l r) U := by
  induction l generalizing U with
  | nil => exact ⟨fun _ => 0, fun _ => rfl⟩
  | cons p l ih =>
    choose Y hY using fun a => ih (fold (l.map Prod.fst) a U)
    refine ⟨fun h => match h with | [] => tw l fun j => U (true :: j) | a :: h => Y a h, fun r => ?_⟩
    simp only [claimAll, withCoins, foldAll, withCoins_fst]
    rw [← hY (r 0) (Fin.tail r), tw_fold]
    congr 1
    simp only [tw]; ring

variable [Fintype F]

theorem quad_roots (a b c : F) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : #{r : F | a + r * b + r ^ 2 * c = 0} ≤ 2 := by
  have hp : (C c * X ^ 2 + C b * X + C a : F[X]) ≠ 0 := by
    intro e
    have e0 := congrArg (coeff · 0) e
    have e1 := congrArg (coeff · 1) e
    have e2 := congrArg (coeff · 2) e
    simp [coeff_X, coeff_C] at e0 e1 e2
    exact h ⟨e0, e1, e2⟩
  refine (card_le_degree_of_subset_roots (p := C c * X ^ 2 + C b * X + C a) ?_).trans natDegree_quadratic_le
  intro r hr
  simp only [mem_val, mem_filter, mem_univ, true_and] at hr
  rw [mem_roots hp]; simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination hr

variable {O : Type*} [Fintype O]

/-- Batched round. Objects o share the automorphisms s, l and have their own twists, coefficients, tables.
The round identity holds for every challenge r. -/
theorem batched_identity (s : RingAut F) (l : List (RingAut F)) (L : O → List (RingAut F × F)) (hL : ∀ o, (L o).map Prod.fst = l)
    (g t : O → F) (U : O → List Bool → F) (r : F) :
    ∑ o, (g o + r * s⁻¹ (g o * t o)) * tw (L o) (fold l r (U o)) =
      (∑ o, g o * tw ((s, t o) :: L o) (U o)) - s (∑ o, s⁻¹ (g o * t o) * tw (L o) (fun j => U o (true :: j)))
      + r * (∑ o, (g o * tw (L o) (fun j => U o (true :: j)) + s⁻¹ (g o * t o) * tw (L o) (fun j => U o (false :: j))))
      + r ^ 2 * ∑ o, s⁻¹ (g o * t o) * tw (L o) (fun j => U o (true :: j)) := by
  have h3 : ∀ x, s (s⁻¹ x) = x := s.apply_symm_apply
  rw [map_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [← hL o, tw_fold, map_mul s, h3]; simp only [tw]; ring

theorem batched_sound (s : RingAut F) (l : List (RingAut F)) (L : O → List (RingAut F × F)) (hL : ∀ o, (L o).map Prod.fst = l)
    (g t : O → F) (U : O → List Bool → F) (k c Y Z : F) (hc : c ≠ k + ∑ o, g o * tw ((s, t o) :: L o) (U o)) :
    #{r : F | c - s Y + r * Z + r ^ 2 * Y = k + ∑ o, (g o + r * s⁻¹ (g o * t o)) * tw (L o) (fold l r (U o))} ≤ 2 := by
  simp only [batched_identity s l L hL]
  generalize (∑ o, g o * tw ((s, t o) :: L o) (U o)) = c0 at *
  generalize (∑ o, s⁻¹ (g o * t o) * tw (L o) (fun j => U o (true :: j))) = Y0
  generalize (∑ o, (g o * tw (L o) (fun j => U o (true :: j)) + s⁻¹ (g o * t o) * tw (L o) (fun j => U o (false :: j)))) = Z0
  refine le_trans (card_le_card ?_) (quad_roots (c - k - c0 - s (Y - Y0)) (Z - Z0) (Y - Y0) ?_)
  · intro r hr
    simp only [mem_filter, mem_univ, true_and, map_sub] at hr ⊢
    linear_combination hr
  · rintro ⟨h1, -, h2⟩
    rw [h2, map_zero] at h1; exact hc (by linear_combination h1)

/-- One object, one element. -/
theorem single_complete (s : RingAut F) (t r : F) (L : List (RingAut F × F)) (U : List Bool → F) :
    tw ((s, t) :: L) U - t * s (tw L fun j => U (true :: j)) + r * (tw L fun j => U (true :: j)) = tw L (fold (L.map Prod.fst) r U) := by
  rw [tw_fold]; simp only [tw]; ring

theorem single_sound (s : RingAut F) (t k c Y : F) (L : List (RingAut F × F)) (U : List Bool → F) (hc : c ≠ k + tw ((s, t) :: L) U) :
    #{r : F | c - t * s Y + r * Y = k + tw L (fold (L.map Prod.fst) r U)} ≤ 1 := by
  simp only [← single_complete s t]
  generalize (tw L fun j => U (true :: j)) = Y0
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  by_contra hab
  have : (a - b) * (Y - Y0) = 0 := by linear_combination ha - hb
  have hY : Y = Y0 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab))
  subst hY; exact hc (by linear_combination ha)

/-- All single rounds on l, soundness: a false claim survives for at most a (length of l)/|F| fraction of the challenges. -/
theorem rounds_sound (l : List (RingAut F × F)) (k c : F) (U : List Bool → F) (Y : List F → F) (hc : c ≠ k + tw l U) :
    #{r : Fin l.length → F | claimAll l Y r c = k + foldAll (withCoins l r) U} * Fintype.card F
      ≤ l.length * Fintype.card F ^ l.length := by
  induction l generalizing U Y c with
  | nil => simp [claimAll, withCoins, foldAll]; exact hc
  | cons p l ih =>
    set q := Fintype.card F
    have h1 := single_sound p.1 p.2 k c (Y []) l U hc
    set bad := ({r : F | c - p.2 * p.1 (Y []) + r * Y [] = k + tw l (fold (l.map Prod.fst) r U)} : Finset F)
    have e : #{r : Fin (l.length + 1) → F | claimAll (p :: l) Y r c = k + foldAll (withCoins (p :: l) r) U}
        = ∑ a : F, #{r : Fin l.length → F | claimAll l (fun h => Y (a :: h)) r (c - p.2 * p.1 (Y []) + a * Y [])
            = k + foldAll (withCoins l r) (fold (l.map Prod.fst) a U)} := by
      simp only [card_filter]
      rw [← (Fin.consEquiv fun _ => F).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => ?_
      simp [claimAll, withCoins, foldAll, withCoins_fst, Fin.consEquiv]
    show #{r : Fin (l.length + 1) → F | claimAll (p :: l) Y r c = k + foldAll (withCoins (p :: l) r) U} * q
      ≤ (l.length + 1) * q ^ (l.length + 1)
    rw [e, sum_mul]
    calc _ ≤ ∑ a : F, ((if a ∈ bad then q ^ (l.length + 1) else 0) + l.length * q ^ l.length) := by
          refine sum_le_sum fun a _ => ?_
          split_ifs with ha
          · refine le_add_right ?_
            rw [pow_succ]
            exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp [q]))
          · rw [zero_add]
            exact ih _ _ _ (by simpa [bad] using ha)
      _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, smul_eq_mul, smul_eq_mul]
          have := Nat.mul_le_mul_right (q ^ (l.length + 1)) h1
          rw [pow_succ] at *
          nlinarith

/-- The bound of one is attained: for every false claim some message passes at exactly one challenge. -/
theorem single_attained (s : RingAut F) (t k c : F) (L : List (RingAut F × F)) (U : List Bool → F) :
    ∃ Y r : F, c - t * s Y + r * Y = k + tw L (fold (L.map Prod.fst) r U) := by
  refine ⟨(tw L fun j => U (true :: j)) + 1, k + tw ((s, t) :: L) U - c + t, ?_⟩
  rw [← single_complete s t, map_add, map_one]; ring

section Squaring
variable [CharP F 2]

/-- Lemma 2, plain round on g = g0 + g1 Y + g2 Y^2, whose true claim is g(0) + g(1) = g1 + g2. -/
theorem plain_round (g0 g1 g2 : F) : (∀ r, g0 + r * ((g1 + g2) + g2) + r ^ 2 * g2 = g0 + g1 * r + g2 * r ^ 2) ∧
    ∀ c h0 h2, c ≠ g1 + g2 → #{r : F | h0 + r * (c + h2) + r ^ 2 * h2 = g0 + g1 * r + g2 * r ^ 2} ≤ 2 := by
  have h : (2 : F) = 0 := CharTwo.two_eq_zero
  refine ⟨fun r => by linear_combination (r * g2) * h, fun c h0 h2 hc => ?_⟩
  refine le_trans (card_le_card fun r hr => ?_) (quad_roots (h0 - g0) (c + h2 - g1) (h2 - g2) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢; linear_combination hr
  · rintro ⟨-, a, b⟩; exact hc (by linear_combination a - b - g2 * h)

/-- Lemma 2, weighted round, whose true claim is (1 + a) g(0) + a g(1) = g0 + a (g1 + g2). -/
theorem weighted_round (a g0 g1 g2 : F) :
    (∀ r, g0 + a * (g1 + g2) + ((a + r) * g1 + (a + r ^ 2) * g2) = g0 + g1 * r + g2 * r ^ 2) ∧
    ∀ c h1 h2, c ≠ g0 + a * (g1 + g2) → #{r : F | c + ((a + r) * h1 + (a + r ^ 2) * h2) = g0 + g1 * r + g2 * r ^ 2} ≤ 2 := by
  have h : (2 : F) = 0 := CharTwo.two_eq_zero
  refine ⟨fun r => by linear_combination (a * (g1 + g2)) * h, fun c h1 h2 hc => ?_⟩
  refine le_trans (card_le_card fun r hr => ?_) (quad_roots (c + a * (h1 + h2) - g0) (h1 - g1) (h2 - g2) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢; linear_combination hr
  · rintro ⟨x, y, z⟩; exact hc (by linear_combination x - a * y - a * z - a * (g1 + g2) * h)

/-- Squaring, as an automorphism of a finite field of characteristic 2. -/
noncomputable def sq : RingAut F := frobeniusEquiv F 2

/-- The list sigma^(2^b), sigma^(2^(b+1)), ... of length k, with all twists 1. -/
noncomputable def down : (k b : ℕ) → List (RingAut F × F)
  | 0, _ => []
  | k + 1, b => (sq ^ 2 ^ b, 1) :: down k (b + 1)

theorem sq_pow (n : ℕ) (x : F) : (sq ^ n : RingAut F) x = x ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show sq ((sq ^ n : RingAut F) x) = _
    rw [ih]
    show (x ^ 2 ^ n) ^ 2 = _
    rw [← pow_mul, ← pow_succ]

theorem tw_down (k b : ℕ) (U : List Bool → F) :
    tw (down k b) U = ∑ j ∈ range (2 ^ k), U (bitsOf k j) ^ 2 ^ (2 ^ b * j) := by
  induction k generalizing U b with
  | zero => simp [down, tw, bitsOf]
  | succ k ih =>
    rw [down, tw, ih, ih, sum_two_pow, map_sum, one_mul]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [bitsOf_even, pow_succ, mul_assoc]
    · refine sum_congr rfl fun j _ => ?_
      rw [bitsOf_odd, sq_pow, ← pow_mul, ← pow_add]
      congr 2; ring
end Squaring

noncomputable instance : Fintype (GaloisField 2 192) := Fintype.ofFinite _

/-- The page's parameters: in the field with 2^192 elements, six single rounds let a false claim about
the sum of sigma^j(U_j), j < 64, survive with probability at most 6/2^192. -/
theorem six_rounds (k c : GaloisField 2 192) (U : List Bool → GaloisField 2 192) (Y : List (GaloisField 2 192) → GaloisField 2 192)
    (hc : c ≠ k + ∑ j ∈ range 64, U (bitsOf 6 j) ^ 2 ^ j) :
    #{r : Fin 6 → GaloisField 2 192 | claimAll (down 6 0) Y r c = k + foldAll (withCoins (down 6 0) r) U} * 2 ^ 192
      ≤ 6 * Fintype.card (Fin 6 → GaloisField 2 192) := by
  have hq : Fintype.card (GaloisField 2 192) = 2 ^ 192 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 192 (by norm_num)
  have := rounds_sound (down 6 0) k c U Y (by rw [tw_down]; simpa using hc)
  rw [Fintype.card_fun, Fintype.card_fin]
  nth_rewrite 1 [hq] at this
  exact this

#print axioms foldAll_eq
#print axioms tw_closed
#print axioms foldAll_closed
#print axioms rounds_complete
#print axioms rounds_sound
#print axioms single_attained
#print axioms six_rounds
#print axioms plain_round
#print axioms weighted_round
#print axioms dual_dual
#print axioms dualTable_dualTable
#print axioms batched_identity
#print axioms batched_sound
#print axioms single_complete
#print axioms single_sound
end Skew

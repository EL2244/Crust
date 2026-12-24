import Mathlib
import Shared.Algebra.MvPolynomial.Multilinear
import Shared.ProofSystems.Algebraic.SimulatesResolution
import Shared.ProofSystems.Algebraic.Soundness
import Shared.ProofSystems.CuttingPlanes.Basic
import Shared.ProofSystems.Derivation.Cost
import Shared.ProofSystems.LovaszSchrijver.Basic

/-!
# Tests of the proof systems on inequalities and polynomials

This file tests `CuttingPlanes`, `LovaszSchrijver`, `Nullstellensatz`, `PolynomialCalculus` and `SumOfSquares`. It works out the
textbook cuts, gives refutations of the pigeonhole principle of polynomial length or size, shows that equality at every assignment
is equality modulo the Boolean axioms, and compares the degrees of Nullstellensatz and polynomial calculus.
-/

noncomputable section

namespace ProofSystems.Sanity.ProofSystemsPolynomials

open MvPolynomial

/-! ## Cutting planes -/

section
open CuttingPlanes
variable {V : Type} [Fintype V] [DecidableEq V] {Φ : CNF V}

/-- The division rule rounds up, also for negative bounds. -/
theorem divide_eq_ceil (b : ℤ) {c : ℤ} (hc : 0 < c) : (b + c - 1) / c = ⌈(b : ℚ) / c⌉ := by
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have low := Int.ediv_mul_le (b + c - 1) hc.ne'
  have high := Int.lt_ediv_add_one_mul_self (b + c - 1) hc
  refine (Int.ceil_eq_iff.2 ⟨(lt_div_iff₀ hc').2 ?_, (div_le_iff₀ hc').2 ?_⟩).symm
  · exact_mod_cast (by nlinarith : ((b + c - 1) / c - 1) * c < b)
  · exact_mod_cast (by nlinarith : b ≤ (b + c - 1) / c * c)

/-- Any line `0 ≥ b` with `b > 0` is one step away from `0 ≥ 1`. -/
theorem contradiction_of_pos {b : ℤ} (hb : 0 < b) : Infers Φ [⟨fun _ => 0, b⟩] contradiction := by
  have := Infers.divide (Φ := Φ) (fun _ => 0) b hb
  have one : (b + b - 1) / b = 1 := by
    rw [show b + b - 1 = b - 1 + 1 * b by ring, Int.add_mul_ediv_right _ _ hb.ne', Int.ediv_eq_zero_of_lt] <;> omega
  simpa [one, contradiction] using this

/-- A Chvátal–Gomory cut of two lines, with any nonnegative multipliers, is a single step of the semantic system. So lower
bounds for that system cover the form of cutting planes that combines two lines and rounds in one step. -/
theorem cut_is_semantic (I J K : Inequality V) {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (coeff : ∀ v, c * K.coeff v = a * I.coeff v + b * J.coeff v)
    (bound : K.bound = ⌈((a * I.bound + b * J.bound : ℤ) : ℚ) / c⌉) : SemanticInfers Φ [I, J] K := by
  refine .implied fun x hI hJ => ?_
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have sum : (∑ v, K.coeff v * (x v).toInt) * c = a * ∑ v, I.coeff v * (x v).toInt + b * ∑ v, J.coeff v * (x v).toInt := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by linear_combination (x v).toInt * coeff v
  rw [Inequality.Holds, bound, Int.ceil_le, div_le_iff₀ hc']
  have : a * I.bound + b * J.bound ≤ (∑ v, K.coeff v * (x v).toInt) * c :=
    sum ▸ add_le_add (mul_le_mul_of_nonneg_left hI ha) (mul_le_mul_of_nonneg_left hJ hb)
  exact_mod_cast this

/-- The textbook cut: the edges of a triangle give `x + y + z ≥ 2` in six lines, which the point `(½, ½, ½)` violates. -/
theorem triangle_cut : ∃ lines, Derivation (Infers ([[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2, true)]] :
    CNF (Fin 3))) lines ∧ ⟨fun _ => 1, 2⟩ ∈ lines ∧ lines.length = 6 := by
  set Φ : CNF (Fin 3) := [[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2, true)]]
  have given (C) (hC : C ∈ Φ) (I) (e : ofClause C = I) : Infers Φ [] I := e ▸ .given (.clause hC)
  have same {I J : Inequality (Fin 3)} (h : (∀ v, I.coeff v = J.coeff v) ∧ I.bound = J.bound) : I = J :=
    Inequality.ext (funext h.1) h.2
  have add (I J K) (e : (⟨fun v => I.coeff v + J.coeff v, I.bound + J.bound⟩ : Inequality (Fin 3)) = K) :
    Infers Φ [I, J] K := e ▸ .add I J
  refine ⟨[⟨fun _ => 1, 2⟩, ⟨fun _ => 2 * 1, 3⟩, ⟨![1, 2, 1], 2⟩, ⟨![1, 0, 1], 1⟩, ⟨![0, 1, 1], 1⟩, ⟨![1, 1, 0], 1⟩], ?_,
    .head _, rfl⟩
  refine .cons (.cons (.cons (.cons (.cons (.cons .nil
    (given [(0, true), (1, true)] (by simp [Φ]) _ (same (by decide))) (by simp))
    (given [(1, true), (2, true)] (by simp [Φ]) _ (same (by decide))) (by simp))
    (given [(0, true), (2, true)] (by simp [Φ]) _ (same (by decide))) (by simp))
    (add ⟨![1, 1, 0], 1⟩ ⟨![0, 1, 1], 1⟩ _ (same (by decide))) (by simp))
    (add ⟨![1, 2, 1], 2⟩ ⟨![1, 0, 1], 1⟩ _ (same (by decide))) (by simp))
    (.divide (fun _ => 1) 3 (c := 2) (by decide)) (by simp)

end

open CuttingPlanes in
/-- The semantic rule does more in one step. From `2x + y ≥ 2` it infers `x ≥ 1`, which no syntactic rule does. -/
theorem semantic_step_is_stronger :
    let I : Inequality (Fin 2) := ⟨![2, 1], 2⟩
    let J : Inequality (Fin 2) := ⟨![1, 0], 1⟩
    SemanticInfers [] [I, I] J ∧ ¬Infers [] [I, I] J ∧ ¬Infers [] [I] J := by
  intro I J
  refine ⟨.implied (by unfold Inequality.Holds; decide), fun h => ?_, fun h => ?_⟩
  · generalize hp : [I, I] = ps at h
    generalize hJ : J = K at h
    cases h with
    | add A B =>
      obtain ⟨rfl, rfl⟩ : I = A ∧ I = B := by simpa using hp
      exact absurd (congrArg Inequality.bound hJ) (by decide)
    | _ => simp at hp
  · generalize hp : [I] = ps at h
    generalize hJ : J = K at h
    cases h with
    | multiply A hc =>
      obtain rfl : I = A := by simpa using hp
      have := congrArg Inequality.bound hJ
      simp only [I, J] at this
      omega
    | @divide a b c hc =>
      have h₁ := congrArg (fun L : Inequality (Fin 2) => L.coeff 1) (List.head_eq_of_cons_eq hp)
      have h₂ := congrArg (fun L : Inequality (Fin 2) => L.coeff 1) hJ
      simp [I, J] at h₁ h₂
      rw [← h₂] at h₁
      simp at h₁
    | _ => simp at hp

section
open CuttingPlanes
variable {V : Type} [Fintype V] [DecidableEq V] {Φ : CNF V}

/-- The inequality can be added to any cutting planes derivation in `c` lines. -/
abbrev CPDerives (Φ : CNF V) (a : V → ℤ) (b : ℤ) (c : ℕ) : Prop :=
  ∀ given, DerivableAtCost (Infers Φ) (fun _ => 1) given ⟨a, b⟩ c

/-- Two derived lines are added. -/
theorem CPDerives.add {a a' a'' : V → ℤ} {b b' b'' : ℤ} {c c' : ℕ} (h : CPDerives Φ a b c) (h' : CPDerives Φ a' b' c')
    (ha : ∀ v, a v + a' v = a'' v) (hb : b + b' = b'') : CPDerives Φ a'' b'' (c + (c' + 1)) := fun given => by
  obtain rfl : (fun v => a v + a' v) = a'' := funext ha
  subst hb
  exact .infer₂ (.add ⟨a, b⟩ ⟨a', b'⟩) (h given) (h' given)

/-- The line `0 ≥ -1`. -/
theorem CPDerives.trivial (w : V) : CPDerives Φ (fun _ => 0) (-1) 3 :=
  CPDerives.add (c := 1) (c' := 1) (fun _ => .infer₀ (.given (.nonneg w))) (fun _ => .infer₀ (.given (.le_one w)))
    (fun v => by split <;> rfl) rfl

/-- Many derived lines are added. -/
theorem CPDerives.sum (w : V) {ι : Type} (s : Finset ι) {a : ι → V → ℤ} {b : ℤ} {c : ℕ} (h : ∀ i ∈ s, CPDerives Φ (a i) b c) :
    CPDerives Φ (fun v => ∑ i ∈ s, a i v) (s.card * b) (s.card * (c + 1) + 4) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro given
    simpa using DerivableAtCost.infer₁ (Infers.divide (fun _ => 0) (-1) (c := 2) (by decide)) (CPDerives.trivial w given)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    refine fun given => (((h i (by simp)).add (ih fun j hj => h j (by simp [hj])) ?_ ?_) given).mono (by ring_nf; omega)
    · intro v; rw [Finset.sum_insert hi]
    · push_cast; ring

/-- If no two of the variables are true, then their sum is at most 1. -/
theorem CPDerives.atMostOne (w : V) (S : Finset V) (pairs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → [(u, false), (v, false)] ∈ Φ) :
    CPDerives Φ (fun u => if u ∈ S then -1 else 0) (-1) (5 * S.card ^ 2 + 5 * S.card + 3) := by
  induction S using Finset.induction_on with
  | empty => simpa using CPDerives.trivial w
  | insert v S hv ih =>
    have bound : CPDerives Φ (fun u => if u = v then -1 else 0) (-1) 1 := fun _ => .infer₀ (.given (.le_one v))
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact fun given => by simpa using (bound given).mono (b := 13) (by decide)
    have pos : (0 : ℤ) < S.card := by exact_mod_cast hS.card_pos
    have multiple : CPDerives Φ (fun u => S.card * if u ∈ S then -1 else 0) (S.card * -1)
        (5 * S.card ^ 2 + 5 * S.card + 3 + 1) := fun given =>
      .infer₁ (.multiply ⟨_, _⟩ pos) (ih (fun a ha b hb => pairs a (by simp [ha]) b (by simp [hb])) given)
    have pair (u) (hu : u ∈ S) :
        CPDerives Φ (fun t => (if t = v then -1 else 0) + if t = u then -1 else 0) (-1) 1 := fun _ => by
      have ne : u ≠ v := fun e => hv (e ▸ hu)
      convert DerivableAtCost.infer₀ (weight := fun _ => 1)
        (Infers.given (.clause (pairs u (by simp [hu]) v (by simp) ne))) using 1
      rw [ofClause_cons_false (by simp [ne]), ofClause_cons_false (by simp)]
      simp [ofClause]
    have total : CPDerives Φ (fun u => (S.card + 1) * if u ∈ insert v S then -1 else 0) (-(2 * S.card + 1)) _ :=
      (multiple.add ((CPDerives.sum w S pair).add bound (fun _ => rfl) rfl) (fun u => by
        by_cases e : u = v
        · subst e; simp [hv, Finset.sum_add_distrib]; ring
        · by_cases hu : u ∈ S <;> simp [e, hu, Finset.sum_add_distrib]; ring) (by ring))
    intro given
    have := DerivableAtCost.infer₁ (Infers.divide _ _ (c := S.card + 1) (by omega)) (total given)
    rw [show -(2 * (S.card : ℤ) + 1) + (S.card + 1) - 1 = (S.card + 1) * -1 by ring,
      Int.mul_ediv_cancel_left _ (by omega)] at this
    rw [Finset.card_insert_of_notMem hv]
    exact this.mono (by nlinarith)

/-- **Cutting planes refutes the pigeonhole principle in polynomial length,** which resolution cannot (Haken). -/
theorem cp_pigeonhole (n : ℕ) (Φ : CNF (Fin (n + 2) × Fin (n + 1)))
    (pigeon : ∀ i, ((List.finRange (n + 1)).map fun j => ((i, j), true)) ∈ Φ)
    (hole : ∀ i i' j, i ≠ i' → [((i, j), false), ((i', j), false)] ∈ Φ) :
    ∃ lines, Refutation Φ lines ∧ lines.length ≤ 10 * (n + 2) ^ 3 := by
  have rows (i) (_ : i ∈ Finset.univ) : CPDerives Φ (fun u => if u.1 = i then 1 else 0) 1 1 := fun _ => by
    convert DerivableAtCost.infer₀ (weight := fun _ => 1) (Infers.given (.clause (pigeon i))) using 1
    ext ⟨a, b⟩ <;> simp [ofClause, eq_comm]
  have columns (j) (_ : j ∈ Finset.univ) :
      CPDerives Φ (fun u => if u.2 = j then -1 else 0) (-1) (5 * (n + 2) ^ 2 + 5 * (n + 2) + 3) := by
    have := CPDerives.atMostOne (Φ := Φ) (0, j) (Finset.univ.map ⟨fun i => (i, j), fun _ _ h => by simpa using h⟩) (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ ne
      exact hole i i' j fun e => ne (by rw [e]))
    convert this using 3 with u
    · obtain ⟨a, b⟩ := u
      rw [Finset.mem_map]
      exact ⟨fun e => ⟨a, Finset.mem_univ _, Prod.ext rfl e.symm⟩, fun ⟨_, _, e⟩ => (congrArg Prod.snd e).symm⟩
    all_goals simp
  have total := (CPDerives.sum (0, 0) _ rows).add (.sum (0, 0) _ columns) (a'' := fun _ => 0) (b'' := 1)
    (fun u => by simp) (by simp; ring)
  obtain ⟨lines, hd, -, mem, cost⟩ := total [] [] .nil (by simp)
  refine ⟨lines, ⟨hd, mem⟩, ?_⟩
  rw [sum_map_one] at cost
  simp only [Finset.card_univ, Fintype.card_fin, List.map_nil, List.sum_nil] at cost
  nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

end

/-! ## Lovász–Schrijver -/

section
open LovaszSchrijver
variable {V : Type} [DecidableEq V] {Φ : CNF V}

/-- All the lines of LS₊, and so of LS, have degree at most two. -/
theorem ls_degree_le_two {lines : List (MvPolynomial V ℝ)} (h : Derivation (InfersPlus Φ) lines) :
    ∀ f ∈ lines, f.totalDegree ≤ 2 := by
  have square (v : V) : (X v ^ 2 : MvPolynomial V ℝ).totalDegree ≤ 2 := (totalDegree_X_pow v 2).le
  have single (v : V) : (X v : MvPolynomial V ℝ).totalDegree ≤ 2 := (totalDegree_X_le v).trans one_le_two
  refine h.forall_mem fun ps f hr hps => ?_
  cases hr with
  | square hf => exact (totalDegree_pow _ 2).trans (by omega)
  | ls hr =>
    cases hr with
    | clause _ => exact (totalDegree_ofClause _).trans one_le_two
    | bound l => exact (totalDegree_literal l).trans one_le_two
    | sq_ge v => exact totalDegree_sub_le (square v) (single v)
    | sq_le v => exact totalDegree_sub_le (single v) (square v)
    | multiply l hf => exact totalDegree_mul_le (totalDegree_literal l) hf
    | combine terms nonneg =>
      induction terms with
      | nil => simp
      | cons t terms ih =>
        rw [List.map_cons, List.forall_mem_cons] at hps
        exact totalDegree_add_le ((totalDegree_C_mul_le _ _).trans hps.1) (ih (fun t ht => nonneg t (.tail _ ht)) hps.2)

/-- The line `1 ≥ 0`, an axiom for some authors, is the sum of the two bounds on a variable. -/
theorem ls_derives_one (v : V) : Derivation (Infers Φ) [1, literal (v, false), literal (v, true)] :=
  .cons (.cons (.cons .nil (.bound _) (by simp)) (.bound _) (by simp))
    (Infers.sum (ps := [literal (v, false), literal (v, true)]) (by simp [literal])) (List.Subset.refl _)

end

open LovaszSchrijver in
/-- One round of lift and project. From `¬p ∨ q` and `p ∨ q`, six lines give `q - 1 ≥ 0`, which fails at `p = q = 1/2`. -/
theorem ls_cut : ∃ lines, Derivation (Infers [[((0 : Fin 2), false), (1, true)], [(0, true), (1, true)]]) lines ∧
    X 1 - 1 ∈ lines ∧ lines.length = 6 := by
  let Φ : CNF (Fin 2) := [[(0, false), (1, true)], [(0, true), (1, true)]]
  let f : MvPolynomial (Fin 2) ℝ := ofClause [(0, false), (1, true)]
  let g : MvPolynomial (Fin 2) ℝ := ofClause [(0, true), (1, true)]
  have h₁ : Infers Φ [] f := .clause (by simp [Φ])
  have h₂ : Infers Φ [] g := .clause (by simp [Φ])
  have h₃ : Infers Φ [f] (literal (0, true) * f) := .multiply _ (totalDegree_ofClause _)
  have h₄ : Infers Φ [g] (literal (0, false) * g) := .multiply _ (totalDegree_ofClause _)
  have h₅ : Infers Φ [] (X 0 ^ 2 - X 0) := .sq_ge 0
  have h₆ : Infers Φ [literal (0, true) * f, literal (0, false) * g, X 0 ^ 2 - X 0, X 0 ^ 2 - X 0] (X 1 - 1) := by
    refine Infers.sum ?_
    simp [f, g, ofClause, literal]
    ring
  exact ⟨_, (((((Derivation.nil.cons h₁ (by simp)).cons h₂ (by simp)).cons h₃ (by simp)).cons h₄ (by simp)).cons h₅
    (by simp)).cons h₆ (by simp), .head _, rfl⟩

section
open LovaszSchrijver
variable {V : Type} [DecidableEq V] {Φ : CNF V}

/-- The inequality `f ≥ 0` can be added to any LS derivation in `c` lines. -/
abbrev LSDerives (Φ : CNF V) (f : MvPolynomial V ℝ) (c : ℕ) : Prop :=
  ∀ given, DerivableAtCost (Infers Φ) (fun _ => 1) given f c

/-- Two derived lines are added. -/
theorem LSDerives.add {f g h : MvPolynomial V ℝ} {a b : ℕ} (hf : LSDerives Φ f a) (hg : LSDerives Φ g b) (e : f + g = h) :
    LSDerives Φ h (a + (b + 1)) :=
  fun given => .infer₂ (Infers.sum (by simpa using e)) (hf given) (hg given)

/-- Many derived lines are added. -/
theorem LSDerives.sum {ι : Type} (s : Finset ι) {f : ι → MvPolynomial V ℝ} {c : ℕ} (h : ∀ i ∈ s, LSDerives Φ (f i) c) :
    LSDerives Φ (∑ i ∈ s, f i) (s.card * (c + 1) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => by simpa using DerivableAtCost.infer₀ (weight := fun _ => 1) (Infers.sum (ps := []) rfl)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact fun given => (((h i (by simp)).add (ih fun j hj => h j (by simp [hj])) rfl) given).mono (by ring_nf; omega)

/-- If no two of the variables are true, then their sum is at most 1. -/
theorem LSDerives.atMostOne (w : V) (S : Finset V) (pairs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → [(u, false), (v, false)] ∈ Φ) :
    LSDerives Φ (1 - ∑ u ∈ S, X u) (5 * S.card ^ 2 + 3) := by
  induction S using Finset.induction_on with
  | empty =>
    exact LSDerives.add (a := 1) (b := 1) (fun _ => .infer₀ (.bound (w, true))) (fun _ => .infer₀ (.bound (w, false)))
      (by simp [literal])
  | insert v S hv ih =>
    have linear : (1 - ∑ u ∈ S, X u : MvPolynomial V ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun u _ => by simp))
    have first : LSDerives Φ (literal (v, false) * (1 - ∑ u ∈ S, X u)) (5 * S.card ^ 2 + 3 + 1) := fun given =>
      .infer₁ (.multiply _ linear) (ih (fun a ha b hb => pairs a (by simp [ha]) b (by simp [hb])) given)
    have product (u) (hu : u ∈ S) : LSDerives Φ (-(X v * X u)) (1 + 1 + (1 + 1)) := by
      have ne : u ≠ v := fun e => hv (e ▸ hu)
      refine LSDerives.add (f := literal (v, true) * ofClause [(u, false), (v, false)])
        (fun _ => .infer₁ (.multiply _ (totalDegree_ofClause _))
          (.infer₀ (.clause (pairs u (by simp [hu]) v (by simp) ne)))) (fun _ => .infer₀ (.sq_ge v)) ?_
      simp [ofClause, literal, ne]
      ring
    rw [Finset.card_insert_of_notMem hv]
    refine fun given => ((first.add (.sum S product) ?_) given).mono (by nlinarith)
    rw [Finset.sum_insert hv, Finset.sum_neg_distrib, ← Finset.mul_sum]
    simp only [literal, Bool.false_eq_true, ↓reduceIte]
    ring

/-- **LS refutes the pigeonhole principle in polynomial length,** which resolution cannot (Haken). -/
theorem ls_pigeonhole (n : ℕ) (Φ : CNF (Fin (n + 1) × Fin n))
    (pigeon : ∀ i, ((List.finRange n).map fun j => ((i, j), true)) ∈ Φ)
    (hole : ∀ i i' j, i ≠ i' → [((i, j), false), ((i', j), false)] ∈ Φ) :
    ∃ lines, Refutation Φ lines ∧ lines.length ≤ 10 * (n + 1) ^ 3 := by
  have rows (i) (_ : i ∈ Finset.univ) : LSDerives Φ (∑ j, X (i, j) - 1) 1 := fun _ => by
    convert DerivableAtCost.infer₀ (weight := fun _ => 1) (Infers.clause (pigeon i)) using 2
    rw [List.sum_toFinset _ ((List.nodup_finRange n).map fun _ _ h => by simpa using h), List.map_map, Fin.sum_univ_def]
    rfl
  have columns (j) (_ : j ∈ Finset.univ) : LSDerives Φ (1 - ∑ i, X (i, j)) (5 * (n + 1) ^ 2 + 3) := by
    have := LSDerives.atMostOne (Φ := Φ) (0, j) (Finset.univ.map ⟨fun i => (i, j), fun _ _ h => by simpa using h⟩) (by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ ne
      exact hole i i' j fun e => ne (by rw [e]))
    rw [Finset.sum_map, Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have total := (LSDerives.sum _ rows).add (.sum _ columns) (h := -1) (by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm]
    push_cast
    ring)
  obtain ⟨lines, hd, -, mem, cost⟩ := total [] [] .nil (by simp)
  refine ⟨lines, ⟨hd, mem⟩, ?_⟩
  rw [sum_map_one] at cost
  simp only [Finset.card_univ, Fintype.card_fin, List.map_nil, List.sum_nil] at cost
  nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

end

/-! ## Nullstellensatz, polynomial calculus and sums of squares -/

section
variable {V K : Type} [Field K]

/-- A polynomial vanishes on the cube exactly if it lies in the ideal of the Boolean axioms. -/
theorem mem_booleanIdeal_iff (p : MvPolynomial V K) :
    p ∈ Ideal.span (Set.range fun v => (X v ^ 2 - X v : MvPolynomial V K)) ↔ ∀ x, eval (cubePoint x) p = 0 := by
  set I := Ideal.span (Set.range fun v => (X v ^ 2 - X v : MvPolynomial V K))
  constructor
  · intro hp x
    refine (Ideal.span_le.2 ?_ : I ≤ RingHom.ker (eval (cubePoint x))) hp
    rintro _ ⟨v, rfl⟩
    simp [sq]
  · intro h
    have idem (v : V) (n : ℕ) : Ideal.Quotient.mk I (X v) ^ (n + 1) = Ideal.Quotient.mk I (X v) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, ← map_mul, ← sq]; exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨v, rfl⟩)
    have zero : p.multilinearize = 0 := (isMultilinear_multilinearize p).eq_zero fun x => by
      rw [eval_multilinearize (cubePoint_mul_self x), h]
    have same : Ideal.Quotient.mk I p = Ideal.Quotient.mk I p.multilinearize := by
      conv_lhs => rw [p.as_sum]
      simp only [multilinearize, map_sum, monomial_eq, map_mul, Finsupp.prod, map_prod, map_pow]
      refine Finset.sum_congr rfl fun s _ => congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hi)
      rw [hn, idem]
    rw [← Ideal.Quotient.eq_zero_iff_mem, same, zero, map_zero]

/-- The ideal of the axioms `v² - v` and `v + ¬v - 1`. -/
def twinIdeal (V K : Type) [Field K] : Ideal (MvPolynomial (Literal V) K) :=
  Ideal.span ((Set.range fun v : V => X (v, true) ^ 2 - X (v, true)) ∪ Set.range fun v : V => X (v, true) + X (v, false) - 1)

/-- **Equality modulo the Boolean axioms is equality at every assignment,** also with twin variables. -/
theorem mem_twinIdeal_iff (p : MvPolynomial (Literal V) K) : p ∈ twinIdeal V K ↔ ∀ x, eval (twinPoint x) p = 0 := by
  constructor
  · intro hp x
    refine (Ideal.span_le.2 ?_ : twinIdeal V K ≤ RingHom.ker (eval (twinPoint x))) hp
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩) <;> cases h : x v <;> simp [twinPoint, h]
  · intro h
    let drop : MvPolynomial (Literal V) K →ₐ[K] MvPolynomial V K := aeval fun l => if l.2 then X l.1 else 1 - X l.1
    let back : MvPolynomial V K →ₐ[K] MvPolynomial (Literal V) K := rename (·, true)
    have same : (Ideal.Quotient.mkₐ K (twinIdeal V K)).comp (back.comp drop) = Ideal.Quotient.mkₐ K (twinIdeal V K) := by
      ext ⟨v, _ | _⟩
      · simp only [drop, back, AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
        refine Ideal.Quotient.eq.2 ?_
        have := (twinIdeal V K).neg_mem (Ideal.subset_span (.inr ⟨v, rfl⟩))
        convert this using 1
        simp; ring
      · simp [drop, back]
    have values (x : V → Bool) : (aeval (cubePoint x) : MvPolynomial V K →ₐ[K] K).comp drop = aeval (twinPoint x) := by
      ext ⟨v, _ | _⟩ <;> cases h : x v <;> simp [drop, twinPoint, cubePoint, h]
    have low := (mem_booleanIdeal_iff (drop p)).2 fun x => by
      have := DFunLike.congr_fun (values x) p
      simp only [AlgHom.comp_apply, coe_aeval_eq_eval] at this
      exact this.trans (h x)
    have high : back (drop p) ∈ twinIdeal V K := by
      refine (Ideal.span_le.2 ?_ : _ ≤ (twinIdeal V K).comap back) low
      rintro _ ⟨v, rfl⟩
      exact Ideal.mem_comap.2 (Ideal.subset_span (.inl ⟨v, by simp [back]⟩))
    rw [← Ideal.Quotient.eq_zero_iff_mem] at high ⊢
    exact (DFunLike.congr_fun same p).symm.trans high

/-- Degree 0 refutes nothing, unless one axiom has no root by itself. -/
theorem not_nullstellensatz_zero {Axiom : MvPolynomial V K → Prop} (root : ∀ a, Axiom a → ∃ y, eval y a = 0) :
    ¬Nullstellensatz.RefutableInDegree Axiom 0 := by
  rintro ⟨terms, h, sum⟩
  refine zero_ne_one ((List.sum_eq_zero fun p hp => ?_).symm.trans sum)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  obtain ⟨y, hy⟩ := root _ (h t ht).1
  have constant := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (h t ht).2)
  have value := congrArg (eval y) constant
  rw [map_mul, hy, mul_zero, eval_C] at value
  rw [constant, ← value, map_zero]

open PolynomialCalculus in
/-- The Boolean axiom of a twin variable is not listed, but is derived in six lines. -/
theorem twin_boolean [DecidableEq V] (Φ : CNF V) (v : V) : ∃ lines, Derivation (Infers (Φ.twinEquations K)) lines ∧
    X (v, false) ^ 2 - X (v, false) ∈ lines ∧ lines.length = 6 := by
  let t : MvPolynomial (Literal V) K := X (v, true) + X (v, false) - 1
  let b : MvPolynomial (Literal V) K := X (v, true) ^ 2 - X (v, true)
  let d : MvPolynomial (Literal V) K := C 1 * (X (v, false) * t) + C (-1) * (X (v, true) * t)
  have h₆ : Infers (Φ.twinEquations K) [d, b] (X (v, false) ^ 2 - X (v, false)) := by
    convert Infers.combine (Axiom := Φ.twinEquations K) 1 1 d b using 1
    simp only [d, t, b, map_one, map_neg]
    ring
  exact ⟨_, (((((Derivation.nil.cons (.given (.twin v)) (by simp)).cons (.given (.boolean v)) (by simp)).cons
    (.multiply (v, false) t) (by simp [t])).cons (.multiply (v, true) t) (by simp [t])).cons
    (.combine 1 (-1) (X (v, false) * t) (X (v, true) * t)) (by simp)).cons h₆ (by simp [d, b]), .head _, rfl⟩

variable [DecidableEq V]

/-- A sum-of-squares refutation is the formal identity `∑ Qᵢ² + ∑ P_A m_A + 1 = 0` modulo the Boolean axioms. -/
theorem sumOfSquares_identity_iff (Φ : CNF V) (Q : List (MvPolynomial (Literal V) ℝ))
    (P : Fin Φ.length → MvPolynomial (Literal V) ℝ) :
    (∃ R : SumOfSquares Φ, R.squared = Q ∧ R.multiplier = P) ↔
      (Q.map (· ^ 2)).sum + ∑ j, P j * Clause.twinMonomial ℝ (Φ.get j) + 1 ∈ twinIdeal V ℝ := by
  rw [mem_twinIdeal_iff]
  constructor
  · rintro ⟨R, rfl, rfl⟩ x
    rw [map_add, map_one, show eval (twinPoint x) _ = (-1 : ℝ) from R.identity x, neg_add_cancel]
  · intro h
    refine ⟨⟨Q, P, fun x => ?_⟩, rfl, rfl⟩
    have := h x
    rw [map_add, map_one] at this
    exact eq_neg_of_add_eq_zero_left this

/-- **Nullstellensatz refutes exactly the unsatisfiable CNFs,** over every field. -/
theorem nullstellensatz_refutable_iff (Φ : CNF V) :
    (∃ d, Nullstellensatz.RefutableInDegree (Φ.equations K) d) ↔ ¬Φ.Satisfiable := by
  refine ⟨fun ⟨_, h⟩ ⟨x, hx⟩ => h.sound ⟨_, fun _ hp => hp.eval_eq_zero hx⟩, fun h => ?_⟩
  let J := Ideal.span {p | Φ.equations K p}
  have product : (Φ.map fun A => 1 - Clause.polynomial K A).prod ∈ J := by
    refine Ideal.span_mono ?_ ((mem_booleanIdeal_iff _).2 fun x => ?_)
    · rintro _ ⟨v, rfl⟩; exact CNF.equations.boolean v
    · have : ¬Φ.Holds x := fun hx => h ⟨x, hx⟩
      simp only [CNF.Holds, not_forall] at this
      obtain ⟨A, hA, fails⟩ := this
      rw [map_list_prod]
      refine List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_map_of_mem hA, ?_⟩)
      simp [Clause.eval_polynomial, fails]
  have one : (1 : MvPolynomial V K) ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at product ⊢
    rw [← product, map_list_prod, map_one, List.prod_eq_one]
    simp only [List.forall_mem_map, map_sub, map_one, sub_eq_self, Ideal.Quotient.eq_zero_iff_mem]
    exact fun A hA => Ideal.subset_span (CNF.equations.clause hA)
  obtain ⟨n, f, g, sum⟩ := Submodule.mem_span_set'.1 one
  refine ⟨Finset.univ.sup fun i => (f i * g i).totalDegree, List.ofFn fun i => (f i, (g i).1), ?_, ?_⟩
  · exact List.forall_mem_ofFn_iff.2 fun i => ⟨(g i).2, Finset.le_sup (f := fun i => (f i * g i).totalDegree) (Finset.mem_univ i)⟩
  · rw [List.map_ofFn, List.sum_ofFn]; exact sum

/-- The contradiction `x ∧ ¬x` has Nullstellensatz degree one. -/
theorem nullstellensatz_degree_one :
    IsLeast {d | Nullstellensatz.RefutableInDegree (CNF.equations K [[((), true)], [((), false)]]) d} 1 := by
  have pos : Clause.polynomial K [((), true)] = 1 - X () := by simp [Clause.polynomial]
  have neg : Clause.polynomial K [((), false)] = X () := by simp [Clause.polynomial]
  refine ⟨⟨[(1, 1 - X ()), (1, X ())], ?_, by simp⟩, fun d ⟨terms, hterms, sum⟩ => Nat.pos_of_ne_zero ?_⟩
  · simp only [List.forall_mem_cons, one_mul]
    exact ⟨⟨pos ▸ .clause (by simp), totalDegree_sub_le (by simp) (totalDegree_X_le _)⟩,
      ⟨neg ▸ .clause (by simp), totalDegree_X_le _⟩, by simp⟩
  · rintro rfl
    refine zero_ne_one (α := MvPolynomial Unit K) (sum ▸ (List.sum_eq_zero (List.forall_mem_map.2 fun t ht => ?_)).symm)
    obtain ⟨hax, hd⟩ := hterms t ht
    obtain ⟨x, hx⟩ : ∃ x : Unit → K, eval x t.2 = 0 := by
      generalize t.2 = a at hax
      cases hax with
      | boolean v => exact ⟨0, by simp⟩
      | clause hA =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl
        · exact ⟨1, by simp [pos]⟩
        · exact ⟨0, by simp [neg]⟩
    have const := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hd)
    have := congrArg (eval x) const
    rw [map_mul, hx, mul_zero, eval_C] at this
    rw [const, ← this, map_zero]

omit [DecidableEq V] in
/-- **Polynomial calculus simulates Nullstellensatz in the same degree.** -/
theorem polynomialCalculus_of_nullstellensatz {Axiom : MvPolynomial V K → Prop} {d : ℕ}
    (h : Nullstellensatz.RefutableInDegree Axiom d) : PolynomialCalculus.RefutableInDegree Axiom d := by
  let R := fun ps p => PolynomialCalculus.Infers Axiom ps p ∧ p.totalDegree ≤ d
  let D := fun p => p = 0 ∨ (Derivable R p ∧ p.totalDegree ≤ d)
  have smul (a : K) {p} (hp : D p) : D (C a * p) := by
    rcases hp with rfl | ⟨hp, hd⟩
    · simp [D]
    · have hd' := (totalDegree_C_mul_le a p).trans hd
      exact .inr ⟨.infer (ps := [p, p]) ⟨by simpa using PolynomialCalculus.Infers.combine (Axiom := Axiom) a 0 p p, hd'⟩
        (by simpa), hd'⟩
  have add {p q} (hp : D p) (hq : D q) : D (p + q) := by
    rcases hp with rfl | ⟨hp, dp⟩
    · simpa
    rcases hq with rfl | ⟨hq, dq⟩
    · simpa using .inr ⟨hp, dp⟩
    exact .inr ⟨.infer (ps := [p, q]) ⟨by simpa using PolynomialCalculus.Infers.combine (Axiom := Axiom) 1 1 p q,
      totalDegree_add_le dp dq⟩ (by simp [hp, hq]), totalDegree_add_le dp dq⟩
  have times (a) (ha : Axiom a) (m : Multiset V) (hm : m.card + a.totalDegree ≤ d) :
      D ((m.map X).prod * a) ∧ ((m.map X).prod * a).totalDegree ≤ m.card + a.totalDegree := by
    induction m using Multiset.induction with
    | empty => exact ⟨.inr ⟨.infer (ps := []) ⟨by simpa using .given ha, by simpa using hm⟩ (by simp), by simpa using hm⟩, by simp⟩
    | cons v m ih =>
      rw [Multiset.card_cons] at hm ⊢
      obtain ⟨ih, low⟩ := ih (by omega)
      have low' := totalDegree_mul_le (totalDegree_X_le (R := K) v) low
      rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc]
      refine ⟨?_, by omega⟩
      rcases ih with e | ⟨ih, -⟩
      · simp [D, e]
      · exact .inr ⟨.infer ⟨.multiply v _, by omega⟩ (by simpa using ih), by omega⟩
  have term (q a) (ha : Axiom a) (hd : (q * a).totalDegree ≤ d) : D (q * a) := by
    by_cases zero : q * a = 0
    · exact .inl zero
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul zero) (right_ne_zero_of_mul zero)] at hd
    rw [q.as_sum, Finset.sum_mul]
    refine Finset.sum_induction _ D (fun _ _ => add) (.inl rfl) fun s hs => ?_
    have e : monomial s (q.coeff s) = C (q.coeff s) * (s.toMultiset.map X).prod := by
      rw [monomial_eq, Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index] <;> simp [pow_add]
    rw [e, mul_assoc]
    refine smul _ (times a ha _ ?_).1
    rw [Finsupp.card_toMultiset]
    exact (Nat.add_le_add_right (le_totalDegree hs) _).trans hd
  obtain ⟨terms, hterms, sum⟩ := h
  have one : D 1 := sum ▸ List.sum_induction D (fun _ _ => add) (.inl rfl)
    (List.forall_mem_map.2 fun t ht => term _ _ (hterms t ht).1 (hterms t ht).2)
  obtain ⟨⟨lines, hd, mem⟩, -⟩ := one.resolve_left one_ne_zero
  exact ⟨lines, ⟨hd.mono fun _ _ h => h.1, mem⟩, fun p hp => (hd.exists_premises p hp).elim fun _ h => h.1.2⟩

/-- Polynomial calculus without twins refutes exactly the unsatisfiable CNFs, over every field. -/
theorem polynomialCalculus_refutable_iff (Φ : CNF V) :
    (∃ d, PolynomialCalculus.RefutableInDegree (Φ.equations K) d) ↔ ¬Φ.Satisfiable :=
  ⟨fun ⟨_, _, h, _⟩ => h.unsatisfiable,
    fun h => ((nullstellensatz_refutable_iff Φ).2 h).imp fun _ => polynomialCalculus_of_nullstellensatz⟩

/-- Writing a clause as the inequality `∑ ℓ - 1 ≥ 0` gives nothing more: the left side is a sum of squares with two monomials for
each literal, minus the monomial of the clause. -/
theorem clause_inequality_is_sum_of_squares (A : Clause V) :
    ∃ Q : List (MvPolynomial (Literal V) ℝ), monomialCount Q ≤ 2 * A.length ∧
      (A.map X).sum - 1 - ((Q.map (· ^ 2)).sum - A.twinMonomial ℝ) ∈ twinIdeal V ℝ := by
  simp only [mem_twinIdeal_iff]
  induction A with
  | nil => exact ⟨[], by simp [monomialCount], by simp [Clause.twinMonomial]⟩
  | cons l A ih =>
    obtain ⟨Q, count, value⟩ := ih
    refine ⟨(X l - X l * Clause.twinMonomial ℝ A) :: Q, ?_, fun x => ?_⟩
    · obtain ⟨e, he⟩ : ∃ e, Clause.twinMonomial ℝ A = monomial e 1 := PolynomialCalculus.allFalse_eq_monomial A.toFinset
      have two : (X l - X l * Clause.twinMonomial ℝ A).support.card ≤ 2 := by
        classical
        rw [he, X, monomial_mul_monomial]
        refine (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_)) <;>
          exact Finset.card_le_card support_monomial_subset
      simp only [monomialCount, List.map_cons, List.sum_cons, List.length_cons] at count ⊢
      omega
    · have := value x
      have cons := @Clause.holds_cons V A x l
      simp only [List.map_cons, List.sum_cons, map_sub, map_add, map_pow, map_mul, map_one, eval_X, Clause.eval_twinMonomial,
        twinPoint] at this ⊢
      by_cases h : x l.1 = l.2 <;> by_cases h' : Clause.Holds A x <;>
        simp only [cons, h, h', ↓reduceIte, true_or, false_or] at this ⊢ <;> linarith

/-- With twins the clause `x ∨ y` costs one monomial. -/
theorem monomialCount_clause : monomialCount [Clause.twinMonomial ℚ [((0 : Fin 2), true), (1, true)]] = 1 := by
  classical
  have : Clause.twinMonomial ℚ [((0 : Fin 2), true), (1, true)] = monomial (.single (0, false) 1 + .single (1, false) 1) 1 := by
    simp [Clause.twinMonomial, X, monomial_mul_monomial]
  simp [monomialCount, this, support_monomial]

end

/-- The clauses `x` and `¬x` have a sum-of-squares refutation of size 2: the multipliers of the Boolean axioms are not
counted. -/
theorem sumOfSquares_example : ∃ R : SumOfSquares [[((), true)], [((), false)]], R.size = 2 := by
  refine ⟨⟨[], fun _ => C (-1), fun x => ?_⟩, ?_⟩
  · cases h : x () <;> simp [Fin.sum_univ_two, Clause.twinMonomial, h]
  · have : (C (-1) : MvPolynomial (Literal Unit) ℝ).support.card = 1 := by
      rw [← monomial_zero', support_monomial, ite_eq_right (by norm_num), Finset.card_singleton]
    simp only [SumOfSquares.size, monomialCount, List.nil_append, List.map_ofFn, List.sum_ofFn, Function.comp, this]
    simp

section
variable {V : Type}

/-- Polynomials whose squares add up to `∑ l - 1 + m`, for a clause with literals `l` and monomial `m`. -/
private def clauseSquares : Clause V → List (MvPolynomial (Literal V) ℝ)
  | [] => []
  | l :: A => (X l - X l * (A.map fun u => X (u.1, !u.2)).prod) :: clauseSquares A

/-- **A clause read as an inequality is available too.** The sum of its literals, less 1, is a sum of squares less the monomial
of the clause. -/
private theorem eval_clauseSquares (x : V → Bool) (A : Clause V) :
    eval (twinPoint x) ((clauseSquares A).map (· ^ 2)).sum =
      eval (twinPoint x) ((A.map X).sum - 1 + (A.map fun u => (X (u.1, !u.2) : MvPolynomial (Literal V) ℝ)).prod) := by
  have idem (A : Clause V) : eval (twinPoint x) (A.map fun u => (X (u.1, !u.2) : MvPolynomial (Literal V) ℝ)).prod = 0 ∨
      eval (twinPoint x) (A.map fun u => (X (u.1, !u.2) : MvPolynomial (Literal V) ℝ)).prod = 1 := by
    induction A with
    | nil => simp
    | cons l A ih => by_cases h : x l.1 = !l.2 <;> simp_all [twinPoint]
  induction A with
  | nil => simp [clauseSquares]
  | cons l A ih =>
    obtain ⟨v, b⟩ := l
    simp only [clauseSquares, List.map_cons, List.sum_cons, List.prod_cons, map_add, map_sub, map_mul, map_pow, eval_X, ih,
      map_one]
    rcases idem A with h | h <;> rw [h] <;> cases b <;> cases hv : x v <;> simp [twinPoint, hv] <;> ring

/-- A product of variables is one monomial. -/
private theorem card_support_prod {σ ι : Type} (f : ι → σ) (l : List ι) :
    (l.map fun u => (X (f u) : MvPolynomial σ ℝ)).prod.support.card ≤ 1 := by
  classical
  induction l with
  | nil => simp [← C_1, ← monomial_zero', support_monomial]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    refine (Finset.card_le_card (support_mul _ _)).trans (Finset.card_add_le.trans ?_)
    rwa [support_X, Finset.card_singleton, one_mul]

/-- These squares have two monomials each. -/
private theorem monomialCount_clauseSquares (A : Clause V) : monomialCount (clauseSquares A) ≤ 2 * A.length := by
  classical
  induction A with
  | nil => simp [clauseSquares, monomialCount]
  | cons l A ih =>
    have := card_support_prod (fun u : Literal V => u) [l]
    have := card_support_prod (fun u : Literal V => u) (l :: A.map fun u => (u.1, !u.2))
    have := (Finset.card_le_card (support_sub _ (X l) (X l * (A.map fun u => (X (u.1, !u.2) :
      MvPolynomial (Literal V) ℝ)).prod))).trans (Finset.card_union_le _ _)
    simp only [monomialCount, clauseSquares, List.map_cons, List.sum_cons, List.length_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_map, Function.comp_def] at *
    omega

end

/-- The pigeonhole principle with `n + 1` pigeons and `n` holes. -/
def pigeonhole (n : ℕ) : CNF (Fin (n + 1) × Fin n) :=
  (List.ofFn fun i => List.ofFn fun j => ((i, j), true)) ++
    (List.ofFn fun j => (List.ofFn fun i => ((List.finRange (n + 1)).filter (· ≠ i)).map fun i' =>
      [((i, j), false), ((i', j), false)]).flatten).flatten

/-- **Sum of squares refutes the pigeonhole principle in polynomial size,** which resolution cannot (Haken). -/
theorem sumOfSquares_pigeonhole (n : ℕ) : ∃ R : SumOfSquares (pigeonhole n), R.size ≤ 5 * (n + 1) ^ 3 := by
  let rows := (List.ofFn fun i : Fin (n + 1) => clauseSquares (List.ofFn fun j : Fin n => ((i, j), true))).flatten
  let columns : List (MvPolynomial (Literal (Fin (n + 1) × Fin n)) ℝ) := List.ofFn fun j => 1 - ∑ i, X ((i, j), true)
  refine ⟨⟨rows ++ columns, fun _ => C (-1), fun x => ?_⟩, ?_⟩
  · let y (i j) : ℝ := twinPoint x ((i, j), true)
    have idem (i j) : y i j * y i j = y i j := by by_cases h : x (i, j) = true <;> simp [y, twinPoint, h]
    have clauses : ∑ k, eval (twinPoint x) (Clause.twinMonomial ℝ ((pigeonhole n).get k)) =
        ((pigeonhole n).map fun A => eval (twinPoint x) (Clause.twinMonomial ℝ A)).sum := by
      conv_rhs => rw [← List.ofFn_get (pigeonhole n), List.map_ofFn, List.sum_ofFn]
      rfl
    have row (i : Fin (n + 1)) : eval (twinPoint x) ((clauseSquares (List.ofFn fun j : Fin n => ((i, j), true))).map (· ^ 2)).sum =
        ∑ j, y i j - 1 + eval (twinPoint x) (Clause.twinMonomial ℝ (List.ofFn fun j : Fin n => ((i, j), true))) := by
      rw [eval_clauseSquares, Clause.twinMonomial,
        List.prod_toFinset _ (List.nodup_ofFn.2 fun _ _ h => by simpa using h)]
      simp [List.map_ofFn, List.sum_ofFn, y]
    have column (j : Fin n) : (1 - ∑ i, y i j) ^ 2 = 1 - ∑ i, y i j + ∑ i, (((List.finRange (n + 1)).filter (· ≠ i)).map
        fun i' => eval (twinPoint x) (Clause.twinMonomial ℝ [((i, j), false), ((i', j), false)])).sum := by
      have pairs (i : Fin (n + 1)) : (((List.finRange (n + 1)).filter (· ≠ i)).map fun i' =>
          eval (twinPoint x) (Clause.twinMonomial ℝ [((i, j), false), ((i', j), false)])).sum =
          y i j * ∑ i', y i' j - y i j := by
        rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _),
          show ((List.finRange (n + 1)).filter (· ≠ i)).toFinset = Finset.univ.erase i by ext; simp,
          ← Finset.add_sum_erase _ (y · j) (Finset.mem_univ i), mul_add, idem, add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' hi' => ?_
        have : i ≠ i' := (Finset.ne_of_mem_erase hi').symm
        simp [Clause.twinMonomial, this, y]
      simp only [pairs, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    change eval (twinPoint x) _ = _
    simp only [map_add, map_sum, map_mul, eval_C, ← Finset.mul_sum, clauses]
    simp only [pigeonhole, rows, columns, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten, List.map_ofFn,
      List.sum_ofFn, Function.comp_def, map_add, map_sum, row, map_pow, map_sub, map_one, eval_X, List.map_map]
    simp only [show ∀ i j, twinPoint x ((i, j), true) = y i j from fun _ _ => rfl, column, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm (f := y)]
    push_cast
    ring
  · have one : (C (-1) : MvPolynomial (Literal (Fin (n + 1) × Fin n)) ℝ).support.card = 1 := by
      rw [← monomial_zero', support_monomial, ite_eq_right (by norm_num), Finset.card_singleton]
    have h₁ : monomialCount rows ≤ (n + 1) * (2 * n) := by
      simp only [monomialCount, rows, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
      refine (Finset.sum_le_card_nsmul _ _ (2 * n) fun i _ => ?_).trans (by simp)
      simpa [monomialCount] using monomialCount_clauseSquares (List.ofFn fun j : Fin n => ((i, j), true))
    have h₂ : monomialCount columns ≤ n * (n + 2) := by
      simp only [monomialCount, columns, List.map_ofFn, List.sum_ofFn, Function.comp_def]
      refine (Finset.sum_le_card_nsmul _ _ (n + 2) fun j _ => ?_).trans (by simp)
      refine (Finset.card_le_card (support_sub _ _ _)).trans ((Finset.card_union_le _ _).trans ?_)
      have := card_support_prod (fun u : Literal (Fin (n + 1) × Fin n) => u) []
      have := (Finset.card_le_card (support_sum (s := Finset.univ) (f := fun i : Fin (n + 1) =>
        (X ((i, j), true) : MvPolynomial (Literal (Fin (n + 1) × Fin n)) ℝ)))).trans Finset.card_biUnion_le
      simp only [support_X, Finset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        List.map_nil, List.prod_nil] at *
      omega
    have h₃ : (pigeonhole n).length ≤ n + 1 + n * ((n + 1) * (n + 1)) := by
      simp only [pigeonhole, List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, List.length_map, add_le_add_iff_left]
      refine (Finset.sum_le_card_nsmul _ _ ((n + 1) * (n + 1)) fun j _ => ?_).trans (by simp)
      refine (Finset.sum_le_card_nsmul _ _ (n + 1) fun i _ => ?_).trans (by simp)
      simpa using List.length_filter_le _ (List.finRange (n + 1))
    simp only [SumOfSquares.size, monomialCount, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at *
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

end ProofSystems.Sanity.ProofSystemsPolynomials

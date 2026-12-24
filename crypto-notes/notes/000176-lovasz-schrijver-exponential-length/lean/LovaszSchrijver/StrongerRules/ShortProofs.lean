import LovaszSchrijver.Statements
import LovaszSchrijver.Proofs.Formula
import LovaszSchrijver.StrongerRules.FalseClauses
import LovaszSchrijver.StrongerRules.Integers
import Shared.Algebra.Graphs.Multigraph

/-!
# Stronger rules give short refutations (Proposition 8.1)

The Tseitin formula has a one-sentence refutation: the number of violated vertices is odd, so it is not zero. LS_bc
derives that this number is zero. We write it as `2 (S - a) - 1`, where `S` is a sum of local integer terms, one for each
vertex and each choice of pointers and entries at it. Each of the stronger rules can then finish the argument.
-/

noncomputable section

namespace LSLowerBound
open ProofSystems BranchAndCut Finset

namespace StrongerRules

/-- A CNF has short refutations if its number of false clauses is odd for local reasons. -/
theorem refutes_of_odd {W A : Type} [DecidableEq W] [Fintype A] {Φ : CNF W} {w n : ℕ} {ζ : A → (W → Bool) → ℤ} {a : ℤ}
    (width : Φ.WidthAtMost w) (clauses : Φ.length < n) (terms : ∀ i, LocalTerm w (ζ i)) (few : Fintype.card A < n)
    (odd : ∀ x, falseClauses Φ x = 2 * (∑ i, ζ i x - a : ℤ) - 1) :
    ∀ rule ∈ [RoundAny, MultiplyAny, BranchAny],
      Derives (Step rule Φ (3 * w + 1)) ∅ {fun _ => -1} (((2 * w + 1) * 5 ^ w + 12) * n ^ 2) := by
  have squares {rule} (cases : ArguesByCases (Step rule Φ (3 * w + 1)) (3 * w + 1)) :
      Derives (Step rule Φ (3 * w + 1)) ∅ {fun _ => -1} (((2 * w + 1) * 5 ^ w + 12) * n ^ 2) := by
    -- Add `V² - 1 ≥ 0` and `-V² ≥ 0`.
    have nonzero : Derives (Step rule Φ (3 * w + 1)) ∅ {consecutive ζ univ a} (n * ((2 * (n * w) + n) * 5 ^ w)) :=
      (cases.derives_consecutive terms (Nat.le_succ _) a univ (r := 0) (R := n * w)
        (by simpa using Nat.mul_le_mul_right w few.le)).weaken (by simp) (Nat.mul_le_mul few (by gcongr; omega))
    refine (nonzero.combine (derives_neg_sq_falseClauses width (by omega) clauses) 4 1 fun _ => rfl).congr
      (fun x => ?_) (by nlinarith [Nat.one_le_pow 2 n (by omega)])
    rw [odd, consecutive]
    push_cast
    ring
  simp only [List.forall_mem_cons]
  refine ⟨?_, squares arguesByCases_multiply, squares arguesByCases_branch, nofun⟩
  -- Round `V ≥ 0` and `-V ≥ 0`, and add.
  have degree : HasCubeDegreeLE (fun x => ∑ i, ζ i x - a) (3 * w + 1) :=
    (HasDegreeLEIn.sum fun i _ => (terms i).degree.mono (by omega)).sub (.const a)
  have up := Derives.round degree ((derives_falseClauses width (by omega) clauses).congr (fun x => (odd x).symm) le_rfl)
  have down := Derives.round ((HasDegreeLEIn.const 1).sub degree)
    ((derives_neg_falseClauses width (by omega) clauses).congr (fun x => by rw [odd]; push_cast; ring) le_rfl)
  exact (up.combine down 1 1 fun _ => rfl).congr (fun x => by push_cast; ring)
    (le_trans (by nlinarith [show 1 ≤ n by omega]) (Nat.mul_le_mul_right _ (Nat.le_add_left 12 _)))

variable {V E : Type} {t d : ℕ}

/-- The hidden bit of an edge, as an integer. -/
def hiddenBit (x : Var E t → Bool) (e : E) : ℤ := (x (.bit e) ^^ x (.entry e fun i => x (.address e i))).toNat

variable [Fintype E] [DecidableEq V] (G : Multigraph V E) (charge : V → ZMod 2)

/-- The charge of `u` plus the flow out of it, when each edge carries its hidden bit from its tail to its head. It is odd
exactly if `u` is violated. -/
def excess (u : V) (x : Var E t → Bool) : ℤ :=
  (charge u).val + ∑ e ∈ G.cut {u}, if G.tail e = u then hiddenBit x e else -hiddenBit x e

theorem sum_excess [Fintype V] (x : Var E t → Bool) : ∑ u, excess G charge u x = ∑ u, ((charge u).val : ℤ) := by
  have flow (u : V) : (∑ e ∈ G.cut {u}, if G.tail e = u then hiddenBit x e else -hiddenBit x e) =
      ∑ e, ((if G.tail e = u then hiddenBit x e else 0) - if G.head e = u then hiddenBit x e else 0) := by
    rw [Multigraph.cut, sum_filter]
    exact sum_congr rfl fun e _ => by by_cases G.tail e = u <;> by_cases G.head e = u <;> simp [*]
  simp only [excess, sum_add_distrib, flow]
  rw [sum_comm]
  simp

theorem excess_emod_two (u : V) (x : Row E t) (y : Column E t) [Decidable (Violates G charge u x y)] :
    excess G charge u (assignment x y) % 2 = if Violates G charge u x y then 1 else 0 := by
  have even : ¬Violates G charge u x y ↔ ((2 : ℕ) : ℤ) ∣ excess G charge u (assignment x y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, violates_iff, not_not]
    simp only [excess, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sum, apply_ite Int.cast,
      Int.cast_neg, ZMod.neg_eq_self_mod_two, ite_self, CharTwo.add_eq_zero, hiddenBit]
    exact eq_comm
  split_ifs with violated <;> simp only [violated, not_true, not_false_iff, false_iff, true_iff] at even <;> omega

variable [DecidableEq E]

/-- One clause is false for each violated vertex. -/
theorem falseClauses_liftedTseitin [Fintype V] (x : Var E t → Bool) :
    falseClauses (liftedTseitin G charge t) x = (∑ u, excess G charge u x % 2 : ℤ) := by
  classical
  obtain ⟨x, y, rfl⟩ := exists_assignment x
  have clauses : falseClauses (liftedTseitin G charge t) (assignment x y) =
      ∑ u, ∑ p ∈ violations G charge t u, product (negation (excluding p)) (assignment x y) := by
    rw [falseClauses, liftedTseitin, List.map_flatMap, List.flatMap_def, List.sum_flatten]
    simp only [List.map_map, sum_map_toList, Function.comp_apply, excluding]
  rw [clauses, Int.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  simp [product_negation, holds_excluding, view_mem_violations, excess_emod_two]

/-- The pointer of an edge, and the entry that it addresses. -/
def seen (x : Var E t → Bool) (e : E) : Address t × Bool × Bool :=
  (fun i => x (.address e i), x (.bit e), x (.entry e fun i => x (.address e i)))

/-- Half the excess of `u`, counted only where the edges at `u` have the pointers and entries `p`. -/
def halfExcess (u : V) (p : G.cut {u} → Address t × Bool × Bool) (x : Var E t → Bool) : ℤ :=
  if (fun e : G.cut {u} => seen x e) = p then -(excess G charge u x / 2) else 0

/-- This term is small, and depends on no more variables than a clause has. -/
theorem localTerm_halfExcess {u : V} (hd : 0 < d) (degree : G.degree u ≤ d) (p : G.cut {u} → Address t × Bool × Bool) :
    LocalTerm (d * (t + 2)) (halfExcess G charge u p) := by
  have edges : #(G.cut {u}) ≤ d := (Tseitin.card_cut_singleton_le u).trans degree
  let vars (e : G.cut {u}) : Finset (Var E t) := insert (.bit e) (insert (.entry e (p e).1) (univ.image (.address e)))
  have count (e) : #(vars e) ≤ t + 2 :=
    (card_insert_le _ _).trans <| Nat.succ_le_succ <| (card_insert_le _ _).trans <|
      Nat.succ_le_succ (card_image_le.trans (by simp))
  have agree {x y : Var E t → Bool} (same : ∀ v ∈ univ.biUnion vars, x v = y v)
      (hx : (fun e : G.cut {u} => seen x e) = p) (e : G.cut {u}) : seen y e = seen x e := by
    have same (v) (hv : v ∈ vars e) := (same v (mem_biUnion.2 ⟨e, mem_univ e, hv⟩)).symm
    have address : (fun i => x (.address e i)) = (p e).1 := congrArg Prod.fst (congrFun hx e)
    simp only [seen, same (.bit e) (by simp [vars]), fun i => same (.address e i) (by simp [vars]), address,
      same (.entry e (p e).1) (by simp [vars])]
  refine ⟨fun x => ?_, univ.biUnion vars, ?_, fun (x y : Var E t → Bool) same => ?_⟩
  · have flow : |∑ e ∈ G.cut {u}, if G.tail e = u then hiddenBit x e else -hiddenBit x e| ≤ #(G.cut {u}) • (1 : ℤ) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun e _ => by
        split_ifs <;> simp [hiddenBit, Bool.toNat_le])
    have : d ≤ d * (t + 2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have := (charge u).val_lt
    rw [nsmul_one, abs_le] at flow
    rw [halfExcess, excess, abs_le]
    split_ifs <;> omega
  · exact (card_biUnion_le_card_mul _ _ _ fun e _ => count e).trans (Nat.mul_le_mul_right _ (by simpa using edges))
  · by_cases hx : (fun e : G.cut {u} => seen x e) = p
    · have bits (e : E) (he : e ∈ G.cut {u}) : hiddenBit y e = hiddenBit x e :=
        congrArg (fun s : Address t × Bool × Bool => ((s.2.1 ^^ s.2.2).toNat : ℤ)) (agree same hx ⟨e, he⟩)
      rw [halfExcess, halfExcess, ite_eq_left hx, ite_eq_left ((funext (agree same hx)).trans hx)]
      simp +contextual only [excess, bits]
    · rw [halfExcess, halfExcess, ite_eq_right hx, ite_eq_right fun hy =>
        hx ((funext (agree (fun v hv => (same v hv).symm) hy)).trans hy)]

end StrongerRules

open StrongerRules in
/-- **Proposition 8.1.** -/
theorem stronger_rules_give_short_proofs : StrongerRulesGiveShortProofs := by
  intro d t hd
  let w := d * (t + 2)
  let m := (2 ^ (t + 2)) ^ d
  refine ⟨((2 * w + 1) * 5 ^ w + 12) * (2 * (m + 2)) ^ 2, ?_⟩
  intro V E _ _ _ G regular charge odd rule stronger
  have := Classical.decEq V
  have some : 0 < Fintype.card V := card_pos.2 (nonempty_of_sum_ne_zero (odd.trans_ne (by decide)))
  have vertices : Fintype.card V ≤ 2 * Fintype.card E := by
    rw [← G.sum_degrees_eq_twice_card_edges, sum_congr rfl fun u _ => regular u]
    simpa using Nat.le_mul_of_pos_right _ hd
  obtain ⟨a, total⟩ : (2 : ℤ) ∣ ∑ u, ((charge u).val : ℤ) + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 <| by
    simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val, odd]
    decide
  have count (x : Var E t → Bool) : falseClauses (liftedTseitin G charge t) x =
      2 * (∑ i : Σ u, G.cut {u} → Address t × Bool × Bool, halfExcess G charge i.1 i.2 x - -a : ℤ) - 1 := by
    have : ∑ u, excess G charge u x % 2 = 2 * (∑ u, -(excess G charge u x / 2) - -a) - 1 := by
      simp only [Int.emod_def, sum_sub_distrib, sum_excess, ← mul_sum, sum_neg_distrib]
      omega
    simp only [falseClauses_liftedTseitin, this, Fintype.sum_sigma, halfExcess, sum_ite_eq, mem_univ, ite_true]
    norm_cast
  have terms : Fintype.card (Σ u, G.cut {u} → Address t × Bool × Bool) ≤ Fintype.card V * m := by
    rw [Fintype.card_sigma]
    refine sum_le_card_nsmul _ _ _ fun u _ => le_of_eq_of_le (b := (2 ^ (t + 2)) ^ #(G.cut {u}))
      (by rw [Fintype.card_fun, Fintype.card_coe]; simp [pow_add]) ?_
    exact Nat.pow_le_pow_right (by positivity) ((Tseitin.card_cut_singleton_le u).trans (regular u).le)
  have more : Fintype.card V * m < Fintype.card V * (m + 2) := Nat.mul_lt_mul_of_pos_left (by omega) some
  obtain ⟨lines, refutes, length, degree⟩ := (refutes_of_odd (widthAtMost_liftedTseitin fun u => (regular u).le)
    ((length_liftedTseitin_le fun u => (regular u).le).trans_lt more)
    (fun i : Σ u, G.cut {u} → Address t × Bool × Bool => localTerm_halfExcess G charge hd (regular i.1).le i.2)
    (terms.trans_lt more) count rule stronger).refutation
  refine ⟨lines, refutes, length.trans ?_, fun l hl => (degree l hl).imp_left (·.mono ?_)⟩
  · calc _ ≤ ((2 * w + 1) * 5 ^ w + 12) * (2 * Fintype.card E * (m + 2)) ^ 2 := by gcongr
      _ = _ := by ring
  · have : 0 < d * (t + 2) := by positivity
    omega

end LSLowerBound

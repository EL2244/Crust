import SmallMemory.Levels.Paths
import Shared.LinearAlgebra.Estimates

/-!
# Joining sparse intervals (Step 1 of Section 7.2)

A sparse interval is close to a polynomial of degree `s` in the contents of the level, and so `R` of them in a row are close to one of
degree `R s`. Their amplitude of touching given rows of the *next* level is then close to such a polynomial too.
-/

noncomputable section
namespace SmallMemory
open Finset Shared.Quantum

/-- `Pieces Good a R q`: the interval of `q` queries that begins at `a` can be cut into `R` good intervals. -/
inductive Pieces (Good : (a q : ℕ) → Prop) (a : ℕ) : ℕ → ℕ → Prop
  | nil : Pieces Good a 0 0
  | snoc {R q q' : ℕ} : Pieces Good a R q → Good (a + q) q' → Pieces Good a (R + 1) (q + q')

theorem Pieces.one {Good : ℕ → ℕ → Prop} {a q : ℕ} (h : Good a q) : Pieces Good a 1 q := by
  simpa using Pieces.nil.snoc (Good := Good) (a := a) h

theorem Pieces.of_le {Good : ℕ → ℕ → Prop} {L : ℕ} (h : ∀ a, ∀ q ≤ L, Good a q) (a : ℕ) {R q : ℕ} (hq : q ≤ R * L) :
    Pieces Good a R q := by
  induction R generalizing q with
  | zero => obtain rfl : q = 0 := by omega
            exact .nil
  | succ R ih =>
    rw [add_mul] at hq
    rw [show q = q - L + min q L by omega]
    exact (ih (by omega)).snoc (h _ _ (min_le_right _ _))

variable {X Y Work Row : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Work] [DecidableEq Work] [DecidableEq Row] (P : Program X Y Work)
  {a q q' d d' R s : ℕ} {δ δ' ε : ℝ}

/-- With the oracle `O β`, the interval is within `δ` of a polynomial of degree `d` in `β`. -/
def Program.NearPolynomial {ι : Type} (O : (ι → Bool) → X → Option Y) (d : ℕ) (δ : ℝ) (a q : ℕ) : Prop :=
  ∃ V : (ι → Bool) → P.Operator, HasDegree d V ∧ ∀ β, During a (a + q) (V β) ∧ gain (P.run (O β) a q - V β) ≤ δ

variable {P} in
theorem Program.NearPolynomial.append {ι : Type} {O : (ι → Bool) → X → Option Y} (h : P.NearPolynomial O d δ a q)
    (h' : P.NearPolynomial O d' δ' (a + q) q') : P.NearPolynomial O (d + d') ((1 + δ) * (1 + δ') - 1) a (q + q') := by
  obtain ⟨V, degree, hV⟩ := h
  obtain ⟨V', degree', hV'⟩ := h'
  refine ⟨fun β => V' β * V β, (degree'.mul degree).mono (by omega), fun β => ?_⟩
  obtain ⟨during, near⟩ := hV β
  obtain ⟨during', near'⟩ := hV' β
  refine ⟨add_assoc a q q' ▸ during'.mul during (by omega) (by omega), ?_⟩
  have first := ((P.during_run (O β) (a + q) q').gain_mul_le ((P.during_run (O β) a q).sub during)).trans
    (mul_le_mul (P.gain_run_le ..) near (apply_nonneg gain _) zero_le_one)
  have second := (((P.during_run (O β) (a + q) q').sub during').gain_mul_le during).trans
    (mul_le_mul near' ((le_map_add_map_sub' gain _ _).trans (add_le_add (P.gain_run_le ..) near)) (apply_nonneg gain _)
      ((apply_nonneg gain _).trans near'))
  have := (map_add_le_add gain _ _).trans (add_le_add first second)
  rw [mul_sub, sub_mul, sub_add_sub_cancel, ← P.run_add] at this
  linarith

variable {P} in
/-- `R` sparse intervals together have degree `R s`, for most values of the secrets below the level. -/
theorem Pieces.pr_not_nearPolynomial_le [Fintype Row] {level : Law (Layout X Y Row)} (h : Pieces (P.Sparse level s ε) a R q)
    (J : X → Option Y) (f : Row → Bool → Y) :
    (level.pr fun L => ¬P.NearPolynomial (fun β : Row → Bool => L.oracle J (fun ρ => f ρ (β ρ)) univ) (R * s) ((1 + ε) ^ R - 1) a q) ≤
      R * ε := by
  induction h with
  | nil =>
    refine (Law.pr_eq_zero _ fun L => not_not.2 ⟨fun _ => 1, DegreeIn.const 1, fun β => ⟨fun _ _ _ => rfl, ?_⟩⟩).trans_le ?_ <;>
      simp [Program.run]
  | @snoc R q q' _ sparse ih =>
    refine (Law.pr_le_add _ fun L bad => ?_).trans ((add_le_add ih (sparse J f)).trans_eq (by push_cast; ring))
    by_contra! good
    refine bad ?_
    have := good.1.append (δ' := ε) ⟨_, P.hasDegree_truncate L J (a + q) q' f s, fun β =>
      ⟨During.truncate (fun _ => P.during_run _ _ _) s, not_lt.1 (good.2 β)⟩⟩
    rwa [add_sub_cancel, ← pow_succ, ← Nat.succ_mul] at this

variable {Vertex Index Name Token : Type} [Fintype Vertex] [DecidableEq Vertex] [Fintype Index] [DecidableEq Index] {k : ℕ}
  (W : Wiring X Y Vertex Index Name Token Row k) (J : X → Option Y) (f : Row → Y) {A : Finset Row} {ψ : Ket ((X × Y) × Work)}

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
/-- Once the tokens are fixed, the next level is just a part of the background, whatever the names and the lower secrets are. -/
theorem Wiring.exists_background (token : Vertex × Name → Token) (B : Finset Row) :
    ∃ J' : X → Option Y, ∀ L π, (W.climb L π token).oracle J f B = L.oracle J' (W.filling π token) univ := by
  refine ⟨Layout.oracle ⟨fun _ => none, Function.partialInv fun ρ => W.input (ρ, fun ℓ => token (W.needs ρ ℓ))⟩ J f B,
    fun L π => funext fun x => ?_⟩
  rcases hl : L.lower x <;> rcases hr : L.row x <;> simp [Layout.oracle, climb, hl, hr]

/-- If all the `U^B` are close to polynomials, then so is `‖X ψ‖²`. -/
theorem nearDegree_weight_amplitude {ι : Type} {L : (ι → Bool) → Layout X Y Row} (hψ : IsState ψ) (δ1 : δ ≤ 1)
    (h : ∀ B ⊆ A, P.NearPolynomial (fun β => (L β).oracle J f B) d δ a q) :
    NearDegree (2 * d) δ fun β => weight (P.amplitude (L β) J a q f A) ψ := by
  choose! V degree near using h
  let X' (β) : P.Operator := ((2 : ℝ) ^ (#A + 1))⁻¹ • touching (V · β) A
  refine ⟨fun β => weight (X' β) ψ, hasDegree_weight
    ((DegreeIn.sum fun B hB => (degree B (mem_powerset.1 hB)).map _ (smul_add _)).map _ (smul_add _)) ψ, fun β => ?_⟩
  have half := P.gain_amplitude_le (L β) J a q f A
  have close : gain (P.amplitude (L β) J a q f A - X' β) ≤ δ / 2 := by
    rw [Program.amplitude, ← smul_sub, ← touching_sub]
    exact P.gain_smul_touching_le fun B hB => (near B hB β).2
  have one : gain (X' β) ≤ 1 := by linarith [le_map_add_map_sub' gain (X' β) (P.amplitude (L β) J a q f A)]
  refine ⟨(abs_of_nonneg (weight_nonneg _ _)).trans_le ((weight_le_sq one hψ).trans_eq (one_pow 2)), ?_⟩
  rw [abs_sub_comm]
  exact (abs_weight_sub_le _ _ hψ).trans
    ((mul_le_mul (b := 2) (by linarith) close (apply_nonneg gain _) two_pos.le).trans_eq (by ring))

/-- **Step 1: approximation by a polynomial** (7.2). Each row of the level has two candidate names `g u i false` and `g u i true`. -/
theorem Wiring.nearDegree {level : Law (Layout X Y (Vertex × Index))} (pieces : Pieces (P.Sparse level s ε) a R q)
    (ε0 : 0 ≤ ε) (small : R * ε ≤ 1 / 2) (hA : A.Nonempty) (hψ : IsState ψ)
    (g : Vertex → Index → Bool → Name) (token : Vertex × Name → Token) :
    NearDegree (2 * (R * s)) (2 ^ (#A + 1) * (R * ε)) fun β : Vertex × Index → Bool =>
      level.ex fun L => weight (P.amplitude (W.climb L (fun u i => g u i (β (u, i))) token) J a q f A) ψ := by
  classical
  have Rε : 0 ≤ R * ε := by positivity
  let Bad (L) := ∃ B ∈ A.powerset, ¬P.NearPolynomial
    (fun β : Vertex × Index → Bool => (W.climb L (fun u i => g u i (β (u, i))) token).oracle J f B) (R * s) ((1 + ε) ^ R - 1) a q
  have rare : level.pr Bad ≤ #A.powerset * (R * ε) := level.pr_exists_mem_le_card_mul _ fun B _ => by
    obtain ⟨J', h⟩ := W.exists_background J f token B
    simp only [h]
    exact pieces.pr_not_nearPolynomial_le J' fun ρ b => W.filling (fun u i => g u i b) token ρ
  have grows := Real.one_add_pow_le_one_add_two_mul ε0 (small.trans (by norm_num))
  refine (NearDegree.ex (δ := fun L => 2 * (R * ε) + if Bad L then 1 else 0) level fun L => ?_).mono ?_
  · split_ifs with bad
    · refine ⟨fun _ => 0, DegreeIn.const 0, fun β => ⟨by simp, ?_⟩⟩
      rw [zero_sub, abs_neg, abs_of_nonneg (weight_nonneg _ _)]
      exact (weight_le_sq (P.gain_amplitude_le ..) hψ).trans (by linarith)
    · exact (nearDegree_weight_amplitude P J f hψ (δ := (1 + ε) ^ R - 1) (by linarith) fun B hB =>
        not_not.1 fun h => bad ⟨B, mem_powerset.2 hB, h⟩).mono (by linarith)
  · have two : (2 : ℝ) ≤ 2 ^ #A := le_self_pow₀ one_le_two hA.card_pos.ne'
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat] at rare
    rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, pow_succ]
    linarith [mul_le_mul_of_nonneg_right two Rε]

end SmallMemory

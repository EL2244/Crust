import Statements
/-! The bound for powers, stated with Mathlib definitions only, and tests that it is not empty. -/
open Polynomial Finset PolyMultLevels
open scoped Classical
namespace TowerLevels

/-- **The bound for powers, stated with Mathlib definitions only.** The left factor counts the seed tuples
`(ξ_j, α_j)`, of `|K|^(2(r+1))` in all, for which some response `g` agrees with
`U₀ + ∑_i z_i U_i` on a set `S` of `A` or more points that has no common denominator. -/
theorem plain_power_bound {B K : Type} [Field B] [Field K] [Fintype K] [Algebra B K] (Dom : Finset B)
    {k r w A : ℕ} (hw : 1 ≤ w) (hA : k + 2 * r + 1 ≤ A) (hA' : k + 3 * r ≤ A)
    (Xb : Fin (r + 1) → K[X]) (li : LinearIndependent K Xb) (hX : ∀ j, (Xb j).natDegree ≤ r)
    (U₀ : B → K) (U : Fin w → B → B) :
    #{χ : Fin (r + 1) → K × K | ∃ g : K[X], g.degree < (k + r : ℕ) ∧ ∃ S ⊆ Dom, A ≤ #S ∧
        (∀ x ∈ S, g.eval (algebraMap B K x) = U₀ x + ∑ i : Fin w,
          (∑ j, (χ j).1 * (χ j).2 ^ (i : ℕ) * (Xb j).eval (algebraMap B K x)) * algebraMap B K (U i x)) ∧
        ¬ ∃ D : B[X], D ≠ 0 ∧ D.natDegree ≤ r ∧ ∀ i, ∃ P : B[X], P.degree < (k + r : ℕ) ∧
          ∀ x ∈ S, D.eval x * U i x = P.eval x} * (A - (r + 1)).choose (k + r)
      ≤ (w * Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) := by
  have h := basic_powers_direct (Ω := AlgebraicClosure K) (Dom := Dom) (As := A) hw
    ⟨li, fun j => (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le (hX j))⟩ hA
    (fun x => U₀ x) fun i x => U i x
  replace h := le_trans (Pr_mono (E := fun χ : Fin (r + 1) → K × K => ∃ g : K[X],
      g.degree < (k + r : ℕ) ∧ ∃ S ⊆ Dom, A ≤ #S ∧
        (∀ x ∈ S, g.eval (algebraMap B K x) = U₀ x + ∑ i : Fin w,
          (∑ j, (χ j).1 * (χ j).2 ^ (i : ℕ) * (Xb j).eval (algebraMap B K x)) * algebraMap B K (U i x)) ∧
        ¬ ∃ D : B[X], D ≠ 0 ∧ D.natDegree ≤ r ∧ ∀ i, ∃ P : B[X], P.degree < (k + r : ℕ) ∧
          ∀ x ∈ S, D.eval x * U i x = P.eval x) ?_) h
  · have hQ : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    have hc : (0 : ℝ) < (A - (r + 1)).choose (k + r) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [Pr, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, div_le_div_iff₀ (by positivity) hc] at h
    have e : ((w : ℝ) / Fintype.card K) ^ (r + 1) * ((#Dom).choose (k + 2 * r + 1) : ℕ) *
        ((Fintype.card K * Fintype.card K) ^ (r + 1) : ℕ) =
        ((w * Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) : ℕ) := by
      push_cast
      rw [mul_right_comm, ← mul_pow]
      congr 2
      field_simp
    rw [e] at h
    exact_mod_cast h
  · rintro χ ⟨g, hg, S, hS, hc, he, hn⟩ hb
    obtain ⟨D, P, hF, -⟩ := (hb g hg (S.subtype (· ∈ Dom))
      (by rw [card_subtype, filter_true_of_mem hS]; exact hc) fun x hx => by
        simpa [ev, eval_finsetSum] using he x (mem_subtype.1 hx)).2 (.inr hA')
    exact hn ⟨D, hF.ne, hF.degD, fun i => ⟨P i, hF.degP i, fun x hx => by
      simpa [ev] using hF.eq i ⟨x, hS hx⟩ (mem_subtype.2 hx)⟩⟩

/-- The set counted in `plain_power_bound` can be nonempty: for offset 0 and rows `x^(k+r)`, the zero tuple is in it. -/
theorem plain_power_bound_bad {B K : Type} [Field B] [Field K] [Algebra B K] (Dom : Finset B)
    {k r w A : ℕ} (hw : 1 ≤ w) (hA : k + 2 * r + 1 ≤ A) (hn : A ≤ #Dom) (Xb : Fin (r + 1) → K[X]) :
    let χ : Fin (r + 1) → K × K := 0
    let U₀ : B → K := 0
    let U : Fin w → B → B := fun _ x => x ^ (k + r)
    ∃ g : K[X], g.degree < (k + r : ℕ) ∧ ∃ S ⊆ Dom, A ≤ #S ∧
      (∀ x ∈ S, g.eval (algebraMap B K x) = U₀ x + ∑ i : Fin w,
        (∑ j, (χ j).1 * (χ j).2 ^ (i : ℕ) * (Xb j).eval (algebraMap B K x)) * algebraMap B K (U i x)) ∧
      ¬ ∃ D : B[X], D ≠ 0 ∧ D.natDegree ≤ r ∧ ∀ i, ∃ P : B[X], P.degree < (k + r : ℕ) ∧
        ∀ x ∈ S, D.eval x * U i x = P.eval x := by
  refine ⟨0, by simp, Dom, Subset.rfl, hn, fun x _ => by simp, ?_⟩
  rintro ⟨D, d0, d1, h⟩
  obtain ⟨P, p1, p2⟩ := h ⟨0, hw⟩
  have e : D * X ^ (k + r) = P := eq_of_degree_sub_lt_of_eval_finset_eq Dom (deg_lt_mono (deg_sub_lt
    (deg_mul_lt (n := k + r + 1) d1 (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self _) le_rfl)
    (deg_lt_mono p1 (by omega))) (by omega)) fun x hx => by simpa using p2 x hx
  rw [← e, degree_mul, degree_X_pow, degree_eq_natDegree d0] at p1
  exact absurd p1 (not_lt.2 (by exact_mod_cast Nat.le_add_left _ _))

variable {B : Type} [Field B] {Dom : Finset B} {k r : ℕ}

/-- The conclusion can fail: the word `x^(k+r)` has no denominator on `k + 2r + 1` points. -/
theorem conclusion_can_fail {W : Type} {U : W → Unit → Dom → B} {i : W}
    (hU : ∀ x, U i () x = (x : B) ^ (k + r)) {S : Finset Dom} (hS : k + 2 * r + 1 ≤ #S) :
    ¬ CommonDenom k r U S := by
  rintro ⟨D, h⟩
  obtain ⟨P, hF⟩ := h i
  have h0 : D * X ^ (k + r) - P () = 0 := eq_zero_of_ev (S := S) (deg_lt_mono (deg_sub_lt
    (deg_mul_lt (n := k + r + 1) hF.degD (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self _) le_rfl)
    (deg_lt_mono (hF.degP ()) (by omega))) (by omega)) fun x hx => by
      have := hF.eq () x hx
      rw [hU] at this
      simp [ev_X, ← this]
  have h1 := hF.degP ()
  rw [← sub_eq_zero.1 h0, degree_mul, degree_X_pow, degree_eq_natDegree hF.ne] at h1
  norm_cast at h1
  omega

/-- The premise can hold on the whole domain, for all multipliers: rows of degree below `k`. -/
theorem premise_can_hold {K W : Type} [Field K] [Algebra B K] [Fintype W] (f : W → B[X])
    (hf : ∀ i, (f i).degree < k) (z : W → K[X]) (hz : ∀ i, (z i).natDegree ≤ r) :
    ∃ g : K[X], g.degree < (k + r : ℕ) ∧ agree (s := 1) (M := Unit) (Dom := Dom) 0
      (fun i _ x => ev (f i) x) (fun _ => z) (fun _ _ => g) = univ :=
  ⟨∑ i, z i * (f i).map (algebraMap B K), deg_sum_lt _ fun i _ => deg_mul_lt (hz i)
    (by rw [degree_map]; exact hf i) le_rfl, eq_univ_of_forall fun x => by
      simp [agree, ev_sum, ev_map]⟩

theorem Pr_pos {α : Type} [Fintype α] {E : α → Prop} (a : α) (h : E a) : 0 < Pr E :=
  div_pos (Nat.cast_pos.2 (card_pos.2 ⟨a, by simpa using h⟩)) (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

/-- So the first round is not free: if some coin gives `z = 0` (all `ξ_j = 0`), error 0 is false. -/
theorem first_round_not_free {K W Ch : Type} [Field K] [Algebra B K] [Fintype W] [Nonempty W]
    [Fintype Ch] {z : Ch → Fin 1 → W → K[X]} {χ : Ch} (h0 : z χ = 0) {A N : ℕ}
    (hA : k + 2 * r + 1 ≤ A) (hn : A ≤ #Dom) :
    ¬ FirstRound (M := Unit) (Dom := Dom) {0} z N A (CommonDenom k r) 0 := fun h => by
  have := h 0 rfl fun _ _ x => (x : B) ^ (k + r)
  refine absurd this (not_le.2 (Pr_pos χ fun q => ?_))
  refine conclusion_can_fail (i := Classical.arbitrary W) (fun _ => rfl) (S := univ) (by simp; omega)
    (q 0 (fun _ _ => by simp) univ (fun x _ => by simp [agree, h0]) (by simpa using hn))

/-- All labels are below 1 and no coin set is empty. -/
def Small {Out : Type} : Proto Out → Prop
  | .done _ => True
  | .send _ next => ∀ m, Small (next m)
  | @Proto.coin _ ε Ch _ next => ε < 1 ∧ Nonempty Ch ∧ ∀ c, Small (next c)

/-- Then `RBR` says something: it meets every complete prover in some transcript. -/
theorem Small.meet {Out : Type} {P Q : Out → Prop} :
    ∀ {π : Proto Out}, Small π → π.Complete P → π.RBR Q → ∃ o, P o ∧ Q o
  | .done o, _, a, b => ⟨o, a, b⟩
  | .send _ _, s, ⟨m, a⟩, b => (s m).meet a (b m)
  | @Proto.coin _ ε Ch _ _, ⟨s1, s2, s3⟩, a, ⟨bad, b1, b2⟩ => by
    by_cases h : ∀ c, bad c
    · rw [Pr, filter_true_of_mem fun c _ => h c, card_univ,
        div_self (Nat.cast_pos.2 Fintype.card_pos).ne'] at b1
      exact absurd s1 (not_lt.2 (by exact_mod_cast b1))
    · obtain ⟨c, hc⟩ := not_forall.1 h
      exact (s3 c).meet (a c) (b2 c hc)

theorem Small.bind {Out Out' : Type} {f : Out → Proto Out'} (hf : ∀ o, Small (f o)) :
    ∀ {π : Proto Out}, Small π → Small (π.bind f)
  | .done o, _ => hf o
  | .send _ _, s => fun m => (s m).bind hf
  | @Proto.coin _ _ _ _ _, ⟨s1, s2, s3⟩ => ⟨s1, s2, fun c => (s3 c).bind hf⟩

/-- The three ways in which `RBR` is void: a label of 1, an empty coin set, an empty message set. -/
theorem rbr_void {Out Ch : Type} [Fintype Ch] (next : Ch → Proto Out) :
    (Proto.coin 1 Ch next).RBR (fun _ => False) ∧
    (IsEmpty Ch → (Proto.coin 0 Ch next).RBR (fun _ => False) ∧ (Proto.send Ch next).RBR fun _ => False) :=
  ⟨⟨fun _ => True, by exact_mod_cast Pr_le_one _, fun _ h => (h trivial).elim⟩, fun h =>
    ⟨Proto.rbr_coin_of_forall fun c => h.elim c, fun c => h.elim c⟩⟩

/-- A coin that is drawn from all of `F` and refused off `Z` has no more bad values. -/
theorem refuse {Out F : Type} [Fintype F] {Z : Finset F} {m : ℕ} {good : Out → Prop}
    {next : F → Proto Out} {ε : NNReal} (hε : (m : ℝ) / Fintype.card F ≤ ε)
    {bad : Z → Prop} (h1 : Pr bad ≤ m / #Z) (h2 : ∀ c : Z, ¬ bad c → (next c).RBR good)
    (h3 : ∀ c ∉ Z, (next c).RBR good) : (Proto.coin ε F next).RBR good := by
  refine ⟨fun c => ∃ h : c ∈ Z, bad ⟨c, h⟩, (Pr_le_of_card ?_).trans hε, fun c hc => ?_⟩
  · have e : #{c : F | ∃ h : c ∈ Z, bad ⟨c, h⟩} ≤ #{c : Z | bad c} := by
      rw [← card_map (Function.Embedding.subtype (· ∈ Z))]
      exact card_le_card fun c hc => by simpa using hc
    rcases Z.eq_empty_or_nonempty with rfl | hZ
    · simp
    · rw [Pr, Fintype.card_coe, div_le_div_iff_of_pos_right (Nat.cast_pos.2 hZ.card_pos)] at h1
      convert e.trans (by exact_mod_cast h1)
  · by_cases h : c ∈ Z
    · exact h2 ⟨c, h⟩ fun b => hc ⟨h, b⟩
    · exact h3 c h
end TowerLevels

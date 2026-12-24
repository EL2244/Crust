import CircuitMinimization.Sums.Locks
import CircuitMinimization.Sums.Plantings
import CircuitMinimization.Sums.Solver

/-! # Removing the variables group by group

As in the sum-check protocol, a sum over many variables is a short sum of sums over fewer variables. Each of these partial sums is a
polynomial of low degree, so it has a lock, and each can be planted with a few queries to the next. At the end the queries go to the
polynomial itself. -/

noncomputable section
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

/-- The sum of P over the points that are reached from p by adding one offset from each group. -/
def sumAlong {K σ : Type} [Field K] {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)] (offset : ∀ i, D i → σ → K)
    (P : (σ → K) → K) (p : σ → K) : K :=
  ∑ j : ∀ i, D i, P (p + ∑ i, offset i (j i))

section
variable {K σ : Type} [Field K]

theorem sumAlong_zero {D : Fin 0 → Type} [∀ i, Fintype (D i)] (offset : ∀ i, D i → σ → K) (P : (σ → K) → K) :
    sumAlong offset P = P := funext fun p => by simp [sumAlong]

theorem sumAlong_succ {k : ℕ} {D : Fin (k + 1) → Type} [∀ i, Fintype (D i)] (offset : ∀ i, D i → σ → K) (P : (σ → K) → K) :
    sumAlong offset P = sumAlong (fun i : Fin k => offset i.succ) fun p => ∑ d, P (p + offset 0 d) := funext fun p => by
  rw [sumAlong, ← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type_right]
  simp [sumAlong, Fin.sum_univ_succ, add_comm (offset 0 _), add_assoc]

theorem degree_of_sum {D : Type} [Fintype D] {P : (σ → K) → K} {d : ℕ} (low : DegLT P d) (offset : D → σ → K) :
    DegLT (fun p => ∑ j, P (p + offset j)) d :=
  .sum univ fun j _ => Locks.degLT_translate low (offset j)

end

theorem small_field {C : Cipher} {h y : ℕ} (pos : 1 ≤ h) (fits : (C.t * 2 ^ h) ^ h ≤ y) : C.t ≤ y ∧ 2 ^ h ≤ y ∧ h ≤ y ∧ 24 ≤ y := by
  have both : C.t * 2 ^ h ≤ y := (Nat.le_self_pow (by omega) _).trans fits
  have big := C.long_keys.trans C.lam_le
  have t_le := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)).trans both
  have field := (Nat.le_mul_of_pos_left _ (by omega)).trans both
  exact ⟨t_le, field, Nat.lt_two_pow_self.le.trans field, big.trans t_le⟩

/-- **One step.** The sum of a polynomial over one group of offsets can be planted with few queries to the polynomial. -/
theorem plant_step : ∃ c e, ∀ {C : Cipher} {h : ℕ} {K : BinField h} {σ D : Type} [Fintype σ] [Fintype D] (φ : K →+ F2)
    {P : (σ → K) → K} (offset : D → σ → K) {tables a y : ℕ}, LocalSum C D y tables a y → 1 ≤ h → DegLT P (2 ^ h - 1) →
    Fintype.card σ ≤ y → (C.t * 2 ^ h) ^ h ≤ y → tables ≤ y → 2 ^ a ≤ y →
    Nonempty (Planting C (oracle φ P) (oracle φ fun p => ∑ j, P (p + offset j)) (y ^ (c + 3))
      (tables * (C.lam * 2 ^ h) ^ (e * h))) := by
  obtain ⟨e, lock⟩ := lock
  obtain ⟨c, plant⟩ := plant_local_sum
  refine ⟨(2 * e + 1) * c, e, fun {C h K σ D _ _} φ {P} offset {tables a y} S pos low few fits tables_le addresses => ?_⟩
  obtain ⟨t_le, -, -, big⟩ := small_field pos fits
  have up {m k : ℕ} (le : m ≤ y) : m ≤ y ^ (k + 1) := le.trans (Nat.le_self_pow (by omega) y)
  have words := S.short_words
  have lam_le := C.lam_le.trans t_le
  obtain ⟨L⟩ := lock C K φ (.of (Idx S.Word → C.Key)) (y := y ^ 2) pos low (up few)
    (by simp only [len_fun, len_F2, Fintype.card_fin, card_idx]; monomial_bound big) (up fits)
  have sum : oracle φ (fun p => ∑ j, P (p + offset j)) = fun z : Query K σ => ∑ j, oracle φ P (z.1, z.2 + offset j) :=
    funext fun z => by simp only [oracle, mul_sum, map_sum]
  rw [sum]
  refine (plant (y := y ^ (2 * e + 1)) (β := fun (z : Query K σ) j => oracle φ P (z.1, z.2 + offset j)) S
    ⟨L.format, L.small, L.simulator, fun j => L.prepared (offset j)⟩ (up le_rfl) (up tables_le) (up addresses) (up le_rfl) ?_
    (up t_le)).map (·.mono ?_ le_rfl)
  all_goals rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **All steps, and the solver.** Suppose that each of k + 1 groups of offsets has a local sum, that a step makes at most q queries,
and that q^(k + 1) and all other sizes are at most y. Then a solver for a hint problem of size polynomial in y computes the whole sum. -/
theorem solver_sums : ∃ c e, ∀ {C : Cipher} {h k : ℕ} {K : BinField h} {σ : Type} [Fintype σ] {D : Fin (k + 1) → Type}
    [∀ i, Fintype (D i)] (φ : K →+ F2) {P : (σ → K) → K} (offset : ∀ i, D i → σ → K) {tables a q y n Z : ℕ},
    (∀ i, Nonempty (LocalSum C (D i) y tables a y)) → tables ≤ y → 2 ^ a ≤ y →
    1 ≤ h → DegLT P (2 ^ h - 1) → HasCirc P y → Fintype.card σ ≤ y → (C.t * 2 ^ h) ^ h ≤ y →
    tables * (C.lam * 2 ^ h) ^ (e * h) ≤ q → 2 ≤ q → q ^ (k + 1) ≤ y →
    Notions.HintSolved n (n ^ 3) Z → y ^ c ≤ n → n ≤ Z → Z ^ 15 ≤ C.S → (Z ^ 15 : ℕ) * C.ε ≤ 1 →
    HasCirc (fun p => φ (sumAlong offset P p)) (Z ^ 20) := by
  obtain ⟨c₁, e, step⟩ := plant_step
  obtain ⟨c₂, comp⟩ := plant_comp
  refine ⟨(c₁ + 3) * (c₂ + 5) * 108, e, fun {C h k K σ _ D _} φ {P} offset {tables a q y n Z} sums tables_le addresses pos low circuit
    few fits queries two_le total solver room n_le secure negligible => ?_⟩
  obtain ⟨t_le, field, h_le, big⟩ := small_field pos fits
  have short : len (Query K σ) ≤ y ^ (c₁ + 3) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 3 c₁))
    simp only [len_prod, len_fun, K.len_eq]
    monomial_bound big
  have y_le : y ≤ y ^ (c₁ + 3) := Nat.le_self_pow (by omega) y
  replace step {D : Type} [Fintype D] {P} (offset : D → σ → K) (S) (low : DegLT P _) :=
    (step (C := C) φ offset S pos low few fits tables_le addresses).map (·.mono le_rfl queries)
  rw [pow_mul, pow_mul] at room
  generalize y ^ (c₁ + 3) = w at *
  have up {m j : ℕ} (le : m ≤ w) : m ≤ w ^ (j + 1) := le.trans (Nat.le_self_pow (by omega) w)
  -- The innermost group is absorbed into the polynomial, and the other groups are planted by induction.
  obtain ⟨planting⟩ : Nonempty (Planting C (oracle φ P) (oracle φ (sumAlong offset P)) ((k + 1) * w ^ (c₂ + 1)) (q ^ (k + 1))) := by
    clear circuit
    induction k generalizing P with
    | zero =>
      rw [sumAlong_succ, sumAlong_zero]
      exact (step (offset 0) (sums 0).some low).map (·.mono (by simpa using up le_rfl) (by simp))
    | succ k ih =>
      have fewer : q ^ (k + 1) ≤ y := (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans total
      obtain ⟨outer⟩ := ih (fun i : Fin (k + 1) => offset i.succ) (fun i => sums i.succ) (degree_of_sum low (offset 0)) fewer
      obtain ⟨inner⟩ := step (offset 0) (sums 0).some low
      rw [sumAlong_succ, add_mul (k + 1), one_mul]
      exact (comp outer inner (fewer.trans y_le) short (t_le.trans y_le)).map
        (·.mono (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) c₂.le_succ) _) le_rfl)
  have steps : k + 1 ≤ w := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left two_le _).trans (total.trans y_le))
  have cost : (k + 1) * w ^ (c₂ + 1) ≤ w ^ (c₂ + 5) :=
    (Nat.mul_le_mul_right _ steps).trans ((pow_succ' ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have easy : HasCirc (oracle φ P) (w ^ (c₂ + 5)) := by
    refine ((HasCirc.table fun p : K × K => φ (p.1 * p.2)).comp
      ((IsProj.id.fst.hasCirc (s := 0)).prodMk (circuit.comp_proj IsProj.id.snd))).mono
      (le_trans ?_ ((Nat.pow_le_pow_left y_le 5).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 5 c₂))))
    simp only [Fintype.card_prod, K.card, len_prod, K.len_eq, len_F2]
    monomial_bound big
  refine (((planting.mono cost (up (total.trans y_le))).hasCirc solver (up (t_le.trans y_le)) n_le secure easy (up short) (up short)
    room negligible).comp_proj (f := fun p : σ → K => ((1 : K), p)) (by fun_prop)).congr fun p => ?_
  rw [oracle, one_mul]

end CircuitMinimization.Sums

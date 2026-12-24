import CliqueCounting.Algorithm
import CliqueCounting.Model.Circuits
import CliqueCounting.Model.FastMultiplication
import CliqueCounting.Statements

/-! # Theorem 1.2: any field and any multiplication algorithm -/

namespace CliqueCounting

open Complexity Complexity.WordRAM Finset Model Shared

variable {F : Type} [Field F]

private theorem budget_nonneg {γ ε τ : ℝ} {K : ℕ} (hγ : 0 < γ) (le : ε ≤ γ) (hτ : 2 + γ ≤ τ) (hK : 2 ≤ K) : 0 ≤ K * τ - ε := by
  linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ K by exact_mod_cast hK) (show 0 ≤ τ by linarith)]

/-- Circuits do what every model does with the same black box. -/
theorem MultipliesMatrices.sumsCliques {τ α : ℝ} {k : ℕ} (h : MultipliesMatrices F τ) (hτ : 2 ≤ τ) (hα : 0 ≤ α)
    (algorithm : ∀ {R : ℕ → Type} [∀ n, CommRing (R n)] {M : Model α R}, M.Multiplies τ → M.Sums k) : SumsCliques F k α := by
  obtain ⟨box, cheap, correct⟩ := h
  let M := programs (fun N => (box N).size) F hα fun n p (e : VertexPair k n → F) => e p
  have sums : M.Sums k := algorithm (programs_multiplies hτ cheap)
  obtain ⟨C, small, computes⟩ :=
    exists_circuits correct (sums (fun _ p e => e p) (programs_has fun _ p => .inl ⟨p, rfl⟩)) (.const 1 hα)
  exact ⟨C, small, fun n e => by simp only [computes, cliqueSum, Finset.sum_apply, Finset.prod_apply]⟩

/-- **Proposition 4.1** as it is printed, with the explicit `η` of (3.1). -/
theorem operations_le {δ : ℚ} (hδ : 0 < δ) (lt : δ < 1) {K : ℕ} (hK : 2 ≤ K) {τ : ℝ} (hτ : 2 ≤ τ) (h : MultipliesMatrices F τ) :
    SumsCliques F (3 * K) (max (K * τ - (τ - 2 - δ)) (K * τ - Grid.η δ * (τ - 2))) := by
  refine h.sumsCliques hτ (le_max_of_le_left ?_) fun mul => by simpa using mul.sums hτ hδ lt hK 1 0 (by simp) (by simp)
  linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ K by exact_mod_cast hK) (zero_le_two.trans hτ), (Rat.cast_pos (K := ℝ)).2 hδ]

/-- **Theorem 1.2.** -/
theorem any_field : AnyField := by
  intro γ hγ
  obtain ⟨ε, pos, le, saves⟩ := exists_saving hγ
  exact ⟨ε, pos, fun K hK τ hτ F _ h =>
    h.sumsCliques (by linarith) (budget_nonneg hγ le hτ hK) fun mul => saves.sums mul hτ hK le_rfl⟩

/-! ## The black box -/

/-- Charging `N ^ (σ p)` for a call instead of `N ^ σ` raises the whole cost at most to the power `p`. -/
private theorem charge_le {σ p : ℝ} (hp : 1 ≤ p) (s : ℕ) (calls : List ℕ) :
    s + (calls.map fun N : ℕ => (N : ℝ) ^ (σ * p)).sum ≤ ((s + (calls.map fun N : ℕ => ⌈(N : ℝ) ^ σ⌉₊).sum : ℕ) : ℝ) ^ p := by
  induction calls with
  | nil =>
    obtain rfl | pos := s.eq_zero_or_pos
    · simpa using Real.rpow_nonneg le_rfl p
    · simpa using Real.rpow_le_rpow_of_exponent_le (x := s) (by exact_mod_cast pos) hp
  | cons N calls ih =>
    have call : (N : ℝ) ^ (σ * p) ≤ (⌈(N : ℝ) ^ σ⌉₊ : ℝ) ^ p := by
      rw [Real.rpow_mul N.cast_nonneg]
      exact Real.rpow_le_rpow (Real.rpow_nonneg N.cast_nonneg σ) (Nat.le_ceil _) (zero_le_one.trans hp)
    simp only [List.map_cons, List.sum_cons]
    rw [add_left_comm, add_left_comm s, Nat.cast_add]
    exact (add_le_add call ih).trans (Real.add_rpow_le_rpow_add (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp)

/-- **The black box.** The program for the exponent `2 + γ` serves all larger exponents. -/
theorem black_box : BlackBox := by
  intro γ hγ
  obtain ⟨ε, pos, le, saves⟩ := exists_saving hγ
  refine ⟨ε, pos, fun K hK => ?_⟩
  have nonneg := budget_nonneg hγ le le_rfl hK
  let M := programs (fun N => ⌈(N : ℝ) ^ (2 + γ)⌉₊) ℤ nonneg fun n => MvPolynomial.X (σ := VertexPair (3 * K) n) (R := ℤ)
  have mul : M.Multiplies (2 + γ) := programs_multiplies (by linarith) (.ceil (by linarith))
  obtain ⟨total, cheap, run⟩ := Prepared.reaches
    (saves.sums mul le_rfl hK le_rfl (fun _ => .X) (programs_has fun _ p => .inl ⟨p, rfl⟩)) (.const 1 nonneg)
  choose s calls T computes cost all using run
  refine ⟨s, calls, fun n => ⟨T n, computes n, all n ⟨(), rfl⟩⟩, fun τ hτ => ?_⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p, 1 ≤ p ∧ τ = (2 + γ) * p :=
    ⟨τ / (2 + γ), (one_le_div (by linarith)).2 hτ, (mul_div_cancel₀ _ (by linarith)).symm⟩
  refine (((cheap.of_nat_le cost).rpow (zero_le_one.trans hp)).of_le (fun n => charge_le hp ..) fun n => ?_).mono
    (by linarith [mul_le_mul_of_nonneg_left hp pos.le])
  exact add_nonneg (Nat.cast_nonneg _) (List.sum_nonneg (List.forall_mem_map.2 fun N _ => by positivity))

/-! ## The exponent of a field -/

/-- Some circuit multiplies matrices of order `N`, with entries in any algebra. -/
private theorem exists_schoolbook_circuit (N : ℕ) : ∃ C : ArithCircuit F (Fin N × Fin N ⊕ Fin N × Fin N) (Fin N × Fin N),
    ∀ (A : Type) [CommRing A] [Algebra F A] (X Y : Matrix (Fin N) (Fin N) A), C.eval (Sum.elim X.vec Y.vec) = (X * Y).vec := by
  let x := MvPolynomial.X (σ := Fin N × Fin N ⊕ Fin N × Fin N) (R := F)
  obtain ⟨s, program⟩ : ∃ s, ∀ price, Reaches price (given F x) s
      (⋃ p : Fin N × Fin N, {∑ j, x (.inl (j, p.2)) * x (.inr (p.1, j))}) :=
    ⟨_, fun _ => .iUnion fun p => .sum (.inr ⟨0, map_zero _⟩)
      (fun j => .op .mul (.of_mem (s := 0) (.inl ⟨.inl (j, p.2), rfl⟩)) (.of_mem (s := 0) (.inl ⟨.inr (p.1, j), rfl⟩))) _⟩
  -- If a single call costs more than the whole program, there is none.
  obtain ⟨_, _ | _, T, h, cost, all⟩ := program fun _ => s + 1
  · obtain ⟨C, -, computes⟩ := h.exists_circuit fun p => all (Set.mem_iUnion.2 ⟨p, rfl⟩)
    refine ⟨C, fun A _ _ X Y => funext fun p => ?_⟩
    simpa [computes, x, Function.comp_def, Matrix.mul_apply] using (map_eval (MvPolynomial.aeval (Sum.elim X.vec Y.vec)) C x p).symm
  · simp only [List.map_cons, List.sum_cons] at cost
    omega

/-- Circuits multiply matrices with every exponent above `ω_F`. -/
theorem multipliesMatrices_of_lt {τ : ℝ} (h : matMulExponent F < τ) : MultipliesMatrices F τ := by
  have hτ := (two_le_matMulExponent F).trans_lt h
  obtain ⟨b, r, A, one, hb, hr, few⟩ := exists_bilinear h
  choose box correct using exists_schoolbook_circuit (F := F)
  let M := programs (fun N => (box N).size) F (zero_le_two.trans hτ.le) fun N p (e : Fin N × Fin N ⊕ Fin N × Fin N → F) => e p
  have constants : M.HasConstants (fun _ => algebraMap F _) A.scale :=
    ⟨fun _ _ _ => programs_has fun _ _ => .inr ⟨_, rfl⟩, by simp [one]⟩
  have side : Dim τ Fin 1 := ⟨.fin .self, by simpa using IsBigOPow.self, zero_le_one⟩
  have product := (multiplies_of_bilinear A constants hb hr hτ few).product hτ.le .unit side side side 1 (by simp) (by linarith)
    (fun _ _ i j e => e (.inl (j, i))) (fun _ _ j k e => e (.inr (k, j)))
    (programs_has fun _ _ => .inl ⟨_, rfl⟩) (programs_has fun _ _ => .inl ⟨_, rfl⟩)
  obtain ⟨C, small, computes⟩ := exists_circuits (I := fun N => Fin N × Fin N) (correct · F)
    (product.entry (i := fun _ _ => ()) (j := fun _ p => p.2) (k := fun _ p => p.1) (.const .unit))
    ((side.prod side).order.mono (by linarith))
  exact ⟨C, small, fun N X Y => funext fun p => (computes ..).trans (Finset.sum_apply ..)⟩

/-- Theorem 1.2 with `γ = ω_F - 2` and `τ = ω_F + ε / (2 K)`. -/
theorem below_field_exponent : BelowFieldExponent := by
  intro F _ hω
  obtain ⟨ε, pos, h⟩ := any_field _ (sub_pos.2 hω)
  refine ⟨ε / 2, half_pos pos, fun K hK => ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast show 0 < K by omega
  have above := lt_add_of_pos_right (matMulExponent F) (div_pos (half_pos pos) hK')
  have sums := h K hK _ (by linarith) F (multipliesMatrices_of_lt above)
  rwa [mul_add, mul_div_cancel₀ _ hK'.ne', show ∀ a, a + ε / 2 - ε = a - ε / 2 from fun _ => by ring] at sums

open MvPolynomial in
/-- The same bound for circuits that compute the clique polynomial itself, which over a finite field is more than its values. -/
theorem below_field_exponent_polynomial (hω : 2 < matMulExponent F) : ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, 2 ≤ K →
    ∃ C : ∀ n, ArithCircuit F (VertexPair (3 * K) n) Unit, IsBigOPow (fun n => (C n).size) (K * matMulExponent F - ε) ∧
      ∀ n, (C n).eval (X (R := F)) () = cliqueSum X := by
  obtain ⟨ε, pos, le, saves⟩ := exists_saving (sub_pos.2 hω)
  refine ⟨ε / 2, half_pos pos, fun K hK => ?_⟩
  have hK' : (0 : ℝ) < K := by exact_mod_cast show 0 < K by omega
  obtain ⟨τ, above, close⟩ : ∃ τ, matMulExponent F < τ ∧ K * matMulExponent F - ε / 2 = K * τ - ε :=
    ⟨_, lt_add_of_pos_right _ (div_pos (half_pos pos) hK'), by rw [mul_add, mul_div_cancel₀ _ hK'.ne']; ring⟩
  have nonneg := budget_nonneg (sub_pos.2 hω) le (τ := τ) (by linarith) hK
  obtain ⟨b, r, A, one, hb, hr, few⟩ := exists_bilinear above
  choose box correct using exists_schoolbook_circuit (F := F)
  let M := programs (fun N => (box N).size) F nonneg fun n => X (σ := VertexPair (3 * K) n) (R := F)
  have constants : M.HasConstants (fun _ => algebraMap F _) A.scale :=
    ⟨fun _ _ _ => programs_has fun _ _ => .inr ⟨_, rfl⟩, by simp [one]⟩
  obtain ⟨s, cost, run⟩ := Prepared.reaches (saves.sums (multiplies_of_bilinear A constants hb hr (hω.trans above) few)
    (by linarith) hK le_rfl (fun _ => X) (programs_has fun _ p => .inl ⟨p, rfl⟩)) (.const 1 nonneg)
  choose C small computes using fun n => (run n).exists_circuit (correct · _)
  exact ⟨C, close ▸ cost.of_nat_le small, fun n => congrFun (computes n) ()⟩

end CliqueCounting

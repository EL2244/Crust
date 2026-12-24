import ShannonKEM.BasicScheme
import ShannonKEM.Statements.Classical
/-!
# Tests of the classical statements at the parameters of the scheme
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Sum Params Basic

/-- At each level the decoding problem has the dimensions of the scheme. -/
theorem problems_have_the_dimensions_of_the_scheme :
    ∀ L ∈ [(classicalLevel1, 216), (classicalLevel3, 277), (classicalLevel5, 341)],
      L.1.problem = ⟨2 * L.1.params.k, L.1.params.k + L.1.params.ℓA + L.2, L.1.params.t⟩ := by
  simp only [List.forall_mem_cons]
  exact ⟨rfl, rfl, rfl, nofun⟩

/-- The decapsulation oracle accepts a ciphertext that is not a challenge and decrypts correctly, and
returns its key. -/
theorem oracle_decapsulates {P : Params} (X : P.Implementation) {S h d : ℕ} (H : P.Hash)
    (sk : P.SecretKey) (challenges : Fin S → P.Ciphertext) (x : P.Point) (agree : X.Agrees H sk x)
    (fresh : ∀ s, challenges s ≠ (X.encaps H (publicKey H sk) x).1) :
    X.oracles (h := h) (d := d) H sk challenges .decaps (X.encaps H (publicKey H sk) x).1 =
      (1 : Bits Unit) ⧺ (X.encaps H (publicKey H sk) x).2 := by
  have twice (ct) : X.relabel (publicKey H sk) (X.relabel (publicKey H sk) ct) = ct := by
    simp only [Implementation.relabel, add_assoc]
    exact add_eq_left.2 (funext fun i => CharTwo.add_self_eq_zero _)
  have point : saltOf (encrypt H (publicKey H sk) x) ⧺ x ∘ inr = x := funext fun i => by
    cases i <;> rfl
  have valid : (X.recover H sk (encrypt H (publicKey H sk) x)).isSome := by
    simp only [Implementation.recover, agree.1, point, ite_true, Option.isSome_some]
  simp only [Implementation.oracles]
  rw [ite_eq_right fun ⟨s, h⟩ => fresh s h, agree.2]
  simp only [Implementation.encaps, twice, valid, ite_true]

theorem queries_le_cost {In Out : Type} {m ℓK h : ℕ}
    (E : ClassicalProgram (Dimensions.hashing m ℓK h) In Out) : queryCount E * h ≤ E.cost := by
  unfold queryCount ClassicalProgram.cost
  induction E.steps with
  | nil => simp
  | cons step rest ih =>
    cases step <;> simp [List.countP_cons, Step.cost, Nat.add_mul] at ih ⊢ <;> omega

/-- An eavesdropper on the basic KEM with the dimensions of ShannonKEM-1 does no better than key search
on AES-128, if decoding costs 2^172. -/
theorem eavesdropper_matches_key_search (hard : classicalLevel1.problem.IsHard (2 ^ 172))
    (ℓK h : ℕ) (price : 4 * 144 + 3 * ℓK + 5 ≤ h) (enc)
    (E : ClassicalProgram (Dimensions.hashing 144 ℓK h) (dimensions1.Transcript ⊕ Fin ℓK) Unit) :
    |dimensions1.passiveGame enc E true - dimensions1.passiveGame enc E false| ≤
      (E.cost + 2 ^ 59) / 2 ^ 143 := by
  have bound := passive_security dimensions1 _ _ loss_at_level1.1 (loss_at_level1.2.2 hard)
    144 ℓK h price enc E
  have loss : dimensions1.Φ₀ ≤ 2 ^ 29 * (7 / 8) ^ 2 := by
    have bits := Real.log_le_log (by norm_num) (show (8 * 248 : ℝ) ≤ 2 ^ 11 by norm_num)
    have two : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
    simp only [Dimensions.Φ₀, dimensions1, Real.log_pow, Nat.cast_ofNat] at bits ⊢
    generalize Real.log (8 * 248) = log at bits ⊢
    linarith
  have queries : (queryCount E : ℝ) * 128 ≤ E.cost := by
    exact_mod_cast (Nat.mul_le_mul_left _ (by omega)).trans (queries_le_cost E)
  obtain ⟨y, y0, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 = (E.cost + 2 ^ 59) / 2 ^ 143 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have cost0 : (0 : ℝ) ≤ E.cost := E.cost.cast_nonneg
  have guess : √(queryCount E / 2 ^ 144 : ℝ) ≤ y / 8 := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, hy, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith⟩
  have decode : √(dimensions1.Φ₀ * (E.cost + 2 * (2 ^ 58 : ℕ)) / 2 ^ 172 : ℝ) ≤ 7 / 8 * y :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, hy, div_le_iff₀ (by positivity)]
      push_cast
      have := mul_le_mul_of_nonneg_right loss (show (0 : ℝ) ≤ E.cost + 2 ^ 59 by positivity)
      linarith⟩
  rw [← hy]
  exact (Real.sqrt_le_left y0).1 (by linarith)

/-- Without errors or a matrix the basic KEM sends its message in the clear. One hash query and one
gate then win the passive game as well as a key of one bit allows. -/
theorem passive_game_can_be_won (h : ℕ) :
    let D : Basic.Dimensions := ⟨0, 0, 1, 1, 0⟩
    ∃ (enc : Bits (Fin 1) → Fin D.ℓB → Bits D.Row)
      (E : ClassicalProgram (Dimensions.hashing 1 1 h) (D.Transcript ⊕ Fin 1) Unit),
      E.cost = h + 1 ∧ D.passiveGame enc E true - D.passiveGame enc E false = 1 / 2 := by
  intro D
  let E : ClassicalProgram (Dimensions.hashing 1 1 h) (D.Transcript ⊕ Fin 1) Unit :=
    ⟨Unit, [.ask () (fun _ => inl (inl (inr (0 : Fin 1), inr (0 : Fin 1))))
        ⟨fun _ => inr (), fun _ _ _ => Subsingleton.elim _ _⟩,
      .gate (fun a b => a + b + 1) (inr ()) (inl (inr 0)) (inr ())], fun _ => inr ()⟩
  refine ⟨fun μ _ _ => μ 0, E, rfl, ?_⟩
  have output (H : Bits (Fin 1) → Bits (Fin 1)) (τ : Bits (D.Transcript ⊕ Fin 1)) :
      E.run (fun _ => H) τ () = H (fun _ => τ (inl (inr 0, inr 0))) 0 + τ (inr 0) + 1 := by
    let wires := Function.extend (fun _ : Fin 1 => (inr () : _ ⊕ Unit))
      (H fun _ => τ (inl (inr 0, inr 0))) (τ ⧺ 0)
    have answer : wires (inr ()) = H (fun _ => τ (inl (inr 0, inr 0))) 0 :=
      Function.Injective.extend_apply (fun _ _ _ => Subsingleton.elim _ _) _ _ 0
    have key : wires (inl (inr 0)) = τ (inr 0) := Function.extend_apply' _ _ _ nofun
    exact (Function.Injective.extend_apply (f := fun () => (inr () : _ ⊕ Unit)) (fun _ _ _ => rfl)
      (fun () => wires (inr ()) + wires (inl (inr 0)) + 1) wires ()).trans (congrArg₂ (· + · + 1) answer key)
  have run (H : Bits (Fin 1) → Bits (Fin 1)) (C : Matrix D.Row (Fin D.k) Bit) (f μ key) :
      E.accepts (fun _ => H) (D.transcript C (D.ciphertext C f fun _ _ => μ 0) ⧺ key) =
        if key = H μ then 1 else 0 := by
    have read : (fun _ : Fin 1 => D.ciphertext C f (fun _ _ => μ 0) 0 (inr 0)) = μ := funext fun i => by
      simp [Dimensions.ciphertext, syndrome, Matrix.mulVec, dotProduct, Subsingleton.elim i 0]
    have same (a b : Bits (Fin 1)) : a 0 + b 0 + 1 = 1 ↔ b = a := by
      revert a b; decide
    refine if_congr ?_ rfl rfl
    rw [output, ← same]
    exact congrArg (fun q => H q 0 + key 0 + 1 = 1) read ▸ Iff.rfl
  have real : D.passiveGame (fun μ _ _ => μ 0) E true = 1 := by
    simp only [Dimensions.passiveGame, run, ite_true, Law.ex_const]
  have random : D.passiveGame (fun μ _ _ => μ 0) E false = 1 / 2 := by
    have (μ : Bits (Fin 1)) : ((unif (Bits (Fin 1))).ex fun random =>
        (unif (Bits (Fin 1) → Bits (Fin 1))).ex fun H => if random = H μ then 1 else 0) = 1 / 2 := by
      rw [Law.ex_comm]
      refine (Law.ex_congr _ fun H => ?_).trans (Law.ex_const _ _)
      simpa [Law.pr_eq] using pr_unif_eq (H μ)
    simp only [Dimensions.passiveGame, run, Bool.false_eq_true, ite_false, this, Law.ex_const]
  rw [real, random]
  norm_num

end ShannonKEM.KEM.Sanity

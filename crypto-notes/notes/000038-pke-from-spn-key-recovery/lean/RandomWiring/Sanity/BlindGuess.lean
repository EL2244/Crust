import RandomWiring.ImaginaryFault

/-!
# Two random keys rarely encrypt a plaintext alike

For this to happen, the last round has to produce exactly the difference of the two keys. The constant before that round
makes the inputs of its S-boxes independent and uniform, and no S-box produces a given nonzero difference with
certainty.
-/

noncomputable section
namespace RandomWiring.Sanity
open Complexity

variable {F : Type} [Words F] {a h : ℕ} {N : Network F a h}

/-- A bound on the probability that an S-box has the output difference `η`. -/
def differential (η : F) : ℝ := if η = 0 then 1 else 1 - 1 / Fintype.card F

theorem ex_differential_lt_one : (unif F).ex differential < 1 := by
  have pos : (0 : ℝ) < 1 / Fintype.card F := one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  refine (Law.ex_lt_ex _ (fun η _ => ?_) ⟨1, mem_support_unif _, ?_⟩).trans_eq (Law.ex_one _)
  · unfold differential
    split_ifs <;> linarith
  · rw [differential, ite_eq_right one_ne_zero]
    linarith

theorem pr_sbox_le (adm : Admissible N.S N.M) (s s' η : F) :
    ((unif F).pr fun u => N.S (s + u) - N.S (s' + u) = η) ≤ differential η := by
  unfold differential
  split_ifs with zero
  · exact Law.pr_le_one _ _
  obtain ⟨u, other⟩ : ∃ u, ¬N.S (s + u) - N.S (s' + u) = η := by
    by_contra! always
    obtain ⟨x, y, nonAffine⟩ := adm.nonAffine (s - s') fun same =>
      zero (by rw [← always 0, sub_eq_zero.1 same, sub_self])
    have shift (x : F) : (N.S * Equiv.addRight (s - s') * N.S⁻¹) x = x + η := by
      have := always (N.S.symm x - s')
      rw [add_sub_cancel, Equiv.apply_symm_apply, show s + (N.S.symm x - s') = N.S.symm x + (s - s') by ring] at this
      exact eq_add_of_sub_eq' this
    exact nonAffine (by simp only [shift]; grind only)
  have := Law.mass_le_pr (unif F) (E := fun u => ¬N.S (s + u) - N.S (s' + u) = η) other
  rw [mass_unif, Law.pr_not] at this
  linarith

variable (N) in
/-- The matrix layer of a round. -/
def mix (η : State F a h) : State F a h := fun v => N.M.mulVec (fun j => η (v.1, j)) v.2

theorem mix_bijective (mds : IsMDS N.M) : Function.Bijective (mix N) :=
  Finite.injective_iff_bijective.1 fun η η' same => funext fun v => congrFun
    (mds.mulVec_injective (a₁ := fun j => η (v.1, j)) (a₂ := fun j => η' (v.1, j))
      (funext fun i => congrFun same (v.1, i))) v.2

theorem pr_round_le (adm : Admissible N.S N.M) (s s' η : State F a h) :
    ((unif (State F a h)).pr fun u => N.round (s + u) - N.round (s' + u) = mix N η) ≤ ∏ v, differential (η v) :=
  calc _ ≤ (unif (State F a h)).pr fun u => ∀ v, N.S (s v + u v) - N.S (s' v + u v) = η (N.W.symm v) := by
        refine Law.pr_mono _ fun u same v => ?_
        have inputs : (fun v => N.S ((s + u) (N.W v)) - N.S ((s' + u) (N.W v))) = η := (mix_bijective adm.mds).1 <| by
          rw [← same]
          funext v
          simp [mix, Network.round, Matrix.mulVec, dotProduct, mul_sub]
        simpa using congrFun inputs (N.W.symm v)
    _ ≤ ∏ v, differential (η (N.W.symm v)) := by
        rw [unif_fun, Law.pr_pi_forall _ fun v u => N.S (s v + u) - N.S (s' v + u) = η (N.W.symm v)]
        exact Finset.prod_le_prod₀ (fun _ _ => Law.pr_nonneg _ _) fun v _ => pr_sbox_le adm _ _ _
    _ = _ := Equiv.prod_comp N.W.symm fun v => differential (η v)

theorem cipher_add_single (f : ℕ → State F a h → State F a h) (c : RoundKeys F a h) (k x u : State F a h) (r : ℕ) :
    N.cipher r f (c + Pi.single r u) k x = N.cipher r f c k x + u := by
  have lower (ℓ) (lt : ℓ < r) : N.cipher ℓ f (c + Pi.single r u) k x = N.cipher ℓ f c k x := by
    induction ℓ with
    | zero => simp [Network.cipher, Network.encrypt, lt.ne]
    | succ ℓ ih => exact congrArg₂ (N.round · + ·) (ih (by omega)) (by simp [lt.ne])
  cases r with
  | zero => simp [Network.cipher, Network.encrypt, add_assoc]
  | succ r =>
    exact (congrArg₂ (N.round · + ·) (lower r r.lt_succ_self) (by simp [add_assoc])).trans (add_assoc _ _ _).symm

/-- Over the constants, two keys with the difference `mix N η` agree on a plaintext with small probability. -/
theorem pr_agree_le (adm : Admissible N.S N.M) {T : Finset ℕ} {r : ℕ} (random : r ∈ T) (fixed : RoundKeys F a h)
    (k x η : State F a h) : ((randomOn T fixed).pr fun c =>
      N.cipher (r + 1) (fun _ k => k) c k x = N.cipher (r + 1) (fun _ k => k) c (k + mix N η) x) ≤
      ∏ v, differential (η v) := by
  let Agree (c : RoundKeys F a h) : Prop :=
    N.cipher (r + 1) (fun _ k => k) c k x = N.cipher (r + 1) (fun _ k => k) c (k + mix N η) x
  have shift (u : State F a h) :
      (randomOn T fixed).pr (fun c => Agree (c + Pi.single r u)) = (randomOn T fixed).pr Agree :=
    congrArg (·.pr Agree) <| Rereadable.map_randomOn (levels := {r}) (Δ := fun _ => Pi.single r u)
      ⟨fun _ ℓ ne => by simp [show ℓ ≠ r by simpa using ne], fun _ _ _ => rfl⟩ (by simpa using random) fixed 0
  refine ((Law.ex_congr (unif _) shift).trans (Law.ex_const _ _)).symm.trans_le ?_
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun c => le_trans (Law.pr_mono _ fun u agree => ?_)
    (pr_round_le adm (N.cipher r (fun _ k => k) c k x) (N.cipher r (fun _ k => k) c (k + mix N η) x) η))
  rw [← cipher_add_single, ← cipher_add_single]
  have agree : N.round (N.cipher r (fun _ k => k) (c + Pi.single r u) k x) + (k + _) =
    N.round (N.cipher r (fun _ k => k) (c + Pi.single r u) (k + mix N η) x) + (k + mix N η + _) := agree
  linear_combination agree

/-- The probability that two uniform keys agree on a uniform plaintext. -/
def agreement {X : Type} [Finite X] [Nonempty X] (E : X → X → X) : ℝ :=
  (unif X).ex fun x => (unif X).ex fun k => (unif X).pr fun k' => E k x = E k' x

theorem ex_agreement_le (adm : Admissible N.S N.M) {T : Finset ℕ} {r : ℕ} (random : r ∈ T) (fixed : RoundKeys F a h) :
    ((randomOn T fixed).ex fun c => agreement (N.cipher (r + 1) (fun _ k => k) c)) ≤
      (unif F).ex differential ^ (h * a) := by
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun x => ?_)
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun k => ?_)
  refine (Law.ex_comm _ _ _).trans_le ?_
  rw [← ex_unif_comp (law_add_left k), ← ex_unif_comp (law_bijective (mix_bijective adm.mds))]
  refine (Law.ex_mono_support _ fun η _ => pr_agree_le adm random fixed k x η).trans_eq ?_
  rw [ex_unif_prod fun (_ : Position a h) (η : F) => differential η]
  simp

/-- If one key is approximately equivalent to more than 3/4 of all keys, then two uniform keys often agree. -/
theorem le_agreement {X : Type} [Bits X] [Finite X] [Nonempty X] (two_le : 2 ≤ len X) {E : X → X → X} {guess : X}
    (good : 3 / 4 < (unif X).pr (ApproxEquivalent E guess)) : 1 / 8 ≤ agreement E := by
  classical
  have half : 1 / (len X : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast two_le)
  have mean : 3 / 8 ≤ (unif X).ex fun x => (unif X).pr fun k => E guess x = E k x := by
    have := Law.pr_le_ex (unif X) (E := ApproxEquivalent E guess)
      (φ := fun k => 2 * (unif X).pr fun x => E guess x = E k x)
      (fun _ => mul_nonneg zero_le_two (Law.pr_nonneg _ _)) fun k close => by
        rw [ApproxEquivalent, Law.pr_not] at close
        linarith
    rw [Law.ex_const_mul] at this
    exact le_of_le_of_eq (b := (unif X).ex fun k => (unif X).pr fun x => E guess x = E k x)
      (by linarith) (Law.ex_comm _ _ _)
  refine le_trans (by nlinarith) ((Law.ex_sq_le _ fun x => (unif X).pr fun k => E guess x = E k x).trans
    (Law.ex_mono_support _ fun x _ => ?_))
  rw [sq, ← Law.pr_prod_and]
  exact Law.pr_mono ((unif X).prod (unif X)) (E' := fun k => E k.1 x = E k.2 x) fun k both => both.1.symm.trans both.2

end RandomWiring.Sanity

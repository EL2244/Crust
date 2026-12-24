import OneUnknown.Background.Reductions

/-!
# LWE samples for a fixed secret

In the proofs, samples and unknowns are indexed by any finite types, and the errors have any joint law.
-/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

/-- A matrix and its labels. -/
abbrev Samples (ι κ : Type) (q : ℕ) := Matrix ι κ (ZMod q) × (ι → ZMod q)

/-- A row and its label. -/
abbrev Sample (κ : Type) (q : ℕ) := (κ → ZMod q) × ZMod q

variable {n m q Q : ℕ} {ι ι₁ ι₂ κ κ' : Type}

def row (x : Samples ι κ q) (i : ι) : Sample κ q := (x.1 i, x.2 i)

def stack (rows : ι → Sample κ q) : Samples ι κ q := (of fun i => (rows i).1, fun i => (rows i).2)

variable [NeZero q] [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [Fintype κ']

/-- Samples with the secret `s` and a vector of errors from `χ`. -/
def samples (χ : Law (ι → ZMod q)) (s : κ → ZMod q) : Law (Samples ι κ q) := do
  let A ← unif (Matrix ι κ (ZMod q))
  let e ← χ
  pure (A, A *ᵥ s + e)

/-- One sample with the secret `s` and an error from `χ`. -/
def sample (χ : Law (ZMod q)) (s : κ → ZMod q) : Law (Sample κ q) := do
  let z ← unif (κ → ZMod q)
  let e ← χ
  pure (z, z ⬝ᵥ s + e)

/-- Two independent blocks of samples with the same secret. -/
def twoBlocks (χ₁ : Law (ι₁ → ZMod q)) (χ₂ : Law (ι₂ → ZMod q)) (s : κ → ZMod q) :
    Law (Samples ι₁ κ q × Samples ι₂ κ q) :=
  (samples χ₁ s).prod (samples χ₂ s)

theorem LWE_eq (ψ : Law ℤ) : LWE n m q ψ = decision (unif _) (samples ((modulo q ψ).iid (Fin m))) :=
  congrArg versusUniform <|
    Law.bind_comm (unif _) (unif _) fun A s => ((modulo q ψ).iid (Fin m)).map fun e => (A, A *ᵥ s + e)

theorem searchLWE_eq (ψ : Law ℤ) : searchLWE n m q ψ = search (unif _) (samples ((modulo q ψ).iid (Fin m))) :=
  funext fun D => Law.ex_comm (unif _) (unif _) fun A s => 𝔼 e ← (modulo q ψ).iid (Fin m), (D (A, A *ᵥ s + e)).mass s

/-- With independent errors, the samples are independent. -/
theorem samples_pi (χ : ι → Law (ZMod q)) (s : κ → ZMod q) :
    samples (.pi χ) s = (Law.pi fun i => sample (χ i) s).map stack := by
  have rows : unif (Matrix ι κ (ZMod q)) = (unif (κ → ZMod q)).iid ι := unif_fun _ _
  simp only [samples, sample, rows, Law.bind_eq, Law.pure_eq, Law.pi_bind, Law.pi_pure]
  rfl

/-- Uniform samples are LWE samples with uniform errors. -/
theorem samples_unif (s : κ → ZMod q) : samples (unif (ι → ZMod q)) s = unif _ :=
  Law.ext' fun F => (Law.ex_congr _ fun A => ex_add_left (A *ᵥ s) fun b => F (A, b)).trans (ex_unif_pair F).symm

theorem sample_unif (s : κ → ZMod q) : sample (unif (ZMod q)) s = unif _ :=
  Law.ext' fun F => (Law.ex_congr _ fun z => ex_add_left (z ⬝ᵥ s) fun h => F (z, h)).trans (ex_unif_pair F).symm

theorem twoBlocks_unif (s : κ → ZMod q) : twoBlocks (unif (ι₁ → ZMod q)) (unif (ι₂ → ZMod q)) s = unif _ := by
  rw [twoBlocks, samples_unif, samples_unif, unif_prod_unif]

theorem iid_modulo (ψ : Law ℤ) : (modulo q ψ).iid ι = (ψ.iid ι).map fun e i => (e i : ZMod q) := Law.pi_map _ _

theorem iid_convolution (ψ ψ' : Law ℤ) : (modulo q (convolution ψ ψ')).iid ι =
    ((modulo q ψ).iid ι).bind fun e => ((modulo q ψ').iid ι).map (e + ·) := by
  have : modulo q (convolution ψ ψ') = (modulo q ψ).bind fun e => (modulo q ψ').map (e + ·) :=
    Law.ext' fun F => by simp [modulo, convolution]
  simp only [this, Law.iid, Law.pi_bind, Law.pi_map]
  rfl

/-! ## Rearranging an instance -/

/-- Deal the samples into two blocks, and discard any that are left over. -/
theorem deal (σ : Law (κ → ZMod q)) (χ : Law (ZMod q)) (ι₁ ι₂ : Type) [Fintype ι₁] [Fintype ι₂]
    (enough : card ι₁ + card ι₂ ≤ card ι) :
    ReducesBoth σ (samples (χ.iid ι)) σ (twoBlocks (χ.iid ι₁) (χ.iid ι₂)) Q 0 0 := by
  obtain ⟨f⟩ : Nonempty (ι₁ ⊕ ι₂ ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using enough)
  let T (x : Samples ι κ q) := (stack fun i => row x (f (.inl i)), stack fun i => row x (f (.inr i)))
  have dealt (χ : Law (ZMod q)) (s) : (samples (χ.iid ι) s).map T = twoBlocks (χ.iid ι₁) (χ.iid ι₂) s := by
    have := congrArg (Law.map · fun rows => (stack (rows ∘ .inl), stack (rows ∘ .inr)))
      ((Law.pi_map_comp (fun _ => sample χ s) f.injective).trans (Law.pi_sumElim _))
    simp only [twoBlocks, samples_pi]
    exact this
  refine .of_close (fun x => .pure (T x)) (by unfold T; program; cost) (fun s => .of_eq (dealt χ s) le_rfl) ?_
  have := dealt (unif _) 0
  rwa [← unif_fun, ← unif_fun, ← unif_fun, samples_unif, twoBlocks_unif] at this

/-- The unknowns can be renamed. -/
theorem rename_unknowns (χ : Law (ι → ZMod q)) (name : κ' ≃ κ) :
    ReducesBoth (unif (κ → ZMod q)) (samples χ) (unif (κ' → ZMod q)) (samples χ) Q 0 0 := by
  let T (x : Samples ι κ q) : Samples ι κ' q := (of fun i j => x.1 i (name j), x.2)
  have renamed (χ : Law (ι → ZMod q)) (s) : (samples χ s).map T = samples χ (s ∘ name) := Law.ext' fun F => by
    refine Eq.trans (Law.ex_congr (unif _) fun A => ?_) (ex_additive (fun A => (T (A, 0)).1) (fun _ _ => rfl)
      (fun A => ⟨of fun i j => A i (name.symm j), by ext; simp [T]⟩) fun A => 𝔼 e ← χ, F (A, A *ᵥ (s ∘ name) + e))
    rw [show (T (A, 0)).1 *ᵥ (s ∘ name) = A *ᵥ s from funext fun i => name.sum_comp fun j => A i j * s j]
    rfl
  have secret (F : (κ' → ZMod q) → ℝ) : 𝔼 s : κ → ZMod q, F (s ∘ name) = 𝔼 s : κ' → ZMod q, F s :=
    ex_unif_equiv (name.symm.arrowCongr (.refl _)) F
  constructor
  · refine (Reduces.of_eq (fun x => .pure (T x)) (by unfold T; program; cost) (Law.ext' fun F => ?_) ?_).mono le_rfl
      fun ε => (add_zero ε).ge
    · exact Eq.trans (Law.ex_congr (unif _) fun s => congrArg (·.ex F) (renamed χ s))
        (secret fun s => (samples χ s).ex F)
    · have := renamed (unif _) 0
      rwa [samples_unif, samples_unif] at this
  · refine .intro (fun D x => (D (T x)).map fun s j => s (name.symm j)) (by unfold T; program; cost) fun D ε h => ?_
    rw [add_zero, search, ← secret]
    refine le_trans (Law.ex_mono _ fun s => ?_) h
    rw [← renamed]
    exact Law.pr_mono ((samples χ s).bind fun x => D (T x)) (E' := fun y => (fun j => y (name.symm j)) = s) (by simp)

/-! ## Secrets with a unit entry -/

/-- Some entry of `s` is a unit. -/
def HasUnit (s : κ → ZMod q) : Prop := ∃ j, IsUnit (s j)

omit [NeZero q] in
theorem pr_not_hasUnit (χ : Law (ZMod q)) : (χ.iid κ).pr (¬ HasUnit ·) = nonUnit χ ^ card κ := by
  simpa only [HasUnit, not_exists, nonUnit] using χ.pr_iid_forall (ι := κ) (¬ IsUnit ·)

theorem pr_unif_not_hasUnit : (unif (Fin n → ZMod q)).pr (¬ HasUnit ·) = ν q ^ n := by
  rw [unif_fun, pr_not_hasUnit, Fintype.card_fin, ν]

omit [NeZero q] in
theorem HasUnit.exists_dotProduct {s : κ → ZMod q} (h : HasUnit s) (y : ZMod q) : ∃ z, z ⬝ᵥ s = y := by
  classical
  obtain ⟨j, unit⟩ := h
  exact ⟨Pi.single j (y * (s j)⁻¹), by simp [mul_assoc, ZMod.inv_mul_of_unit _ unit]⟩

/-- The inner product of such a secret with a uniform row is uniform. -/
theorem HasUnit.ex_dotProduct {s : κ → ZMod q} (h : HasUnit s) (F : ZMod q → ℝ) :
    𝔼 z : κ → ZMod q, F (z ⬝ᵥ s) = 𝔼 y : ZMod q, F y :=
  ex_additive (· ⬝ᵥ s) (fun _ _ => add_dotProduct ..) h.exists_dotProduct F

theorem HasUnit.ex_mulVec {s : κ → ZMod q} (h : HasUnit s) (F : (ι → ZMod q) → ℝ) :
    𝔼 A : Matrix ι κ (ZMod q), F (A *ᵥ s) = 𝔼 y : ι → ZMod q, F y := by
  choose z hz using h.exists_dotProduct
  exact ex_additive (· *ᵥ s) (fun _ _ => add_mulVec ..) (fun y => ⟨of (z ∘ y), funext fun i => hz (y i)⟩) F

theorem ν_nonneg : 0 ≤ ν q := Law.pr_nonneg _ _

theorem ν_lt_one : ν q < 1 := by
  rw [ν, nonUnit, Law.pr_not]
  exact sub_lt_self _ (pr_unif_pos ⟨1, isUnit_one⟩)

/-- Euler's totient counts the units. -/
theorem ν_eq_totient : ν q = 1 - q.totient / q := by
  rw [ν, nonUnit, Law.pr_not, pr_unif', Nat.card_zmod, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod q)).toEquiv]
  rfl

/-- Modulo a power of the prime `ρ`, one residue in `ρ` is not a unit. -/
theorem ν_prime_power {ρ e : ℕ} (prime : ρ.Prime) (positive : 0 < e) (hq : ρ ^ e = q) : ν q = (ρ : ℝ)⁻¹ := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 positive
  have := prime.pos
  rw [ν_eq_totient, ← hq, Nat.totient_prime_pow_succ prime]
  push_cast [prime.one_le]
  field

theorem ν_le_half (power : IsPrimePow q) : ν q ≤ 2⁻¹ := by
  obtain ⟨ρ, e, prime, positive, hq⟩ := (isPrimePow_nat_iff q).1 power
  rw [ν_prime_power prime positive hq]
  exact inv_anti₀ two_pos (mod_cast prime.two_le)

omit [NeZero q] in
theorem isUnit_intCast_iff {ρ e : ℕ} (prime : ρ.Prime) (positive : 0 < e) (hq : ρ ^ e = q) (x : ℤ) :
    IsUnit (x : ZMod q) ↔ ¬ (ρ : ℤ) ∣ x := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, ← hq, Nat.cast_pow, IsCoprime.pow_left_iff positive,
    (Nat.prime_iff_prime_int.1 prime).coprime_iff_not_dvd]

end OneUnknown

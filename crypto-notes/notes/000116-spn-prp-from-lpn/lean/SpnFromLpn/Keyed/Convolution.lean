import Shared.Probability.Basic

/-!
# Products of independent random elements

If `μ` and `ν` are laws on a monoid, then `μ * ν` is the law of the product of independent samples. A circuit whose parts
have independent keys is such a product, so that most of what we do with circuits is algebra in this monoid.
-/

noncomputable section
namespace SpnFromLpn

variable {M M' : Type} [Monoid M] [Monoid M'] {μ μ' ν ν' : Law M} {ε δ : ℝ}

scoped instance : Mul (Law M) := ⟨fun μ ν => μ.bind fun a => ν.map (a * ·)⟩
scoped instance : One (Law M) := ⟨Law.pure 1⟩

theorem mul_eq_bind (μ ν : Law M) : μ * ν = μ.bind fun a => ν.map (a * ·) := rfl
theorem mul_eq_bind' (μ ν : Law M) : μ * ν = ν.bind fun b => μ.map (· * b) := Law.bind_comm _ _ _
theorem one_eq_pure : (1 : Law M) = Law.pure 1 := rfl
theorem ex_mul (μ ν : Law M) (φ : M → ℝ) : (μ * ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a * b) := rfl
theorem ex_one (φ : M → ℝ) : (1 : Law M).ex φ = φ 1 := rfl
theorem pr_mul (μ ν : Law M) (E : M → Prop) : (μ * ν).pr E = μ.ex fun a => ν.pr fun b => E (a * b) := rfl
theorem pr_mul' (μ ν : Law M) (E : M → Prop) : (μ * ν).pr E = ν.ex fun b => μ.pr fun a => E (a * b) :=
  Law.ex_comm _ _ _

scoped instance : Monoid (Law M) where
  mul_assoc _ _ _ := Law.ext' fun _ => by simp only [ex_mul, mul_assoc]
  one_mul _ := Law.ext' fun _ => by simp only [ex_mul, ex_one, one_mul]
  mul_one _ := Law.ext' fun _ => by simp only [ex_mul, ex_one, mul_one]

theorem pure_mul (a : M) (μ : Law M) : Law.pure a * μ = μ.map (a * ·) := rfl
theorem mul_pure (μ : Law M) (a : M) : μ * Law.pure a = μ.map (· * a) := rfl

/-- A power is the product of that many independent samples. -/
theorem pow_eq_map_iid (μ : Law M) (n : ℕ) : μ ^ n = (μ.iid (Fin n)).map fun x => (List.ofFn x).prod := by
  induction n with
  | zero => simp only [pow_zero, List.ofFn_zero, List.prod_nil, Law.map_const, one_eq_pure]
  | succ n ih =>
    rw [pow_succ', ih, Law.iid, Law.iid, Law.pi_finCons]
    exact Law.ext' fun φ => by simp [ex_mul, List.ofFn_succ]

/-! ## Homomorphisms and inverses -/

/-- A homomorphism acts on laws. -/
def mapHom (f : M →* M') : Law M →* Law M' where
  toFun μ := μ.map f
  map_one' := Law.ext' fun _ => by simp only [Law.ex_map, ex_one, map_one]
  map_mul' _ _ := Law.ext' fun _ => by simp only [Law.ex_map, ex_mul, map_mul]

theorem one_map (f : M →* M') : (1 : Law M).map f = 1 := map_one (mapHom f)
theorem mul_map (f : M →* M') (μ ν : Law M) : (μ * ν).map f = μ.map f * ν.map f := map_mul (mapHom f) μ ν
theorem pow_map (f : M →* M') (μ : Law M) (n : ℕ) : (μ ^ n).map f = μ.map f ^ n := map_pow (mapHom f) μ n

theorem mul_map_inv {G : Type} [Group G] (μ ν : Law G) : (μ * ν).map (·⁻¹) = ν.map (·⁻¹) * μ.map (·⁻¹) :=
  Law.ext' fun _ => by
    simp only [Law.ex_map, ex_mul, mul_inv_rev]
    exact Law.ex_comm _ _ _

/-! ## Values -/

theorem mem_support_mul {c : M} : c ∈ (μ * ν).support ↔ ∃ a ∈ μ.support, ∃ b ∈ ν.support, a * b = c := by
  simp only [mul_eq_bind, Law.mem_support_bind, Law.mem_support_map]

theorem mem_support_one {c : M} : c ∈ (1 : Law M).support ↔ c = 1 := by
  rw [one_eq_pure, Law.support_pure, Finset.mem_singleton]

theorem mul_mem_support {a b : M} (ha : a ∈ μ.support) (hb : b ∈ ν.support) : a * b ∈ (μ * ν).support :=
  mem_support_mul.2 ⟨a, ha, b, hb, rfl⟩

/-- The laws with all their values in `H`. -/
def valuesIn (H : Submonoid M) : Submonoid (Law M) where
  carrier := {μ | ∀ a ∈ μ.support, a ∈ H}
  one_mem' _ h := mem_support_one.1 h ▸ H.one_mem
  mul_mem' hμ hν c h := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul.1 h
    exact H.mul_mem (hμ a ha) (hν b hb)

theorem commute_of_support (h : ∀ a ∈ μ.support, ∀ b ∈ ν.support, Commute a b) : Commute μ ν := by
  rw [Commute, SemiconjBy, mul_eq_bind, mul_eq_bind']
  exact Law.bind_congr_support _ fun a ha => Law.map_congr_support _ (h a ha)

/-! ## Replacing factors by close ones -/

theorem close_mul (h : Close ε μ μ') (h' : Close δ ν ν') : Close (ε + δ) (μ * ν) (μ' * ν') :=
  h.bind_bind fun _ => h'.map _

theorem close_pow (h : Close ε μ ν) (n : ℕ) : Close (n * ε) (μ ^ n) (ν ^ n) := by
  induction n with
  | zero => simpa using Close.refl _
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using close_mul ih h

end SpnFromLpn

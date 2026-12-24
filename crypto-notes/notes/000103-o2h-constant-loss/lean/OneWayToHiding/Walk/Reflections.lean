import OneWayToHiding.Walk.Space

/-! # The two parts of a step are reflections

Part (1) treats the states that are next to a crucial query by a *mirror*, and all others as if the query were answered.
Answering crucial queries by one of the oracles is just one more mirror. -/

noncomputable section
namespace OneWayToHiding.Walk
open Matrix Shared.Quantum Finset
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : BlockSetting ι) (n : ℕ) (Ψ Φ : History ι n)

/-! ## Part (2), and the initial state -/

/-- The reflection X. -/
def advance : Module.End ℝ (History ι n) where
  toFun Ψ := .mk (s.crossBlocks Ψ) <| by
    rintro (i | i) hi ⟨_ | _, f⟩ <;> simp [BlockSetting.crossBlocks, Ψ.beyond (c := .startOf i) hi, Ψ.beyond (c := .endOf i) hi]
  map_add' Ψ Φ := by by_entries i f <;> simp [BlockSetting.crossBlocks, mulVec_add]
  map_smul' r Ψ := by by_entries i f <;> simp [BlockSetting.crossBlocks, mulVec_smul]

@[simp] theorem advance_startOf (i f) : advance s n Ψ (.startOf i) (false, f) = (s.block i)ᴴ *ᵥ Ψ (.endOf i) (false, f) := rfl
@[simp] theorem advance_endOf (i f) : advance s n Ψ (.endOf i) (false, f) = s.block i *ᵥ Ψ (.startOf i) (false, f) := rfl
@[simp] theorem advance_inactive (c f) : advance s n Ψ c (true, f) = Ψ c (true, f) := by cases c <;> rfl

theorem isReflection_advance : IsReflection (advance s n) where
  twice Ψ := by
    by_entries i f <;>
      simp [IsIsometry.conjTranspose_mul (s.block_isUnitary _), IsIsometry.mul_conjTranspose (s.block_isUnitary _)]
  symm Ψ Φ := by
    simp only [History.inner_eq, sumClock]
    exact sum_congr rfl fun i _ => by simp [Fintype.sum_prod_type, reBraket_mulVec]; ring

/-- The vector b: her initial state waits at the start. -/
def initial [NeZero n] : History ι n := .mk (fun | .startOf 0, (true, false) => s.start | _, _ => 0) <| by
  rintro ((_ | i) | i) <;> simp [Clock.block, NeZero.ne n]

@[simp] theorem initial_apply [NeZero n] (c x) :
    initial s n c x = match c, x with | .startOf 0, (true, false) => s.start | _, _ => 0 := rfl

theorem inner_initial [NeZero n] : ⟪initial s n, Ψ⟫ = reBraket s.start (Ψ (.startOf 0) (true, false)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  simp [History.inner_eq, sumClock_succ, Fintype.sum_prod_type]

/-- The least-squares problem of a walk along `n` blocks. -/
@[simps] def problem [NeZero n] : Problem (History ι n) where
  X := advance s n
  b := initial s n
  r := n / (n + 1)
  isReflection := isReflection_advance s n
  X_b := by by_entries i f <;> simp
  unit := by
    rw [norm_eq_sqrt_real_inner, inner_initial, Real.sqrt_eq_one]; exact (reBraket_self s.start).trans s.start_isState
  r_nonneg := by positivity
  r_lt_one := by bound

/-! ## Part (1), if all queries are answered -/

/-- The change of sign of the accepting states. -/
def verdict : Op ι := 1 - 2 • proj s.accepting

theorem conjTranspose_verdict : (verdict s)ᴴ = verdict s := by
  simp only [verdict, two_smul, conjTranspose_sub, conjTranspose_add, conjTranspose_one, conjTranspose_proj]

theorem verdict_mul_self : verdict s * verdict s = 1 := by
  simp only [verdict, two_smul, mul_sub, sub_mul, mul_add, add_mul, (isProjection_proj _).mul_self, mul_one, one_mul]; abel

/-- The entries of R_O Ψ. -/
def passEntries (O : ℕ → Op ι) : WalkState ι := fun c x => match c with
  | .startOf 0 => turn √(2 * n + 1) Ψ c x
  | .startOf (i + 1) => if x.1 then -Ψ c x else if i + 1 < n then O i *ᵥ Ψ (.endOf i) x else Ψ c x
  | .endOf i => if x.1 then -Ψ c x else if i + 1 < n then (O i)ᴴ *ᵥ Ψ (.startOf (i + 1)) x else verdict s *ᵥ Ψ c x

theorem passEntries_beyond (O : ℕ → Op ι) (c : Clock) (hc : n ≤ c.block) (x) : passEntries s n Ψ O c x = 0 := by
  rcases c with (_ | i) | i
  · simp [passEntries, Ψ.beyond hc]
  all_goals simp [passEntries, Ψ.beyond hc, show ¬i + 1 < n by simp only [Clock.block] at hc; omega]

/-- The reflection R_O. -/
def pass (O : ℕ → Op ι) : Module.End ℝ (History ι n) where
  toFun Ψ := .mk (passEntries s n Ψ O) (passEntries_beyond s n Ψ O)
  map_add' Ψ Φ := by
    ext1 c z f
    rcases c with (_ | i) | i <;>
      simp only [History.mk_apply, passEntries, map_add, History.add_apply, Pi.add_apply, mulVec_add] <;> split_ifs <;> module
  map_smul' r Ψ := by
    ext1 c z f
    rcases c with (_ | i) | i <;> simp [passEntries, mulVec_smul]

variable {O : ℕ → Op ι}

@[simp] theorem pass_first (x) : pass s n O Ψ (.startOf 0) x = turn √(2 * n + 1) Ψ (.startOf 0) x := rfl

@[simp] theorem pass_startOf (i x) : pass s n O Ψ (.startOf (i + 1)) x =
    if x.1 then -Ψ (.startOf (i + 1)) x else if i + 1 < n then O i *ᵥ Ψ (.endOf i) x else Ψ (.startOf (i + 1)) x := rfl

@[simp] theorem pass_endOf (i x) : pass s n O Ψ (.endOf i) x =
    if x.1 then -Ψ (.endOf i) x else if i + 1 < n then (O i)ᴴ *ᵥ Ψ (.startOf (i + 1)) x else verdict s *ᵥ Ψ (.endOf i) x := rfl

/-- The queries `O` agree with the extractor's wherever they are not crucial. -/
structure IsOracle (O : ℕ → Op ι) : Prop where
  unitary : ∀ i, IsUnitary (O i)
  commute : ∀ i, O i * proj (s.crucial i) = proj (s.crucial i) * O i
  agree : ∀ i, O i * (1 - proj (s.crucial i)) = s.O i * (1 - proj (s.crucial i))

theorem isOracle : IsOracle s s.O := ⟨fun i => (s.isQuery i _ (by simp)).1, fun i => (s.isQuery i _ (by simp)).2, fun _ => rfl⟩

theorem isOracle₀ : IsOracle s s.O₀ :=
  ⟨fun i => (s.isQuery i _ (by simp)).1, fun i => (s.isQuery i _ (by simp)).2, fun i => s.agree i _ (by simp)⟩

theorem isOracle₁ : IsOracle s s.O₁ :=
  ⟨fun i => (s.isQuery i _ (by simp)).1, fun i => (s.isQuery i _ (by simp)).2, fun i => s.agree i _ (by simp)⟩

variable {s} in
theorem IsOracle.commute_inverse (h : IsOracle s O) (i : ℕ) : (O i)ᴴ * proj (s.crucial i) = proj (s.crucial i) * (O i)ᴴ := by
  simpa using congrArg conjTranspose (h.commute i).symm

theorem isReflection_pass [NeZero n] (h : IsOracle s O) : IsReflection (pass s n O) where
  twice Ψ := by
    ext1 c z f
    rcases c with (_ | i) | i
    · exact congrArg (· (.startOf 0) (z, f)) (turn_turn √(2 * n + 1) Ψ)
    all_goals cases z <;> by_cases hi : i + 1 < n <;>
      simp [hi, IsIsometry.conjTranspose_mul (h.unitary _), IsIsometry.mul_conjTranspose (h.unitary _), verdict_mul_self]
  symm Ψ Φ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
    simp only [History.inner_eq, sumClock_succ]
    refine congrArg₂ _ (congrArg₂ _ ?_ (sum_congr rfl fun i hi => ?_)) ?_
    · simp [Fintype.sum_prod_type]; ring
    · simp [Fintype.sum_prod_type, mem_range.1 hi, reBraket_mulVec]; ring
    · simp [Fintype.sum_prod_type, reBraket_mulVec, conjTranspose_verdict]

/-! ## The states that are next to a crucial query -/

def crucialAt : Clock → Op ι
  | .startOf 0 => 0
  | .startOf (i + 1) | .endOf i => if i + 1 < n then proj (s.crucial i) else 0

theorem isProjection_crucialAt (c : Clock) : IsStarProjection (crucialAt s n c) := by
  rcases c with (_ | i) | i
  · exact .zero _
  all_goals rw [crucialAt]; split_ifs; exacts [isProjection_proj _, .zero _]

/-- The projector Π. -/
def crucialPart : Module.End ℝ (History ι n) where
  toFun Ψ := .mk (fun c x => crucialAt s n c *ᵥ Ψ c x) fun c hc x => by simp [Ψ.beyond hc]
  map_add' _ _ := by ext1; simp [mulVec_add]
  map_smul' _ _ := by ext1; simp [mulVec_smul]

@[simp] theorem crucialPart_apply (c x) : crucialPart s n Ψ c x = crucialAt s n c *ᵥ Ψ c x := rfl

@[simp] theorem crucialPart_twice : crucialPart s n (crucialPart s n Ψ) = crucialPart s n Ψ := by
  ext1 c z f; simp [(isProjection_crucialAt s n c).mul_self]

theorem inner_crucialPart : ⟪crucialPart s n Ψ, Φ⟫ = ⟪Ψ, crucialPart s n Φ⟫ := by
  simp only [History.inner_eq, crucialPart_apply, reBraket_mulVec, fun c => (isProjection_crucialAt s n c).isHermitian.eq]

theorem crucialPart_mix (α β γ δ : ℝ) : crucialPart s n (mix α β γ δ Ψ) = mix α β γ δ (crucialPart s n Ψ) := by
  ext1 c z f; simp only [crucialPart_apply, mix_apply, mulVec_add, mulVec_smul]

/-- Away from crucial queries, all oracles give the same walk. -/
theorem pass_agree (h : IsOracle s O) : pass s n O (Ψ - crucialPart s n Ψ) = pass s n s.O (Ψ - crucialPart s n Ψ) := by
  have inverse (i) : (O i)ᴴ * (1 - proj (s.crucial i)) = (s.O i)ᴴ * (1 - proj (s.crucial i)) := by
    have := congrArg conjTranspose (h.agree i)
    simpa [mul_sub, h.commute_inverse, (isOracle s).commute_inverse] using this
  have quiet (i) (ψ : Ket ι) : ψ - proj (s.crucial i) *ᵥ ψ = (1 - proj (s.crucial i)) *ᵥ ψ := by rw [sub_mulVec, one_mulVec]
  ext1 c z f
  rcases c with (_ | i) | i
  · rfl
  all_goals by_cases hi : i + 1 < n <;> simp [-map_sub, hi, crucialAt, quiet, h.agree, inverse]

/-! ## Mirrors -/

/-- A mirror is a reflection that keeps crucial states crucial. -/
structure IsMirror (M : Module.End ℝ (History ι n)) : Prop extends IsReflection M where
  commute : ∀ Ψ, crucialPart s n (M Ψ) = M (crucialPart s n Ψ)

theorem isMirror_turn (u : ℝ) : IsMirror s n (turn u) := ⟨isReflection_turn u, fun _ => crucialPart_mix ..⟩

theorem isMirror_flipFlag : IsMirror s n flipFlag :=
  ⟨isReflection_flipFlag, fun Ψ => by ext1 c z f; cases z <;> simp [mulVec_neg]⟩

theorem isMirror_pass [NeZero n] (h : IsOracle s O) : IsMirror s n (pass s n O) := ⟨isReflection_pass s n h, fun Ψ => by
  ext1 c z f
  rcases c with (_ | i) | i
  · simp [crucialAt]
  all_goals cases z <;> by_cases hi : i + 1 < n <;> simp [hi, crucialAt, mulVec_neg, h.commute, h.commute_inverse]⟩

/-- Part (1) of a step, with the mirror `M`. -/
def reflect (M : Module.End ℝ (History ι n)) : Module.End ℝ (History ι n) :=
  pass s n s.O * (1 - crucialPart s n) + M * crucialPart s n

variable {M : Module.End ℝ (History ι n)}

theorem reflect_eq (h : IsOracle s O) : reflect s n M Ψ = pass s n O (Ψ - crucialPart s n Ψ) + M (crucialPart s n Ψ) := by
  rw [pass_agree s n Ψ h]; rfl

theorem reflect_pass (h : IsOracle s O) : reflect s n (pass s n O) Ψ = pass s n O Ψ := by
  rw [reflect_eq s n Ψ h, ← map_add, sub_add_cancel]

theorem reflect_sub_reflect (M M' : Module.End ℝ (History ι n)) :
    reflect s n M Ψ - reflect s n M' Ψ = M (crucialPart s n Ψ) - M' (crucialPart s n Ψ) := by
  rw [reflect_eq s n Ψ (isOracle s), reflect_eq s n Ψ (isOracle s), add_sub_add_left_eq_sub]

variable {s n} [NeZero n]

theorem IsMirror.crucialPart_reflect (hM : IsMirror s n M) : crucialPart s n (reflect s n M Ψ) = M (crucialPart s n Ψ) := by
  rw [reflect_eq s n Ψ (isOracle s), map_add, (isMirror_pass s n (isOracle s)).commute, hM.commute, map_sub, crucialPart_twice,
    sub_self, map_zero, zero_add]

theorem IsMirror.isReflection_reflect (hM : IsMirror s n M) : IsReflection (reflect s n M) where
  twice Ψ := by
    rw [reflect_eq s n _ (isOracle s), hM.crucialPart_reflect, hM.twice, reflect_eq s n _ (isOracle s), add_sub_cancel_right,
      (isMirror_pass s n (isOracle s)).twice, sub_add_cancel]
  symm Ψ Φ := by
    have hP := isMirror_pass s n (isOracle s)
    simp only [reflect_eq s n _ (isOracle s), map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hP.symm _ _, hM.symm _ _, inner_crucialPart, hP.commute, hM.commute]

end OneWayToHiding.Walk

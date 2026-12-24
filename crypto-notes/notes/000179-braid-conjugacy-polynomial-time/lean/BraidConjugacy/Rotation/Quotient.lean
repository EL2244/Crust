import BraidConjugacy.Rotation.Spine

/-!
# The quotient by a rotation

Suppose that the `q`-th power of the braid `δ` is the full twist. We do not know yet that `δ` is a rotation in disguise,
but we can already write down the fundamental group of the quotient of the disc by it. Put `q` marks on the boundary,
the first at the base point. An element of the group is a path from the base point to a mark. The ends of the lifts of
these paths lie on the circle, so this group is circularly ordered too.
-/

noncomputable section

namespace BraidConjugacy.Rotation

/-- An order-preserving automorphism `δ` of the group of loops whose `q`-th power is the twist about the
boundary `b`. -/
structure Turn (K H : Type*) [Group K] [Group H] [LinearOrder H] [MulDistribMulAction K H] where
  δ : K
  q : ℕ
  b : H
  q_pos : 0 < q
  mono : StrictMono fun x : H => δ • x
  one_lt : 1 < b
  least : ∀ x, 1 < x → b ≤ x
  smul_b : δ • b = b
  pow_smul : ∀ x : H, δ ^ q • x = b * x * b⁻¹

/-- If `b` comes directly after `1` on the circle, then `x * b` comes directly after `x`. -/
theorem not_cyc_mul_least {G : Type*} [Group G] [LinearOrder G] [CircularGroup G] {b : G}
    (least : ∀ x, 1 < x → b ≤ x) (x y : G) : ¬ Cyc x y (x * b) := fun h => by
  have := CircularGroup.cyc_mul x⁻¹ h
  rw [inv_mul_cancel, inv_mul_cancel_left, cyc_one_iff] at this
  exact not_lt_of_ge (least _ this.1) this.2

variable {K H : Type*} [Group K] [Group H] [LinearOrder H] [MulDistribMulAction K H]

/-- A loop, followed by a walk along the boundary to a mark. -/
@[ext] structure Path (T : Turn K H) where
  loop : H
  mark : ℕ
  mark_lt : mark < T.q

namespace Turn

variable (T : Turn K H)

theorem zpow_smul_b (k m : ℤ) : T.δ ^ k • T.b ^ m = T.b ^ m := by
  have : T.δ ^ k • T.b = T.b := zpow_mem (show T.δ ∈ MulAction.stabilizer K T.b from T.smul_b) k
  rw [smul_zpow', this]

theorem zpow_mul_smul (m : ℤ) (x : H) : T.δ ^ (T.q * m) • x = T.b ^ m * x * (T.b ^ m)⁻¹ := by
  have : MulDistribMulAction.toMulAut K H ((T.δ ^ T.q) ^ m) = MulAut.conj (T.b ^ m) := by
    rw [map_zpow, map_zpow]
    exact congrArg (· ^ m) (MulEquiv.ext T.pow_smul)
  rw [zpow_mul, zpow_natCast]
  exact DFunLike.congr_fun this x

theorem strictMono_pow (k : ℕ) : StrictMono fun x : H => T.δ ^ k • x := by
  simpa only [smul_iterate] using T.mono.iterate k

/-- The loop `u`, followed by `k` steps from mark to mark. -/
def path (u : H) (k : ℤ) : Path T :=
  ⟨u * T.b ^ (k / T.q), (k % T.q).toNat, by
    have := Int.emod_lt_of_pos k (Int.natCast_pos.2 T.q_pos); have := T.q_pos; omega⟩

theorem path_add (u : H) {k : ℕ} (h : k < T.q) (m : ℤ) : T.path u (k + T.q * m) = ⟨u * T.b ^ m, k, h⟩ := by
  have q : (T.q : ℤ) ≠ 0 := by omega
  have h' : (k : ℤ) < T.q := by omega
  ext
  · simp only [path, Int.add_mul_ediv_left _ _ q, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg k) h', zero_add]
  · simp only [path, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg k) h', Int.toNat_natCast]

theorem path_of_lt (u : H) {k : ℕ} (h : k < T.q) : T.path u k = ⟨u, k, h⟩ := by simpa using T.path_add u h 0

theorem path_loop_mark (x : Path T) : T.path x.loop x.mark = x := T.path_of_lt _ x.mark_lt

theorem exists_path (x : Path T) : ∃ u k, T.path u k = x := ⟨_, _, T.path_loop_mark x⟩

instance : Mul (Path T) := ⟨fun x y => T.path (x.loop * T.δ ^ x.mark • y.loop) (x.mark + y.mark)⟩

theorem exists_mark (k : ℤ) : ∃ (j : ℕ) (m : ℤ), j < T.q ∧ k = j + T.q * m :=
  ⟨(k % T.q).toNat, k / T.q, (T.path 1 k).mark_lt, by
    have := T.q_pos
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_mul_ediv]⟩

theorem path_add_mul (u : H) (k m : ℤ) : T.path u (k + T.q * m) = T.path (u * T.b ^ m) k := by
  obtain ⟨j, l, h, rfl⟩ := T.exists_mark k
  rw [add_assoc, ← mul_add, T.path_add _ h, T.path_add _ h, add_comm, zpow_add, mul_assoc]

theorem path_mul (u v : H) (k j : ℤ) : T.path u k * T.path v j = T.path (u * T.δ ^ k • v) (k + j) := by
  obtain ⟨k, m, hk, rfl⟩ := T.exists_mark k
  obtain ⟨j, l, hj, rfl⟩ := T.exists_mark j
  rw [T.path_add _ hk, T.path_add _ hj, show k + T.q * m + (j + T.q * l) = (k + j : ℤ) + T.q * (m + l) by ring,
    T.path_add_mul, add_comm (k : ℤ) (_ * m), zpow_add, mul_smul, T.zpow_mul_smul, zpow_add]
  refine congrArg (T.path · _) ?_
  have := T.zpow_smul_b k l
  rw [zpow_natCast] at this
  simp [smul_mul', this, mul_assoc]

instance : Group (Path T) where
  one := T.path 1 0
  inv x := T.path (T.δ ^ (-x.mark : ℤ) • x.loop⁻¹) (-x.mark)
  mul_assoc x y z := by
    obtain ⟨⟨u, k, rfl⟩, ⟨v, j, rfl⟩, w, i, rfl⟩ :=
      And.intro (T.exists_path x) (And.intro (T.exists_path y) (T.exists_path z))
    simp only [path_mul, mul_assoc, add_assoc, zpow_add, mul_smul, smul_mul']
  one_mul x := by obtain ⟨u, k, rfl⟩ := T.exists_path x; exact (T.path_mul ..).trans (by simp)
  mul_one x := by obtain ⟨u, k, rfl⟩ := T.exists_path x; exact (T.path_mul ..).trans (by simp)
  inv_mul_cancel x := by
    have := T.path_mul (T.δ ^ (-x.mark : ℤ) • x.loop⁻¹) x.loop (-x.mark) x.mark
    rwa [path_loop_mark, ← smul_mul', inv_mul_cancel, smul_one, neg_add_cancel] at this

/-- A loop as a path. -/
def ofLoop (u : H) : Path T := ⟨u, 0, T.q_pos⟩

/-- The path along the boundary to the next mark. -/
def step : Path T := T.path 1 1

theorem ofLoop_eq (u : H) : T.ofLoop u = T.path u 0 := (T.path_of_lt u T.q_pos).symm

theorem one_eq : (1 : Path T) = T.ofLoop 1 := (T.ofLoop_eq 1).symm

@[simp] theorem loop_one : (1 : Path T).loop = 1 := by rw [one_eq]; rfl

@[simp] theorem mark_one : (1 : Path T).mark = 0 := by rw [one_eq]; rfl

theorem mul_of_lt (x y : Path T) (h : x.mark + y.mark < T.q) : x * y = ⟨x.loop * T.δ ^ x.mark • y.loop, _, h⟩ :=
  T.path_of_lt _ h

theorem ofLoop_mul (u : H) (x : Path T) : T.ofLoop u * x = ⟨u * x.loop, x.mark, x.mark_lt⟩ := by
  simpa [ofLoop] using T.mul_of_lt (T.ofLoop u) x (by simpa [ofLoop] using x.mark_lt)

theorem step_pow (k : ℕ) : T.step ^ k = T.path 1 k := by
  induction k with
  | zero => exact pow_zero _
  | succ k ih => rw [pow_succ, ih, step, path_mul]; simp

/-- Every path is a loop followed by steps. -/
theorem path_induction {P : Path T → Prop} (loop : ∀ u, P (T.ofLoop u)) (step : ∀ x, P x → P (x * T.step))
    (x : Path T) : P x := by
  rw [← T.path_loop_mark x]
  induction x.mark with
  | zero => exact T.ofLoop_eq _ ▸ loop x.loop
  | succ k ih => simpa [Turn.step, path_mul] using step _ ih

/-- The loops form a subgroup of the paths. -/
def ofLoopHom : H →* Path T := .mk' T.ofLoop fun u v => (T.ofLoop_mul u (T.ofLoop v)).symm

instance [Group.FG H] : Group.FG (Path T) := by
  obtain ⟨S, gen, fin⟩ := Group.fg_iff.1 ‹Group.FG H›
  refine Group.fg_iff.2 ⟨insert T.step (T.ofLoopHom '' S), (Subgroup.eq_top_iff' _).2 fun x => ?_, (fin.image _).insert _⟩
  induction x using T.path_induction with
  | loop u =>
    refine Subgroup.closure_mono (Set.subset_insert _ _) ?_
    rw [← MonoidHom.map_closure, gen]
    exact ⟨u, trivial, rfl⟩
  | step x ih => exact mul_mem ih (Subgroup.subset_closure (.inl rfl))

/-! ## The circular order -/

instance : LinearOrder (Path T) :=
  LinearOrder.lift' (fun x => toLex (x.loop, x.mark)) fun _ _ h =>
    Path.ext (congrArg (fun p => (ofLex p).1) h) (congrArg (fun p => (ofLex p).2) h)

variable {T}

theorem lt_iff {x y : Path T} : x < y ↔ x.loop < y.loop ∨ x.loop = y.loop ∧ x.mark < y.mark := Prod.Lex.toLex_lt_toLex

theorem cyc_iff {x y z : Path T} : Cyc x y z ↔ Cyc x.loop y.loop z.loop ∨
    (x.loop = y.loop ∧ y.loop ≠ z.loop ∧ x.mark < y.mark) ∨ (y.loop = z.loop ∧ z.loop ≠ x.loop ∧ y.mark < z.mark) ∨
    (z.loop = x.loop ∧ x.loop ≠ y.loop ∧ z.mark < x.mark) ∨
    (x.loop = y.loop ∧ y.loop = z.loop ∧ Cyc x.mark y.mark z.mark) := by
  simp only [cyc_def, lt_iff]
  obtain h₁ | h₁ | h₁ := lt_trichotomy x.loop y.loop <;> obtain h₂ | h₂ | h₂ := lt_trichotomy y.loop z.loop <;> grind

variable [CircularGroup H]

theorem not_cyc_mul_step (x y : Path T) : ¬ Cyc x y (x * T.step) ∧ x * T.step ≠ x := by
  have e : x * T.step = T.path x.loop (x.mark + 1 : ℕ) := by
    simpa [path_loop_mark, step] using T.path_mul x.loop 1 x.mark 1
  have hy := y.mark_lt
  obtain h | h := (Nat.succ_le_of_lt x.mark_lt).lt_or_eq
  · rw [e, T.path_of_lt _ h, cyc_iff]
    simp only [ne_eq, Path.ext_iff]
    clear e
    grind [cyc_def]
  · have e : x * T.step = ⟨x.loop * T.b, 0, T.q_pos⟩ := by
      rw [e, show x.mark + 1 = T.q from h]; simpa using T.path_add x.loop T.q_pos 1
    have := not_cyc_mul_least T.least x.loop y.loop
    have : x.loop * T.b ≠ x.loop := by simpa using T.one_lt.ne'
    rw [e, cyc_iff]
    simp only [ne_eq, Path.ext_iff]
    grind

instance : CircularGroup (Path T) where
  one_le x := le_of_not_gt fun h => by simpa [lt_iff, not_lt_of_ge (CircularGroup.one_le x.loop)] using h
  cyc_mul g := by
    induction g using T.path_induction with
    | loop u => intro x y z; simp only [ofLoop_mul, cyc_iff, cyc_mul_iff, Ne, mul_right_inj, imp_self]
    | step g ih =>
      intro x y z h
      simp only [mul_assoc]
      refine ih ?_
      -- A step on the left applies `δ` and then moves each point to the next one.
      obtain ⟨e, mono, he⟩ : ∃ e : Path T → Path T, StrictMono e ∧ ∀ x, T.step * x = e x * T.step := by
        refine ⟨fun x => ⟨T.δ • x.loop, x.mark, x.mark_lt⟩, fun x y h => ?_, fun x => ?_⟩
        · exact lt_iff.2 ((lt_iff.1 h).imp (T.mono ·) (.imp_left (congrArg (T.δ • ·))))
        · conv_lhs => rw [← T.path_loop_mark x]
          simp [← T.path_of_lt, step, path_mul, add_comm]
      have h : Cyc (e x) (e y) (e z) := by simpa only [cyc_def, mono.lt_iff_lt] using h
      simp only [he]
      have next {x y z : Path T} (h : Cyc x y z) : Cyc x (x * T.step) y ∨ x * T.step = y := by
        by_picture [h, not_cyc_mul_step x y]
      have h₁ := next h
      have h₂ := @next (e y) (e z) (e x) (by by_picture [h])
      have h₃ := @next (e z) (e x) (e y) (by by_picture [h])
      by_picture [h, h₁, h₂, h₃]

omit [CircularGroup H]

theorem cross_of_cross_loop {a b c d : Path T} (h : Cross a.loop b.loop c.loop d.loop) : Cross a b c d :=
  h.imp (.imp (cyc_iff.2 <| .inl ·) (cyc_iff.2 <| .inl ·)) (.imp (cyc_iff.2 <| .inl ·) (cyc_iff.2 <| .inl ·))

theorem cross_loop {a b c d : Path T} (h : Cross a b c d) : Cross a.loop b.loop c.loop d.loop ∨
    c.loop = a.loop ∨ c.loop = b.loop ∨ d.loop = a.loop ∨ d.loop = b.loop := by
  have le {x y : Path T} (h : x < y) : x.loop ≤ y.loop := (lt_iff.1 h).elim le_of_lt (·.1.le)
  have key {c d : Path T} (h₁ : Cyc a c b) (h₂ : Cyc a b d) : Cyc a.loop c.loop b.loop ∧ Cyc a.loop b.loop d.loop ∨
      c.loop = a.loop ∨ c.loop = b.loop ∨ d.loop = a.loop ∨ d.loop = b.loop := by
    have : a < c ∧ c < b ∧ b < d ∨ c < b ∧ b < d ∧ d < a ∨ b < d ∧ d < a ∧ a < c ∨ d < a ∧ a < c ∧ c < b := by
      by_picture [h₁, h₂]
    obtain ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩ := this <;>
      by_picture [le i, le j, le k]
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := h
  · exact (key h₁ h₂).imp_left .inl
  · exact (key h₁ h₂).imp .inr (by clear key le; tauto)

/-! ## Lengths -/

variable (T)

/-- The length of a path is the sum of the lengths of its `q` images under the rotation. -/
theorem exists_isLength [CircularGroup H] {w : H → ℕ} (hw : IsLength w) (one : w 1 = 0)
    (mul : ∀ x y, w (x * y) ≤ w x + w y) :
    ∃ W : Path T → ℕ, IsLength W := by
  let d (x y : Path T) : ℕ := w (x.loop⁻¹ * y.loop)
  let D (x y : Path T) : ℕ := ∑ k ∈ Finset.range T.q, d (T.step ^ k * x) (T.step ^ k * y)
  have symm (u v : H) : w (u⁻¹ * v) = w (v⁻¹ * u) := by rw [← hw.inv]; simp
  have d_loop (u : H) (x y : Path T) : d (T.ofLoop u * x) (T.ofLoop u * y) = d x y := by simp [d, ofLoop_mul, mul_assoc]
  have D_mul (g : Path T) : ∀ x y, D (g * x) (g * y) = D x y := by
    induction g using T.path_induction with
    | loop u =>
      refine fun x y => Finset.sum_congr rfl fun k _ => ?_
      have : T.step ^ k * T.ofLoop u = T.ofLoop (T.δ ^ k • u) * T.step ^ k := by simp [step_pow, ofLoop_eq, path_mul]
      rw [← mul_assoc, ← mul_assoc, this, mul_assoc, mul_assoc, d_loop]
    | step g ih =>
      intro x y
      have : T.step ^ T.q = T.ofLoop T.b := by simpa [step_pow, ofLoop_eq] using T.path_add_mul 1 0 1
      have sum := (Finset.sum_range_succ' (fun k => d (T.step ^ k * x) (T.step ^ k * y)) T.q).symm.trans
        (Finset.sum_range_succ _ _)
      rw [mul_assoc, mul_assoc, ih]
      simpa only [this, d_loop, pow_zero, one_mul, Nat.add_right_cancel_iff, pow_succ, mul_assoc] using sum
  have D_one (x y : Path T) : D 1 (x⁻¹ * y) = D x y := by simpa using D_mul x⁻¹ x y
  refine ⟨D 1, fun x => ?_, fun B => ?_, fun {a b c e} h => ?_⟩
  · rw [← mul_one x⁻¹, D_one]
    exact Finset.sum_congr rfl fun _ _ => symm _ _
  · refine ((hw.finite B).image2 (fun u (k : ℕ) => T.path u k) (Finset.range T.q).finite_toSet).subset fun x hx => ?_
    refine ⟨x.loop, Nat.le_trans ?_ hx, x.mark, by simpa using x.mark_lt, T.path_loop_mark x⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 T.q_pos))
    simp [d]
  · simp only [D_one]
    simp only [D, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have triangle (u v z : H) : w (v⁻¹ * z) ≤ w (u⁻¹ * v) + w (u⁻¹ * z) := by
      simpa [mul_assoc, symm v u] using mul (v⁻¹ * u) (u⁻¹ * z)
    have h := cross_loop (h.mul (T.step ^ k))
    simp only [d]
    generalize (T.step ^ k * a).loop = a, (T.step ^ k * b).loop = b, (T.step ^ k * c).loop = c,
      (T.step ^ k * e).loop = e at h
    obtain h | rfl | rfl | rfl | rfl := h
    · exact hw.ptolemy h
    · simpa [one] using triangle c b e
    · exact le_rfl
    · rw [symm b e, symm e c, add_comm]
    · simpa [one, symm e] using triangle e a c

end Turn

end BraidConjugacy.Rotation

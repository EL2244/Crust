import ShiftConjugacy.Reducible.Towers
/-!
# The period and the cyclic classes

The period of a vertex is the greatest common divisor of the lengths of the closed paths there. Its component falls into
that many cyclic classes, and the class of the vertex is its component in the corresponding power of A.
-/
namespace ShiftConjugacy.Components
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {i v : ι} {π l : ℕ}

/-- The greatest common divisor of the lengths of the closed paths at `v`. -/
noncomputable def period (A : Matrix ι ι ℤ) (v : ι) : ℕ := Nat.setGcd {k | (A ^ k) v v ≠ 0}

theorem period_dvd (h : (A ^ l) v v ≠ 0) : period A v ∣ l := Nat.setGcd_dvd_of_mem h

theorem OnCycle.period_pos : OnCycle A v → 0 < period A v := fun ⟨_, pos, h⟩ => Nat.pos_of_dvd_of_pos (period_dvd h) pos

/-- Two closed paths at `v` differ in length by `π`. These numbers are the multiples of the period. -/
def Gap (A : Matrix ι ι ℤ) (v : ι) (π : ℕ) : Prop := ∃ k, (A ^ k) v v ≠ 0 ∧ (A ^ (k + π)) v v ≠ 0

theorem Gap.of_cycle (h : (A ^ π) v v ≠ 0) : Gap A v π := ⟨0, pow_zero_ne_zero A v, by rwa [zero_add]⟩

theorem Gap.of_mem (h : Gap A v π) (hA : Nonneg A) (hi : i ∈ component A v) : Gap A i π := by
  obtain ⟨k, short, long⟩ := h
  obtain ⟨m, out⟩ := (returns_of_mem hi).exists_pow hA
  obtain ⟨n, back⟩ := (reaches_of_mem hi).exists_pow hA
  refine ⟨_, pow_add_ne_zero hA (pow_add_ne_zero hA out short) back, ?_⟩
  rw [show m + k + n + π = m + (k + π) + n by omega]
  exact pow_add_ne_zero hA (pow_add_ne_zero hA out long) back

/-- Every large multiple of the period is the length of a closed path. -/
theorem OnCycle.gap (hv : OnCycle A v) (hA : Nonneg A) : Gap A v (period A v) := by
  obtain ⟨n, large⟩ := Nat.exists_mem_closure_of_ge {k | (A ^ k) v v ≠ 0}
  have closed (k) (hk : n ≤ k) : (A ^ (period A v * k)) v v ≠ 0 :=
    AddSubmonoid.closure_induction (motive := fun k _ => (A ^ k) v v ≠ 0) (fun _ h => h) (pow_zero_ne_zero A v)
      (fun _ _ _ _ => pow_add_ne_zero hA)
      (large _ (hk.trans (Nat.le_mul_of_pos_left k hv.period_pos)) (dvd_mul_right _ k))
  exact ⟨_, closed n le_rfl, closed (n + 1) n.le_succ⟩

theorem component_power_subset : component (A ^ l) v ⊆ component A v :=
  fun _ h => mem_component.2 ⟨(reaches_of_mem h).of_power, (returns_of_mem h).of_power⟩

/-- Once the exponent is a multiple of the period, further powers do not split the component. -/
theorem Gap.component_eq (h : Gap A v π) (hA : Nonneg A) (hl : 0 < l) (dvd : π ∣ l) :
    component (A ^ π) v = component (A ^ l) v := by
  refine Subset.antisymm (fun i hi => ?_) (by obtain ⟨m, rfl⟩ := dvd; rw [pow_mul]; exact component_power_subset)
  -- A closed path at v makes any multiple of π up to a multiple of l.
  have pad (n : ℕ) : ∃ c m, (A ^ c) v v ≠ 0 ∧ l * m = c + π * n := by
    obtain ⟨k, short, long⟩ := h
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
    exact ⟨_, (k + π) * n, pow_add_ne_zero hA (pow_mul_ne_zero hA short n) (pow_mul_ne_zero hA long (n * l)),
      by rw [Nat.succ_eq_add_one]; ring⟩
  obtain ⟨n, out⟩ := (reaches_of_mem hi).exists_pow (hA.pow π)
  obtain ⟨n', back⟩ := (returns_of_mem hi).exists_pow (hA.pow π)
  obtain ⟨c, m, cycle, e⟩ := pad n
  obtain ⟨c', m', cycle', e'⟩ := pad n'
  rw [← pow_mul] at out back
  exact mem_component.2 ⟨.of_pow (n := m) (by rw [← pow_mul, e]; exact pow_add_ne_zero hA cycle out),
    .of_pow (n := m') (by rw [← pow_mul, e', add_comm]; exact pow_add_ne_zero hA back cycle')⟩

/-- The class of a vertex is the length of any path from it to `v`, modulo the period. -/
theorem exists_cyclicClasses {p : ℕ} (hA : Nonneg A) (hp : period A v = p + 1) :
    ∃ c : component A v → Fin (p + 1), (∀ (i : component A v) k, (A ^ k) i v ≠ 0 → (c i).1 = k % (p + 1)) ∧
      CyclicClasses (block (component A v) (component A v) A) c
        fun i : component (A ^ (p + 1)) v => ⟨i, component_power_subset i.2⟩ := by
  have dvd (k) (h : (A ^ k) v v ≠ 0) : p + 1 ∣ k := hp ▸ period_dvd h
  have (i : component A v) : ∃ c : Fin (p + 1), ∀ k, (A ^ k) i v ≠ 0 → c.1 = k % (p + 1) := by
    obtain ⟨m, out⟩ := (reaches_of_mem i.2).exists_pow hA
    obtain ⟨n, back⟩ := (returns_of_mem i.2).exists_pow hA
    refine ⟨⟨n % (p + 1), Nat.mod_lt _ p.succ_pos⟩, fun k hk => Nat.ModEq.add_left_cancel' m ?_⟩
    exact (Nat.mod_eq_zero_of_dvd (dvd _ (pow_add_ne_zero hA out back))).trans
      (Nat.mod_eq_zero_of_dvd (dvd _ (pow_add_ne_zero hA out hk))).symm
  choose c hc using this
  refine ⟨c, hc, nonneg_block hA, fun i j edge => ?_, fun i j e => Subtype.ext (Subtype.mk.inj e),
    fun i => ⟨fun zero => ?_, ?_⟩⟩
  · obtain ⟨n, back⟩ := (returns_of_mem j.2).exists_pow hA
    rw [hc j n back, hc i _ (pow_add_ne_zero (m := 1) hA (by rwa [pow_one]) back), Nat.mod_add_mod, add_comm]
  · -- The paths between v and a vertex of class 0 have lengths divisible by p + 1, in both directions.
    obtain ⟨m, out⟩ := (reaches_of_mem i.2).exists_pow hA
    obtain ⟨n, back⟩ := (returns_of_mem i.2).exists_pow hA
    obtain ⟨n, rfl⟩ := Nat.dvd_of_mod_eq_zero (hc i n back ▸ zero)
    obtain ⟨m, rfl⟩ := (Nat.dvd_add_left (dvd_mul_right _ n)).1 (dvd _ (pow_add_ne_zero hA out back))
    rw [pow_mul] at out back
    exact ⟨⟨i, mem_component.2 ⟨.of_pow out, .of_pow back⟩⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨n, back⟩ := (returns_of_mem i.2).exists_pow (hA.pow _)
    rw [← pow_mul] at back
    rw [hc _ _ back, Nat.mul_mod_right]

end ShiftConjugacy.Components

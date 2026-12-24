import SubgroupMembership.Cycles.Subgroup

/-!
# An action with loops only where they belong (Section 6.2)

The group acts on two sheets, each with a line for every integer. The generator `a₄` changes the sheet at the numbers that
do not lead to the target. (The paper has the lines `0, …, m` only, and lets `a₀` count modulo `m + 1`.)
-/

namespace SubgroupMembership.Cycle

open Equiv (Perm)
open MulOpposite (op)

variable {r : ℕ} (M : CollatzMap)

/-! ## The points that `a₃` exchanges -/

/-- Moves the point `(j, N)` along the line `j`, at the speed of that line. -/
def advance : Perm (ℤ × ℤ) where
  toFun x := (x.1, x.2 + M.speed x.1.toNat)
  invFun x := (x.1, x.2 - M.speed x.1.toNat)
  left_inv _ := by simp
  right_inv _ := by simp

/-- The point `N` of line 0 is linked with the point `g N` of the line for the case under which `N` falls. -/
def Linked (x y : ℤ × ℤ) : Prop := ∃ (i : ℕ) (k : ℤ), (1 ≤ i ∧ i ≤ M.m) ∧
  (x = (0, i + M.m * k) ∧ y = ((i : ℤ), M.g i + M.speed i * k) ∨
   y = (0, i + M.m * k) ∧ x = ((i : ℤ), M.g i + M.speed i * k))

variable {M} {x y z : ℤ × ℤ}

theorem Linked.symm : Linked M x y → Linked M y x := fun ⟨i, k, hi, h⟩ => ⟨i, k, hi, h.symm⟩

theorem Linked.unique : Linked M x y → Linked M x z → y = z := by
  rintro ⟨i, k, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨j, l, hj, ⟨e, rfl⟩ | ⟨rfl, e⟩⟩ <;> obtain ⟨line, number⟩ := Prod.mk.inj e
  · obtain ⟨rfl, rfl⟩ := M.case_unique hi hj number
    rfl
  · omega
  · omega
  · obtain rfl : i = j := by omega
    obtain rfl : k = l := by simpa [(M.speed_pos i).ne'] using number
    rfl

theorem Linked.leads_iff : Linked M x y → (M.Leads y.2 ↔ M.Leads x.2) := by
  rintro ⟨i, k, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp only [← M.affine i hi.1 hi.2, M.leads_step]

/-- Advancing adds 1 to `k` at both ends of a link. -/
theorem linked_advance : Linked M (advance M x) (advance M y) ↔ Linked M x y := by
  have shift (x : ℤ × ℤ) (j : ℕ) (c k : ℤ) :
      advance M x = ((j : ℤ), c + M.speed j * (k + 1)) ↔ x = ((j : ℤ), c + M.speed j * k) :=
    (advance M).injective.eq_iff' (by simp [advance, mul_add, add_assoc])
  refine exists_congr fun i => (add_right_surjective (1 : ℤ)).exists.trans (exists_congr fun k => ?_)
  simp only [shift, show (0 : ℤ) = (0 : ℕ) from rfl]

variable (M) in
open Classical in
/-- Exchanges linked points and fixes the others. -/
noncomputable def exchange (x : ℤ × ℤ) : ℤ × ℤ := if h : ∃ y, Linked M x y then h.choose else x

theorem Linked.exchange_eq (h : Linked M x y) : exchange M x = y := by
  have ex : ∃ y, Linked M x y := ⟨y, h⟩
  rw [exchange, dite_eq_left ex, ex.choose_spec.unique h]

theorem exchange_eq_self (h : ¬∃ y, Linked M x y) : exchange M x = x := dite_eq_right h

theorem exchange_involutive : Function.Involutive (exchange M) := fun x => by
  obtain ⟨y, h⟩ | h := em (∃ y, Linked M x y)
  · rw [h.exchange_eq, h.symm.exchange_eq]
  · simp only [exchange_eq_self h]

theorem leads_exchange : M.Leads (exchange M x).2 ↔ M.Leads x.2 := by
  obtain ⟨y, h⟩ | h := em (∃ y, Linked M x y)
  · rw [h.exchange_eq, h.leads_iff]
  · rw [exchange_eq_self h]

theorem exchange_advance : exchange M (advance M x) = advance M (exchange M x) := by
  obtain ⟨y, h⟩ | h := em (∃ y, Linked M x y)
  · rw [h.exchange_eq, (linked_advance.2 h).exchange_eq]
  · rw [exchange_eq_self h, exchange_eq_self (by rw [(advance M).surjective.exists]; simpa only [linked_advance] using h)]

/-! ## The action -/

/-- A permutation of the points acts on both sheets alike. -/
def onSheets : Perm (ℤ × ℤ) →* Perm ((ℤ × ℤ) × Bool) := .mk' (·.prodCongr (.refl _)) fun _ _ => rfl

@[simp] theorem onSheets_apply (σ : Perm (ℤ × ℤ)) (x) : onSheets σ x = (σ x.1, x.2) := rfl

variable (M)

open Classical in
/-- Changes the sheet at the numbers that do not lead to the target. -/
noncomputable def changeSheet : Perm ((ℤ × ℤ) × Bool) :=
  Function.Involutive.toPerm (fun x => (x.1, if M.Leads x.1.2 then x.2 else !x.2)) fun x => by
    by_cases h : M.Leads x.1.2 <;> simp [h]

open Classical in
@[simp] theorem changeSheet_apply (x) : changeSheet M x = (x.1, if M.Leads x.1.2 then x.2 else !x.2) := rfl

/-- What the vertices of the cycle do, in their order. -/
noncomputable def job (r v : ℕ) : Perm ((ℤ × ℤ) × Bool) :=
  if v = 0 then onSheets (.addRight (1, 0))
  else if v ≤ r + 1 then onSheets (.addRight (0, 1))
  else if v = r + 2 then onSheets (advance M)
  else if v = r + 3 then onSheets (exchange_involutive.toPerm (exchange M))
  else changeSheet M

@[simp] theorem exchange_toPerm_apply (x) : exchange_involutive.toPerm (exchange M) x = exchange M x := rfl

/-- The job of each vertex commutes with that of the next. -/
theorem job_commute {u v : ℕ} (next : u + 1 = v ∧ v < r + 5 ∨ u = r + 4 ∧ v = 0) : Commute (job M r u) (job M r v) := by
  obtain ⟨rfl, rfl⟩ | ⟨hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      u = 0 ∧ v = 1 ∨ (u ≠ 0 ∧ u ≤ r + 1) ∧ (v ≠ 0 ∧ v ≤ r + 1) ∨ u = r + 1 ∧ v = r + 2 ∨ u = r + 2 ∧ v = r + 3 ∨
        u = r + 3 ∧ v = r + 4 ∨ u = r + 4 ∧ v = 0 := by omega
  · exact Equiv.ext fun x => by simp [job, add_assoc]
  · simp [job, hu, hv]
  · exact Equiv.ext fun x => by simp [job, advance, add_right_comm]
  · exact Equiv.ext fun x => by simp [job, exchange_advance]
  · exact Equiv.ext fun x => by by_cases h : M.Leads x.1.2 <;> simp [job, leads_exchange, h]
  · exact Equiv.ext fun x => by by_cases h : M.Leads x.1.2 <;> simp [job, h]

variable (r) in
noncomputable def action : RightAction (A r) ((ℤ × ℤ) × Bool) :=
  ArtinGroup.lift (fun v => op (job M r v)) fun u v adj => Commute.op <| by
    obtain h | h | h | h := (cycle_adj.1 adj).2
    exacts [job_commute M (by omega), (job_commute M (by omega)).symm, job_commute M (by omega),
      (job_commute M (by omega)).symm]

theorem act_of (x) (v : Fin (r + 5)) : act (action r M) x (.of v) = job M r v x := by simp [act, action]

/-- The base point. -/
def base : (ℤ × ℤ) × Bool := ((0, 0), false)

theorem point_action (j : ℕ) (N : ℤ) : point (action r M) base j N = (((j : ℤ), N), false) := by
  have across := act_zpow (ρ := action r M) (g := a₀) (line := fun j => ((j, 0), false)) (d := 1)
    (by simp only [a₀, act_of]; simp [job]) 0 j
  have along := act_zpow (ρ := action r M) (g := a₁) (line := fun N => (((j : ℤ), N), false)) (d := 1)
    (by simp only [a₁, b, act_of]; simp [job]) 0 N
  simp only [zpow_natCast, zero_add, one_mul] at across along
  rw [point, way, base, act_mul, across, along]

/-- The action contains the drawing. -/
theorem action_contains : Contains M (action r M) base where
  speed j _ := by simp [point_action, a₂, act_of, job, advance]
  step i hi := by
    simpa [point_action, a₃, act_of, job] using Linked.exchange_eq (M := M) ⟨i, 0, hi, .inl ⟨rfl, rfl⟩⟩
  mark := by simp [point_action, a₄, act_of, job, show M.Leads M.target from ⟨0, rfl⟩]
  copy l j _ := by simp [point_action, b, act_of, job, Nat.succ_le_of_lt l.2]

/-- **Non-membership.** -/
theorem leads_of_test_mem {N : ℤ} (mem : test N ∈ subgroup r M) : M.Leads N := by
  have loop := test_mem_stabilizer.1 (subgroup_le_stabilizer.2 (action_contains M) mem)
  simpa [point_action, a₄, act_of, job] using loop

end SubgroupMembership.Cycle

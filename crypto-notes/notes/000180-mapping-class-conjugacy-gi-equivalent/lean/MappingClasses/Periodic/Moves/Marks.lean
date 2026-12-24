import Shared.Algebra.Groups.Cycles
import MappingClasses.Periodic.Moves.Dessin

/-!
# Cycles and their marks

A permutation that commutes with a free action of `G` descends to the quotient. If we go once around a cycle of the
quotient, then upstairs we move by an element of `G`, the mark of the cycle. We show that it exists if the quotient is
finite, is well defined up to conjugation, and generates the stabilizer of the cycle upstairs.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {G X : Type} [Group G] [MulAction G X] {σ τ : Perm X} {x y z : X} {c c' g : G}

variable (G) in
/-- The permutation commutes with the action of `G`. -/
def Moves.Equivariant (σ : Perm X) : Prop := ∀ (g : G) x, σ (g • x) = g • σ x

open Moves

namespace Moves.Equivariant

theorem mul (hσ : Equivariant G σ) (hτ : Equivariant G τ) : Equivariant G (σ * τ) := fun g x => by
  rw [Perm.mul_apply, hτ, hσ, Perm.mul_apply]

theorem inv (hσ : Equivariant G σ) : Equivariant G σ⁻¹ := fun g x => σ.injective (by rw [hσ]; simp)

theorem pow (hσ : Equivariant G σ) : ∀ k : ℕ, Equivariant G (σ ^ k)
  | 0 => fun _ _ => rfl
  | k + 1 => pow_succ σ k ▸ (hσ.pow k).mul hσ

theorem zpow (hσ : Equivariant G σ) : ∀ k : ℤ, Equivariant G (σ ^ k)
  | (k : ℕ) => zpow_natCast σ k ▸ hσ.pow k
  | .negSucc k => zpow_negSucc σ k ▸ (hσ.pow _).inv

theorem zpow_apply (hσ : Equivariant G σ) (h : σ x = c • x) (k : ℤ) : (σ ^ k) x = c ^ k • x := by
  have step (k : ℤ) : (σ ^ (1 + k)) x = c ^ (k + 1) • x ↔ (σ ^ k) x = c ^ k • x := by
    rw [zpow_add, zpow_add, zpow_one, zpow_one, mul_smul, ← h, ← hσ, Perm.mul_apply, σ.injective.eq_iff]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => simpa only [add_comm] using (step k).2 ih
  | pred k ih => exact (step _).1 (by rwa [sub_add_cancel, add_sub_cancel])

end Moves.Equivariant

theorem Dessin.equivariant_σ (D : Dessin G X) : ∀ s, Equivariant G (D.σ s)
  | 0 => D.next_smul
  | 1 => D.rev_smul
  | 2 => (Equivariant.mul D.next_smul D.rev_smul).inv

/-! ## Cycles in the quotient -/

namespace SameCycleMod

theorem refl (x : X) : SameCycleMod G σ x x := ⟨0, 1, by simp⟩

theorem symm (hσ : Equivariant G σ) : SameCycleMod G σ x y → SameCycleMod G σ y x := fun ⟨k, g, h⟩ =>
  ⟨-k, g⁻¹, by rw [eq_inv_smul_iff, ← hσ.zpow, ← h]; simp⟩

theorem trans (hσ : Equivariant G σ) : SameCycleMod G σ x y → SameCycleMod G σ y z → SameCycleMod G σ x z :=
  fun ⟨k, g, h⟩ ⟨l, g', h'⟩ => ⟨l + k, g * g', by rw [zpow_add, Perm.mul_apply, h, hσ.zpow, h', mul_smul]⟩

@[simp] theorem smul_iff : SameCycleMod G σ x (g • y) ↔ SameCycleMod G σ x y :=
  ⟨fun ⟨k, g', h⟩ => ⟨k, g' * g, by rw [h, mul_smul]⟩, fun ⟨k, g', h⟩ => ⟨k, g' * g⁻¹, by simp [h, mul_smul]⟩⟩

theorem apply_iff (hσ : Equivariant G σ) : SameCycleMod G σ x (σ y) ↔ SameCycleMod G σ x y :=
  have h : SameCycleMod G σ y (σ y) := ⟨1, 1, by simp⟩
  ⟨(·.trans hσ (h.symm hσ)), (·.trans hσ h)⟩

theorem inv_iff : SameCycleMod G σ⁻¹ x y ↔ SameCycleMod G σ x y := by
  constructor <;> exact fun ⟨k, g, h⟩ => ⟨-k, g, by simpa using h⟩

theorem iff_of_invariant {p : X → Prop} (smul : ∀ (g : G) x, p (g • x) ↔ p x) (apply : ∀ x, p (σ x) ↔ p x) :
    SameCycleMod G σ x y → (p x ↔ p y) := fun ⟨k, g, h⟩ => by
  rw [Perm.SameCycle.apply_eq_of_invariant ⟨k, h⟩ fun x => propext (apply x), smul]

end SameCycleMod

/-! ## Paths that avoid a set -/

namespace Moves

/-- The permutation `σ` leads from `x` to `y` without meeting `M` on the way. -/
def Leads (σ : Perm X) (M : X → Prop) (x y : X) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = y ∧ ∀ j, 0 < j → j < k → ¬ M ((σ ^ j) x)

theorem isMark_iff_leads : IsMark σ x c ↔ Leads σ (∃ g : G, · = g • x) x (c • x) := by
  simp only [IsMark, Leads, not_exists, ne_eq]

variable {M N : X → Prop}

theorem exists_leads (h : ∃ k : ℕ, 0 < k ∧ M ((σ ^ k) x)) : ∃ y, M y ∧ Leads σ M x y := by
  classical
  exact ⟨_, (Nat.find_spec h).2, _, (Nat.find_spec h).1, rfl, fun j pos lt mem => Nat.find_min h lt ⟨pos, mem⟩⟩

theorem leads_apply : Leads σ M x (σ x) := ⟨1, one_pos, by simp, by omega⟩

theorem Leads.sameCycle : Leads σ M x y → σ.SameCycle x y := fun ⟨k, _, h, _⟩ => ⟨k, by simpa using h⟩

theorem Leads.mono (sub : ∀ z, σ.SameCycle x z → N z → M z) : Leads σ M x y → Leads σ N x y :=
  fun ⟨k, pos, h, avoids⟩ => ⟨k, pos, h, fun j pos lt mem => avoids j pos lt (sub _ ⟨j, by simp⟩ mem)⟩

theorem Leads.trans (h : Leads σ M x y) (hy : ¬ M y) (h' : Leads σ M y z) : Leads σ M x z := by
  obtain ⟨k, pos, rfl, avoids⟩ := h
  obtain ⟨l, -, rfl, avoids'⟩ := h'
  refine ⟨l + k, by omega, by rw [pow_add, Perm.mul_apply], fun j pos lt => ?_⟩
  obtain less | rfl | more := lt_trichotomy j k
  · exact avoids j pos less
  · exact hy
  · have := avoids' (j - k) (by omega) (by omega)
    rwa [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel more.le] at this

theorem Leads.unique (hy : M y) (hz : M z) : Leads σ M x y → Leads σ M x z → y = z := by
  rintro ⟨k, pos, rfl, avoids⟩ ⟨l, pos', rfl, avoids'⟩
  obtain less | rfl | more := lt_trichotomy k l
  exacts [(avoids' k pos less hy).elim, rfl, (avoids l pos' more hz).elim]

theorem Leads.smul (hσ : Equivariant G σ) (hM : ∀ (g : G) x, M (g • x) → M x) (g : G) :
    Leads σ M x y → Leads σ M (g • x) (g • y) := fun ⟨k, pos, h, avoids⟩ =>
  ⟨k, pos, by rw [hσ.pow, h], fun j pos lt mem => avoids j pos lt (hM g _ (hσ.pow j g x ▸ mem))⟩

/-- A path that closes up in the quotient repeats itself, so it meets `M` only at the points `c ^ i • x`. -/
theorem Leads.eq_zpow_smul (hσ : Equivariant G σ) (hM : ∀ (g : G) x, M (g • x) → M x) (h : Leads σ M x (c • x))
    {n : ℤ} (mem : M ((σ ^ n) x)) : ∃ i : ℤ, (σ ^ n) x = c ^ i • x := by
  obtain ⟨k, pos, h, avoids⟩ := h
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (b := k) (by omega))
  have lt := Int.emod_lt_of_pos n (b := k) (by omega)
  have eq : (σ ^ n) x = c ^ (n / k) • (σ ^ j) x := by
    rw [← hσ.pow, ← (hσ.pow k).zpow_apply h, ← Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add,
      ← hj, Int.emod_add_mul_ediv]
  obtain rfl : j = 0 := by_contra fun ne => avoids j (by omega) (by omega) (hM _ _ (eq ▸ mem))
  exact ⟨_, eq⟩

theorem exists_smul_eq_iff : (∃ g' : G, g • z = g' • x) ↔ ∃ g' : G, z = g' • x :=
  ⟨fun ⟨g', h⟩ => ⟨g⁻¹ * g', by rw [mul_smul, ← h, inv_smul_smul]⟩, fun ⟨g', h⟩ => ⟨g * g', by rw [h, mul_smul]⟩⟩

end Moves

/-! ## Marks -/

/-- If the quotient is finite, then every cycle has a mark. -/
theorem exists_isMark (hσ : Equivariant G σ) (finite : ∃ F : Finset X, ∀ x, ∃ g : G, g • x ∈ F) (x : X) :
    ∃ c : G, IsMark σ x c := by
  obtain ⟨F, meets⟩ := finite
  choose g mem using fun k : ℕ => meets ((σ ^ k) x)
  obtain ⟨i, j, lt, eq⟩ := F.finite_toSet.exists_lt_map_eq_of_forall_mem mem
  obtain ⟨_, ⟨c, rfl⟩, h⟩ := exists_leads (σ := σ) (x := x) (M := (∃ g : G, · = g • x))
    ⟨j - i, by omega, (g j)⁻¹ * g i, (σ ^ i).injective (by
      rw [hσ.pow, mul_smul, eq, inv_smul_smul, ← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' lt.le])⟩
  exact ⟨c, isMark_iff_leads.2 h⟩

namespace IsMark

theorem unique (free : IsCancelSMul G X) (h : IsMark σ x c) (h' : IsMark σ x c') : c = c' :=
  free.right_cancel _ _ _ ((isMark_iff_leads.1 h).unique ⟨c, rfl⟩ ⟨c', rfl⟩ (isMark_iff_leads.1 h'))

theorem smul (hσ : Equivariant G σ) (h : IsMark σ x c) (g : G) : IsMark σ (g • x) (g * c * g⁻¹) := by
  rw [isMark_iff_leads, mul_smul, inv_smul_smul, mul_smul]
  exact ((isMark_iff_leads.1 h).smul hσ (fun _ _ => exists_smul_eq_iff.1) g).mono
    fun _ _ ⟨g', eq⟩ => ⟨g' * g, by rw [eq, mul_smul]⟩

/-- All points of a cycle have the same mark. -/
theorem of_sameCycle (hσ : Equivariant G σ) : IsMark σ x c → σ.SameCycle x y → IsMark σ y c := by
  rintro ⟨k, pos, h, avoids⟩ ⟨n, rfl⟩
  have comm (j : ℕ) : (σ ^ j) ((σ ^ n) x) = (σ ^ n) ((σ ^ j) x) := by
    simp only [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm]
  exact ⟨k, pos, by rw [comm, h, hσ.zpow], fun j pos lt g => by
    rw [comm, ← hσ.zpow, (σ ^ n).injective.ne_iff]; exact avoids j pos lt g⟩

/-- Two points over one cycle of the quotient have conjugate marks. -/
theorem eq_conj (hσ : Equivariant G σ) (free : IsCancelSMul G X) (h : IsMark σ x c)
    (h' : IsMark σ y c') (same : σ.SameCycle x (g • y)) : c = g * c' * g⁻¹ :=
  (h.of_sameCycle hσ same).unique free (h'.smul hσ g)

theorem inv (hσ : Equivariant G σ) : IsMark σ x c → IsMark σ⁻¹ x c⁻¹ := by
  have iff (j : ℕ) (g : G) : (σ⁻¹ ^ j) x = g • x ↔ (σ ^ j) x = g⁻¹ • x := by
    rw [inv_pow, Perm.inv_eq_iff_eq, hσ.pow, eq_inv_smul_iff, eq_comm]
  exact fun ⟨k, pos, h, avoids⟩ =>
    ⟨k, pos, by rwa [iff, inv_inv], fun j pos lt g eq => avoids j pos lt _ ((iff j g).1 eq)⟩

/-- The mark generates the stabilizer of the cycle. -/
theorem exists_zpow (hσ : Equivariant G σ) (free : IsCancelSMul G X) (h : IsMark σ x c) :
    σ.SameCycle x (g • x) → ∃ i : ℤ, g = c ^ i := fun ⟨_, eq⟩ =>
  ((isMark_iff_leads.1 h).eq_zpow_smul hσ (fun _ _ => exists_smul_eq_iff.1) ⟨g, eq⟩).imp
    fun _ eq' => free.right_cancel _ _ _ (eq.symm.trans eq')

theorem sameCycle (h : IsMark σ x c) : σ.SameCycle x (c • x) := (isMark_iff_leads.1 h).sameCycle

/-- The mark of an infinite cycle has infinite order. -/
theorem orderOf_eq_zero (hσ : Equivariant G σ) (infinite : ∀ k : ℕ, (σ ^ k) x = x → k = 0) :
    IsMark σ x c → orderOf c = 0 := fun ⟨k, pos, h, _⟩ => orderOf_eq_zero_iff'.2 fun n pos' eq =>
  (Nat.mul_pos pos pos').ne' (infinite _ (by simpa [pow_mul, eq] using (hσ.pow k).zpow_apply h n))

end IsMark

end MappingClasses

import Extraction.Basic
/-! The view of the masked IOP is uniform on a set that does not depend on the witness. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.ZeroKnowMask
variable {F : Type} [Field F] {P : Type} [Fintype P] (z : P → F)

theorem interp {ι : Type} [Fintype ι] (v : ι → F) (hv : Function.Injective v) (c : ι → F) :
    ∃! g : F[X], g.degree < Fintype.card ι ∧ ∀ i, g.eval (v i) = c i :=
  ⟨Lagrange.interpolate univ v c, ⟨Lagrange.degree_interpolate_lt _ hv.injOn,
    fun i => Lagrange.eval_interpolate_at_node _ hv.injOn (mem_univ i)⟩,
    fun _ h => Lagrange.eq_interpolate_of_eval_eq _ hv.injOn h.1 fun i _ => h.2 i⟩
theorem deg_shift (n k : ℕ) (g : F[X]) : (X ^ n * g : F[X]).degree < ((k + n : ℕ) : WithBot ℕ) ↔ g.degree < k := by
  rw [degree_mul, degree_X_pow, add_comm, Nat.cast_add, WithBot.add_lt_add_iff_right (WithBot.natCast_ne_bot n)]
theorem deg_add {f g : F[X]} {n : ℕ} (hf : f.degree < n) (hg : g.degree < n) : (f + g).degree < n :=
  (degree_add_le _ _).trans_lt (max_lt hf hg)
theorem deg_sub {f g : F[X]} {n : ℕ} (hf : f.degree < n) (hg : g.degree < n) : (f - g).degree < n :=
  (degree_sub_le _ _).trans_lt (max_lt hf hg)
theorem deg_le {g : F[X]} {n m : ℕ} (h : g.degree < n) (hm : n ≤ m) : g.degree < m := h.trans_le (by exact_mod_cast hm)

/-- The top row is fixed by the top of m and its values at the t points. -/
theorem top (hz : Function.Injective z) (k0 n : ℕ) (m : F[X]) (hm : m.degree < (k0 + Fintype.card P + n : ℕ)) (c : P → F) :
    ∃! g : F[X], g.degree < (k0 + Fintype.card P : ℕ) ∧ (∀ p, g.eval (z p) = c p) ∧
      (m - X ^ n * g : F[X]).degree < ((Fintype.card P + n : ℕ) : WithBot ℕ) := by
  have split := modByMonic_add_div m (X ^ n)
  have r : (m %ₘ X ^ n).degree < n := degree_X_pow (R := F) n ▸ degree_modByMonic_lt m (monic_X_pow n)
  obtain ⟨e, ⟨e1, e2⟩, -⟩ := interp z hz fun p => c p - (m /ₘ X ^ n).eval (z p)
  refine existsUnique_of_exists_of_unique ⟨m /ₘ X ^ n + e, deg_add ((deg_shift n _ _).mp ?_) (deg_le e1 (by omega)),
    fun p => by simp [e2], ?_⟩ fun g g' h h' => sub_eq_zero.mp ?_
  · rw [eq_sub_of_add_eq' split]; exact deg_sub hm (deg_le r (by omega))
  · rw [show m - X ^ n * (m /ₘ X ^ n + e) = m %ₘ X ^ n - X ^ n * e by linear_combination -split]
    exact deg_sub (deg_le r (by omega)) ((deg_shift n _ _).mpr e1)
  · refine (interp z hz 0).unique ⟨(deg_shift n _ _).mp ?_, fun p => by simp [h.2.1 p, h'.2.1 p]⟩ ⟨by simp, by simp⟩
    rw [show X ^ n * (g - g') = (m - X ^ n * g') - (m - X ^ n * g) by ring]
    exact deg_sub h'.2.2 h.2.2

/-- The mask Σ_j z^(j k0) φ'_j. -/
noncomputable def mask (k0 : ℕ) {J : ℕ} (φ : Fin (J + 1) → F[X]) : F[X] := ∑ j, X ^ (j.val * k0) * φ j
theorem mask_deg (k0 k : ℕ) {J : ℕ} (φ : Fin (J + 1) → F[X]) (h : ∀ j, (φ j).degree < k) :
    (mask k0 φ).degree < (k + J * k0 : ℕ) :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ =>
    deg_le ((deg_shift _ _ _).mpr (h j)) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp j.2)) _))
/-- The mask and the values of φ'_1..φ'_J at the t points fix the mask rows, and take all values. -/
theorem mask_bij (hz : Function.Injective z) (k0 J : ℕ) : ∀ (m : F[X]) (_ : m.degree < (k0 + Fintype.card P + J * k0 : ℕ))
    (c : Fin J → P → F), ∃! φ : Fin (J + 1) → F[X], (∀ j, (φ j).degree < (k0 + Fintype.card P : ℕ)) ∧ mask k0 φ = m ∧
      ∀ j p, (φ j.succ).eval (z p) = c j p := by
  induction J with
  | zero =>
    intro m hm c
    refine ⟨fun _ => m, ⟨fun _ => by simpa using hm, by simp [mask], fun j => j.elim0⟩, fun φ h => funext fun j => ?_⟩
    rw [← h.2.1, Subsingleton.elim (α := Fin 1) j 0]; simp [mask]
  | succ J ih =>
    intro m hm c
    have peel : ∀ φ : Fin (J + 2) → F[X], mask k0 φ = mask k0 (Fin.init φ) + X ^ ((J + 1) * k0) * φ (Fin.last _) :=
      fun φ => Fin.sum_univ_castSucc _
    obtain ⟨g, ⟨g1, g2, g3⟩, gu⟩ := top z hz k0 _ m hm (c (Fin.last J))
    obtain ⟨φ, ⟨f1, f2, f3⟩, fu⟩ := ih _ (deg_le g3 (le_of_eq (by ring))) fun j => c j.castSucc
    refine ⟨Fin.snoc φ g, ⟨fun j => ?_, by rw [peel, Fin.init_snoc, Fin.snoc_last, f2]; ring, fun j p => ?_⟩, fun ψ h => ?_⟩
    · refine Fin.lastCases (by simpa using g1) (fun j => by simpa using f1 j) j
    · refine Fin.lastCases (by simpa [Fin.succ_last] using g2 p) (fun j => ?_) j
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]; exact f3 j p
    · have e : m - X ^ ((J + 1) * k0) * ψ (Fin.last _) = mask k0 (Fin.init ψ) := by rw [← h.2.1, peel]; ring
      have e1 := gu (ψ (Fin.last _)) ⟨h.1 _, h.2.2 (Fin.last J), e ▸ deg_le (mask_deg k0 _ _ fun j => h.1 _) (le_of_eq (by ring))⟩
      rw [← fu (Fin.init ψ) ⟨fun j => h.1 _, by rw [← e, e1], fun j p => h.2.2 j.castSucc p⟩, ← e1, Fin.snoc_init_self]

variable {I W : Type} [Fintype I] [Fintype W] (x : I → F) (J : ℕ)
/-- The prover's coins for the witness w: witness rows, mask rows, the uniform row. k0 = |I|, t = |P|. -/
def Coins (w : W → I → F) : Set ((W → F[X]) × (Fin (J + 1) → F[X]) × F[X]) :=
  {r | (∀ a, (r.1 a).degree < (Fintype.card I + Fintype.card P : ℕ) ∧ ∀ i, (r.1 a).eval (x i) = w a i) ∧
    (∀ j, (r.2.1 j).degree < (Fintype.card I + Fintype.card P : ℕ)) ∧ ∑ i, (mask (Fintype.card I) r.2.1).eval (x i) = 0 ∧
    r.2.2.degree < (Fintype.card I + Fintype.card P : ℕ)}
/-- m_2, m_3, and the opened entries of the witness rows and of φ'_1..φ'_J. -/
noncomputable def view (ρ : W → F) (ρ' : Fin (J + 1) → F) (comp : (W → F[X]) → F[X])
    (r : (W → F[X]) × (Fin (J + 1) → F[X]) × F[X]) : F[X] × F[X] × (W → P → F) × (Fin J → P → F) :=
  (∑ a, C (ρ a) * r.1 a + ∑ j, C (ρ' j) * r.2.1 j + r.2.2, comp r.1 + mask (Fintype.card I) r.2.1,
    fun a p => (r.1 a).eval (z p), fun j p => (r.2.1 j.succ).eval (z p))
/-- What the simulator draws uniformly. -/
def Views (target : F) : Set (F[X] × F[X] × (W → P → F) × (Fin J → P → F)) :=
  {v | v.1.degree < (Fintype.card I + Fintype.card P : ℕ) ∧
    v.2.1.degree < (Fintype.card I + Fintype.card P + J * Fintype.card I : ℕ) ∧ ∑ i, v.2.1.eval (x i) = target}

theorem deg_comb {ι : Type} [Fintype ι] (ρ : ι → F) (φ : ι → F[X]) {k : ℕ} (h : ∀ a, (φ a).degree < k) :
    (∑ a, C (ρ a) * φ a).degree < k :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun a _ =>
    (C_mul' (ρ a) (φ a) ▸ degree_smul_le _ _ : (C (ρ a) * φ a).degree ≤ _).trans_lt (h a))

/-- With exactly t opened positions the view is a bijection from the coins onto Views. -/
theorem view_bij (hxz : Function.Injective (Sum.elim x z)) (ρ : W → F) (ρ' : Fin (J + 1) → F)
    (comp : (W → F[X]) → F[X]) (w : W → I → F) (target : F)
    (honest : ∀ φ : W → F[X], (∀ a, (φ a).degree < (Fintype.card I + Fintype.card P : ℕ) ∧ ∀ i, (φ a).eval (x i) = w a i) →
      (comp φ).degree < (Fintype.card I + Fintype.card P + J * Fintype.card I : ℕ) ∧ ∑ i, (comp φ).eval (x i) = target) :
    Set.BijOn (view (I := I) z J ρ ρ' comp) (Coins (P := P) x J w) (Views x J target) := by
  have hz : Function.Injective z := fun a b e => Sum.inr.inj (hxz (a₁ := .inr a) (a₂ := .inr b) e)
  have row := fun (u : I → F) (c : P → F) => interp _ hxz (Sum.elim u c)
  simp only [Fintype.card_sum, Sum.forall, Sum.elim_inl, Sum.elim_inr] at row
  refine ⟨fun r ⟨h1, h2, h3, h4⟩ => ⟨deg_add (deg_add (deg_comb _ _ fun a => (h1 a).1) (deg_comb _ _ h2)) h4,
    deg_add (honest _ h1).1 (mask_deg _ _ _ h2), by simp [view, sum_add_distrib, h3, (honest _ h1).2]⟩, ?_, ?_⟩
  · rintro ⟨φ, μ, u⟩ ⟨h1, h2, -, -⟩ ⟨φ', μ', u'⟩ ⟨h1', h2', -, -⟩ e
    simp only [view, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    obtain rfl : φ = φ' := funext fun a => (row (w a) _).unique ⟨(h1 a).1, (h1 a).2, congrFun (congrFun e3 a)⟩
      ⟨(h1' a).1, (h1' a).2, fun _ => rfl⟩
    obtain rfl : μ = μ' := (mask_bij z hz _ J _ (mask_deg _ _ _ h2') _).unique
      ⟨h2, add_left_cancel e2, fun j => congrFun (congrFun e4 j)⟩ ⟨h2', rfl, fun _ _ => rfl⟩
    rw [add_left_cancel e1]
  · rintro ⟨m2, m3, a, c⟩ ⟨h1, h2, h3⟩
    choose φ hφ using fun b => (row (w b) (a b)).exists
    have hon := honest φ fun b => ⟨(hφ b).1, (hφ b).2.1⟩
    obtain ⟨μ, g1, g2, g3⟩ := (mask_bij z hz _ J _ (deg_sub h2 hon.1) c).exists
    refine ⟨(φ, μ, m2 - (∑ a, C (ρ a) * φ a + ∑ j, C (ρ' j) * μ j)), ⟨fun b => ⟨(hφ b).1, (hφ b).2.1⟩, g1, ?_,
      deg_sub h1 (deg_add (deg_comb _ _ fun b => (hφ b).1) (deg_comb _ _ g1))⟩, ?_⟩
    · simp only [g2, eval_sub, sum_sub_distrib, hon.2]; exact sub_eq_zero.mpr h3
    · simp only [view, g2, g3, fun b => (hφ b).2.2, add_sub_cancel]

/-- The two remaining entries of a column follow from fitting. -/
theorem rest_of_view (ρ : W → F) (ρ' : Fin (J + 1) → F) (comp : (W → F[X]) → F[X]) (Ψ : F → (W → F) → F)
    (r : (W → F[X]) × (Fin (J + 1) → F[X]) × F[X]) (p : P) (h : (comp r.1).eval (z p) = Ψ (z p) fun a => (r.1 a).eval (z p)) :
    let v := view (I := I) z J ρ ρ' comp r
    let e0 := v.2.1.eval (z p) - Ψ (z p) (fun a => v.2.2.1 a p) - ∑ j : Fin J, z p ^ ((j + 1) * Fintype.card I) * v.2.2.2 j p
    (r.2.1 0).eval (z p) = e0 ∧
    r.2.2.eval (z p) = v.1.eval (z p) - ∑ a, ρ a * v.2.2.1 a p - (ρ' 0 * e0 + ∑ j, ρ' j.succ * v.2.2.2 j p) := by
  simp only [view, mask, Fin.sum_univ_succ, eval_add, eval_finset_sum, eval_mul, eval_pow, eval_X, eval_C, h,
    Fin.val_zero, zero_mul, pow_zero, one_mul, Fin.val_succ]
  constructor <;> ring
end TapeTheorems.ZeroKnowMask

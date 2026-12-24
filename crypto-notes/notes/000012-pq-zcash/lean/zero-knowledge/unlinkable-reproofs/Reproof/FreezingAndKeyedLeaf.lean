import Reproof.Divergences
import Reproof.Model
/-! Freezing; the keyed leaf with weighted salts. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
section
variable {Msg C Ω Ω' : Type}

theorem run_eq_iff (P : List C → Msg) (S : List Msg → C) (n : ℕ) (v : View Msg C) :
    run P S n = v ↔ (v.2.length = n ∧ chal S v.1 = v.2) ∧ fed P v.2 = v.1 := by
  induction n generalizing v with
  | zero =>
    obtain ⟨ms, cs⟩ := v
    constructor
    · intro h; cases h; simp [chal, fed]
    · rintro ⟨⟨h1, -⟩, h3⟩
      have : cs = [] := List.length_eq_zero_iff.mp h1
      subst this
      have : ms = [] := h3.symm
      subst this; rfl
  | succ n ih =>
    obtain ⟨ms, cs⟩ := v
    constructor
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := (ih (run P S n)).mp rfl
      rw [← h]
      simp [run, chal, fed, h1, h2, h3]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      cases cs with
      | nil => simp at h1
      | cons c cs =>
        simp only [fed] at h3
        subst h3
        simp only [chal, List.cons.injEq] at h2
        have h : run P S n = (fed P cs, cs) :=
          (ih _).mpr ⟨⟨by simpa using h1, h2.2⟩, rfl⟩
        simp [run, h, h2.1]

theorem ext_some {α : Type} {p q : Law (Option α)} (h : ∀ a, p.w (some a) = q.w (some a)) :
    p = q := by
  have e : ∀ p : Law (Option α), p.w none = 1 - p.E fun o => if o = none then 0 else 1 := by
    intro p; rw [w_eq, ← p.E_const 1, ← E_sub, E_const]
    exact p.E_congr fun o => by split_ifs <;> norm_num
  ext o
  cases o with
  | some a => exact h a
  | none =>
    rw [e, e, p.E_sup _ (subset_union_left (s₂ := q.w.support)), q.E_sup _ subset_union_right]
    congr 1
    exact sum_congr rfl fun o _ => by cases o <;> simp [h]

/-- the freezing step, for any way of producing the view that satisfies h and h' -/
theorem fixed_coins_law (μ : Law Ω) (μ' : Law Ω') (P : Ω → List C → Msg) (P' : Ω' → List C → Msg)
    (vw : Ω → View Msg C) (vw' : Ω' → View Msg C) (Cons Good : View Msg C → Prop)
    (h : ∀ r v, vw r = v ↔ Cons v ∧ fed (P r) v.2 = v.1)
    (h' : ∀ r v, vw' r = v ↔ Cons v ∧ fed (P' r) v.2 = v.1)
    (pwi : ∀ v, Cons v → Good v →
      (μ.Pr fun r => fed (P r) v.2 = v.1) = μ'.Pr fun r => fed (P' r) v.2 = v.1) :
    (μ.map fun r => if Good (vw r) then some (vw r) else none)
      = μ'.map fun r => if Good (vw' r) then some (vw' r) else none := by
  refine ext_some fun v => ?_
  have e : ∀ u, ((if Good u then some u else none) = some v) ↔ Good v ∧ u = v := fun u => by
    by_cases g : Good u
    · simp only [g, ite_true, Option.some.injEq]; exact ⟨fun e => ⟨e ▸ g, e⟩, fun e => e.2⟩
    · simp only [g, ite_false, reduceCtorEq, false_iff]; exact fun e => g (e.2 ▸ e.1)
  simp only [w_map, e, h, h']
  by_cases g : Good v
  · by_cases c : Cons v
    · simpa [g, c] using pwi v c g
    · simp [c, Pr]
  · simp [g, Pr]
end

variable {A V Z : Type} [AddCommGroup A] [AddCommGroup V] [Finite A]

theorem leaf_mean (ϖ : Law V) (h : A × V → Z) (T : V →+ A) :
    ((unif A).bind fun u => leafLaw ϖ h T u) = meanLaw ϖ h := by
  refine ext_E fun f => ?_
  simp only [leafLaw, meanLaw, E_bind, E_map]
  rw [E_comm, E_comm (unif A)]
  exact ϖ.E_congr fun s => E_unif_add' (T s) fun u => f (h (u, s))

theorem leaf_ac (ϖ : Law V) (h : A × V → Z) (T : V →+ A) (u : A) (d : Z)
    (hd : (meanLaw ϖ h).w d = 0) : (leafLaw ϖ h T u).w d = 0 := by
  rw [← leaf_mean ϖ h T, w_bind] at hd
  have := (unif A).w_le_E u fun u => (leafLaw ϖ h T u).nonneg d
  rw [hd, w_unif] at this
  have c : (0 : ℝ) < (Nat.card A : ℝ)⁻¹ := by have := Nat.card_pos (α := A); positivity
  exact le_antisymm (by nlinarith) ((leafLaw ϖ h T u).nonneg d)

theorem pair_indep {τ : Law (V →+ A)} (hτ : Universal τ) {s s' : V} (hs : s ≠ s') (a b : A → ℝ) :
    (τ.E fun T => (unif A).E fun u => a (u + T s) * b (u + T s'))
      = (unif A).E a * (unif A).E b := by
  have e : ∀ T : V →+ A, ((unif A).E fun u => a (u + T s) * b (u + T s'))
      = (unif A).E fun u => a (u + T (s - s')) * b u := fun T => by
    rw [← E_unif_add' (T s') fun u => a (u + T (s - s')) * b u]
    exact E_congr _ fun u => by rw [map_sub]; congr 2; abel
  simp only [e]
  rw [E_comm, ← E_mul]
  refine E_congr _ fun u => ?_
  rw [E_mul', ← E_unif_add u a, ← hτ _ (sub_ne_zero.mpr hs), E_map]

theorem leaf_hiding_chi2 [Finite Z] {τ : Law (V →+ A)} (hτ : Universal τ) (ϖ : Law V) (h : A × V → Z)
    {m : ℝ} (hm : ∀ s, ϖ.w s ≤ m) :
    (τ.E fun T => (unif A).E fun u => chi2 (leafLaw ϖ h T u) (meanLaw ϖ h)) ≤ Nat.card Z * m := by
  have := Fintype.ofFinite Z
  have m0 : 0 ≤ m := (ϖ.nonneg 0).trans (hm 0)
  simp only [chi2, E_sum, E_div]
  refine (sum_le_card_nsmul _ _ m fun d hd => ?_).trans ?_
  swap
  · rw [nsmul_eq_mul, Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) m0
  have hq := (meanLaw ϖ h).w_pos (Finsupp.mem_support_iff.mp hd)
  rw [div_le_iff₀ hq]
  set X : V → A → ℝ := fun s u => if h (u, s) = d then 1 else 0 with hX
  have X0 : ∀ s, 0 ≤ (unif A).E (X s) := fun s =>
    E_nonneg _ fun u => by simp only [hX]; split_ifs <;> norm_num
  have eP : ∀ T u, (leafLaw ϖ h T u).w d = ϖ.E fun s => X s (u + T s) := fun T u => w_map _ _ _
  have eQ : (meanLaw ϖ h).w d = ϖ.E fun s => (unif A).E (X s) := by
    rw [meanLaw, w_bind, E_comm]; exact E_congr _ fun u => w_map _ _ _
  have e1 : ∀ T, ((unif A).E fun u => (leafLaw ϖ h T u).w d) = (meanLaw ϖ h).w d := fun T => by
    rw [← leaf_mean ϖ h T, w_bind]
  have e2 : (τ.E fun T => (unif A).E fun u => (leafLaw ϖ h T u).w d * (leafLaw ϖ h T u).w d)
      ≤ (meanLaw ϖ h).w d * (meanLaw ϖ h).w d + m * (meanLaw ϖ h).w d := by
    have a : ∀ T u, (leafLaw ϖ h T u).w d * (leafLaw ϖ h T u).w d
        = ϖ.E fun s => ϖ.E fun s' => X s (u + T s) * X s' (u + T s') := fun T u => by
      simp only [eP, E_mul, E_mul']
    simp only [a, E_comm (unif A) ϖ, E_comm τ ϖ]
    rw [eQ, ← E_mul', ← E_mul, ← E_add]
    refine ϖ.E_mono fun s => ?_
    have b := ϖ.E_mono (f := fun s' => τ.E fun T => (unif A).E fun u => X s (u + T s) * X s' (u + T s'))
      (g := fun s' => (unif A).E (X s) * (unif A).E (X s') + if s' = s then (unif A).E (X s) else 0)
      fun s' => by
        by_cases c : s' = s
        · subst c
          have : ∀ u, X s' u * X s' u = X s' u := fun u => by simp only [hX]; split_ifs <;> norm_num
          simp only [this, E_unif_add', E_const, ite_true]
          nlinarith [X0 s']
        · simp only [c, ite_false, add_zero]; exact (pair_indep hτ (Ne.symm c) _ _).le
    rw [E_add, E_mul, E_ind ϖ s fun _ => (unif A).E (X s)] at b
    exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hm s) (X0 s)))
  have e3 : ∀ p q : ℝ, (p - q) ^ 2 = p * p - 2 * q * p + q * q := fun p q => by ring
  simp only [e3, E_add, E_sub, E_mul, E_const, e1]
  linarith

/-- the joint law of (T, u, digest) is within |Σ| max ϖ of the product law -/
theorem leaf_hiding_dv [Finite Z] {τ : Law (V →+ A)} (hτ : Universal τ) (ϖ : Law V) (h : A × V → Z)
    {m : ℝ} (hm : ∀ s, ϖ.w s ≤ m) {Y : Type} (g : (V →+ A) → A → Z → Y) :
    DV (τ.bind fun T => (unif A).bind fun u => (leafLaw ϖ h T u).map (g T u))
      (τ.bind fun T => (unif A).bind fun u => (meanLaw ϖ h).map (g T u)) (Nat.card Z * m) :=
  (DV.bindR τ fun T _ => DV.bindR (unif A) fun u _ =>
    (DV.of_chi2 (leaf_ac ϖ h T u)).map (g T u)).mono (leaf_hiding_chi2 hτ ϖ h hm)
end Reproofs

import Vrf.Select.Proof.Terms
/-! # The process that names a point and keeps the name in a register -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B N α : Type} {V : X → Type}
set_option linter.unusedSectionVars false

def comp (n : N) : Vec (N × B) →ₗ[ℂ] Vec B := LinearMap.funLeft ℂ ℂ fun b => (n, b)
def joined (L : N → Vec (N × B) →ₗ[ℂ] Vec B) : Vec (N × B) →ₗ[ℂ] Vec (N × B) :=
  LinearMap.pi fun p => (LinearMap.proj p.2).comp (L p.1)
@[simp] theorem comp_joined (L : N → Vec (N × B) →ₗ[ℂ] Vec B) (n Ψ) : comp n (joined L Ψ) = L n Ψ := rfl
theorem comp_ext {Ψ Ψ' : Vec (N × B)} (h : ∀ n, comp n Ψ = comp n Ψ') : Ψ = Ψ' := funext fun p => congrFun (h p.1) p.2
theorem nsq_comp [Fintype N] [Fintype B] (Ψ : Vec (N × B)) : nsq Ψ = ∑ n, nsq (comp n Ψ) := Fintype.sum_prod_type _
theorem nsq_smul [Fintype B] (c : ℂ) (ψ : Vec B) : nsq (c • ψ) = ‖c‖ₑ ^ 2 * nsq ψ := by
  simp [nsq, Finset.mul_sum, mul_pow]
@[simp] theorem nsq_zero [Fintype B] : nsq (0 : Vec B) = 0 := by simp [nsq]
theorem enorm_real_sq (r : ℝ) : ‖(r : ℂ)‖ₑ ^ 2 = .ofReal (r ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem sum_ind [Fintype X] (p : X → Prop) : ∑ x, ind (p x) = (Finset.univ.filter p).card := by
  rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun x _ => by unfold ind; split_ifs <;> simp
theorem sum_ind_le_one [Fintype X] {p : X → Prop} (h : ∀ x y, p x → p y → x = y) : ∑ x, ind (p x) ≤ 1 := by
  rw [sum_ind]; exact_mod_cast Finset.card_le_one.2 fun x hx y hy => h x y (by simpa using hx) (by simpa using hy)
theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by unfold ind; split_ifs <;> simp_all
theorem sum_sel [Fintype X] [Fintype B] (m : Mode) {κ : Kind X} {touch : B → Finset X} (h : ∀ b, κ.Allows (touch b)) (seen ψ) :
    ∑ x, ind (m.now κ seen x) * nsq (sel κ touch x ψ) ≤ m.cost κ * nsq ψ := by
  simp only [nsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  have one : ∀ x, ‖sel κ touch x ψ b‖ₑ ^ 2 = ind (κ = .ask x ∨ x ∈ touch b) * ‖ψ b‖ₑ ^ 2 := fun x => by
    simp only [sel, ind, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp
  simp only [one, ← mul_assoc, ← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  have lay : ∀ w, (touch b).card ≤ w → ∑ x, ind (x ∉ seen) * ind (x ∈ touch b) ≤ w := fun w hw =>
    le_trans (Finset.sum_le_sum fun x _ => mul_le_of_le_one_left' (by unfold ind; split_ifs <;> simp)) (by rw [sum_ind]; simpa using hw)
  have := h b
  cases κ with
  | free => cases m <;> simp [Mode.now, ind]
  | layer w => cases m <;> simp only [Mode.now, Mode.cost, and_true, and_false, reduceCtorEq, false_or] <;>
      first | exact lay w this | simp [ind]
  | ask y =>
    cases m <;> simp only [Mode.now, Mode.cost, and_false, Nat.cast_one] <;> try simp [ind]
    calc _ ≤ ∑ x, if x = y then (1 : ℝ≥0∞) else 0 := Finset.sum_le_sum fun x _ => by split_ifs <;> simp_all
      _ = 1 := by simp

attribute [local irreducible] nsq
/-- A name: the time, the point and its new answer. -/
abbrev Reg (V : X → Type) (D : ℕ) := Option (Fin (D + 1) × Σ x, V x)
variable (m : Mode) (a : (x : X) → V x → ℝ) (D : ℕ)
/-- r is the number of names that can still be given. -/
def Step.name {ι : Type} (s : Step V B ι) (κ : Kind X) (seen : Finset X) (d r : ℕ) : Step V (Reg V D × B) ι where
  touch p := s.touch p.2
  op i g := joined fun
    | none => ((√((r - m.cost κ : ℕ) / r) : ℝ) : ℂ) • (s.op i g).comp (comp none)
    | some n => if (n.1 : ℕ) = m.clock d ∧ m.now κ seen n.2.1 then
        ((a n.2.1 n.2.2 / √r : ℝ) : ℂ) • (s.op i (m.tab g n.2.1 n.2.2)).comp ((sel κ s.touch n.2.1).comp (comp none))
      else (s.op i (update g n.2.1 n.2.2)).comp (comp (some n))
def Skel.name : (T : Skel X α) → T.Ops V B → Finset X → (d r : ℕ) → T.Ops V (Reg V D × B)
  | .ret _, _, _, _, _ => ()
  | .node _ κ k, P, seen, d, r =>
    (P.1.name m a D κ seen d r, fun i => (k i).name (P.2 i) (κ.see seen) (κ.down d) (r - m.cost κ))
variable {m a D} [Fintype X] [∀ x, Fintype (V x)] [Fintype B]

theorem Step.Ok.scaled {ι : Type} {s : Step V B ι} {κ} (ok : s.Ok κ) (c : ℝ) (g ψ) :
    ∑' i, nsq ((c : ℂ) • s.op i g ψ) ≤ .ofReal (c ^ 2) * nsq ψ := by
  simp only [nsq_smul, enorm_real_sq, ENNReal.tsum_mul_left]; exact mul_le_mul_right (ok.norm g ψ) _
theorem Step.Ok.name {ι : Type} {s : Step V B ι} {κ} (ok : s.Ok κ) (ha : ∀ x, ∑ v, ENNReal.ofReal (a x v ^ 2) ≤ 1) (seen d) {r}
    (hr : m.cost κ ≤ r) : (s.name m a D κ seen d r).Ok κ where
  allows p := ok.allows p.2
  near i g x v Ψ h := comp_ext fun n => by
    have off : ∀ n b, x ∈ s.touch b → comp n Ψ b = 0 := fun n b hb => h (n, b) hb
    have up : ∀ (y : X) (u : V y) ψ, (∀ b, x ∈ s.touch b → ψ b = 0) →
        s.op i (update (update g x v) y u) ψ = s.op i (update g y u) ψ := fun y u ψ hψ => by
      by_cases e : x = y
      · subst e; rw [update_idem]
      · rw [update_comm e, ok.near i _ x v ψ hψ]
    rcases n with _ | ⟨t, y, u⟩
    · simp [Step.name, ok.near i g x v _ (off none)]
    · simp only [Step.name, comp_joined]
      split_ifs
      · have z : ∀ b, x ∈ s.touch b → sel κ s.touch y (comp none Ψ) b = 0 := fun b hb => by simp [sel, off none b hb]
        cases m <;> simp [Mode.tab, up _ _ _ z, ok.near i g x v _ z]
      · exact up _ _ _ (off _)
  norm g Ψ := by
    simp only [nsq_comp, Step.name, comp_joined]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Fintype.sum_option, Fintype.sum_option]
    set ψ := comp none Ψ
    have named : ∑ n : Fin (D + 1) × Σ x, V x, ind ((n.1 : ℕ) = m.clock d ∧ m.now κ seen n.2.1) *
        (.ofReal ((a n.2.1 n.2.2 / √r) ^ 2) * nsq (sel κ s.touch n.2.1 ψ)) ≤ .ofReal (m.cost κ / r) * nsq ψ := by
      have t1 : ∑ t : Fin (D + 1), ind ((t : ℕ) = m.clock d) ≤ 1 := sum_ind_le_one fun x y hx hy => Fin.ext (hx.trans hy.symm)
      simp only [Fintype.sum_prod_type, ind_and, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      refine (mul_le_of_le_one_left' t1).trans ?_
      have r2 : ∀ x (v : V x), ENNReal.ofReal ((a x v / √r) ^ 2) = .ofReal (a x v ^ 2) * .ofReal (1 / r) := fun x v => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; congr 1; ring
      simp only [Fintype.sum_sigma, r2, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      calc _ ≤ ∑ x, ENNReal.ofReal (1 / r) * (ind (m.now κ seen x) * nsq (sel κ s.touch x ψ)) :=
            Finset.sum_le_sum fun x _ => by
              rw [mul_left_comm (ENNReal.ofReal _)]; exact mul_le_mul_right (mul_le_of_le_one_left' (ha x)) _
        _ ≤ .ofReal (1 / r) * (m.cost κ * nsq ψ) := by rw [← Finset.mul_sum]; exact mul_le_mul_right (sum_sel m ok.allows seen ψ) _
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    calc _ ≤ .ofReal (√((r - m.cost κ : ℕ) / r) ^ 2) * nsq ψ + ∑ n : Fin (D + 1) × Σ x, V x,
          (ind ((n.1 : ℕ) = m.clock d ∧ m.now κ seen n.2.1) *
            (.ofReal ((a n.2.1 n.2.2 / √r) ^ 2) * nsq (sel κ s.touch n.2.1 ψ)) + nsq (comp (some n) Ψ)) := by
          refine add_le_add (ok.scaled _ g ψ) (Finset.sum_le_sum fun n _ => ?_)
          unfold ind; split_ifs with c
          · simp only [if_pos c, one_mul]; exact le_add_right (ok.scaled _ _ _)
          · simp only [if_neg c]; exact le_add_left (ok.norm _ _)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← add_assoc]
          refine add_le_add_left ((add_le_add_right named _).trans ?_) _
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), Real.sq_sqrt (by positivity), Nat.cast_sub hr,
            ← add_div, sub_add_cancel]
          exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (div_self_le_one _))

namespace Skel
theorem caps_step {ι κ} {k : ι → Skel X α} {q d h} (c : (node ι κ k).Caps q d h) (m : Mode) : m.cost κ ≤ m.budget q h ∧
    (κ.down d < d ∨ m = .ask ∨ ∀ seen x, ¬ m.now κ seen x) ∧
    ∃ q' h', m.budget q' h' = m.budget q h - m.cost κ ∧ ∀ i, (k i).Caps q' (κ.down d) h' := by
  cases κ with
  | free => exact ⟨by cases m <;> simp [Mode.cost], by cases m <;> simp [Mode.now], q, h, by cases m <;> rfl, c⟩
  | ask y => exact ⟨by cases m <;> simp [Mode.cost, Mode.budget, c.1], by cases m <;> simp [Mode.now], q, h - 1, by cases m <;> rfl, c.2⟩
  | layer w => exact ⟨by cases m <;> simp [Mode.cost, Mode.budget, c.1], .inl (Nat.sub_lt c.2.1 one_pos), q - w, h,
      by cases m <;> rfl, c.2.2⟩
theorem name_ok (ha : ∀ x, ∑ v, ENNReal.ofReal (a x v ^ 2) ≤ 1) (T : Skel X α) (P : T.Ops V B) {q d h} (seen)
    (c : T.Caps q d h) (ok : T.Ok P) : T.Ok (T.name m a D P seen d (m.budget q h)) := by
  induction T generalizing q d h seen with
  | ret a => trivial
  | node ι κ k ih =>
    obtain ⟨hc, -, q', h', e, c'⟩ := caps_step c m
    exact ⟨ok.1.name ha seen d hc, fun i => by have := ih i (P.2 i) (κ.see seen) (c' i) (ok.2 i); rw [e] at this; exact this⟩
omit [Fintype X] [∀ x, Fintype (V x)] [Fintype B] in
theorem name_done (T : Skel X α) (P : T.Ops V B) (n : Fin (D + 1) × Σ x, V x) {seen} {d : ℕ} (r g π Ψ)
    (done : n.2.1 ∈ seen ∨ (m ≠ .ask ∧ d < n.1)) :
    comp (some n) (T.fin (T.name m a D P seen d r) g π Ψ) = T.fin P (update g n.2.1 n.2.2) π (comp (some n) Ψ) := by
  induction T generalizing seen d r Ψ with
  | ret a => rfl
  | node ι κ k ih =>
    simp only [fin, name, LinearMap.comp_apply]
    rw [ih _ _ _ _ _ (done.imp κ.see_mono fun c => ⟨c.1, (κ.down_le d).trans_lt c.2⟩)]
    simp only [Step.name, comp_joined]
    rw [if_neg]; · rfl
    rintro ⟨e, n', -⟩
    rcases done with c | ⟨c, l⟩
    · exact n' c
    · cases m <;> simp_all [Mode.clock]
theorem name_term (T : Skel X α) (P : T.Ops V B) (n : Fin (D + 1) × Σ x, V x) {q d h} (seen g π Ψ ψ)
    (c : T.Caps q d h) (ok : T.Ok P) (h0 : comp none Ψ = ((√(m.budget q h) : ℝ) : ℂ) • ψ) (hn : comp (some n) Ψ = 0) :
    comp (some n) (T.fin (T.name m a D P seen d (m.budget q h)) g π Ψ) =
      (a n.2.1 n.2.2 : ℂ) • T.term m g n.2.1 n.2.2 n.1 P seen d π ψ := by
  induction T generalizing q d h seen Ψ ψ with
  | ret a => simpa [fin, term] using hn
  | node ι κ k ih =>
    obtain ⟨hc, hd, q', h', e, c'⟩ := caps_step c m
    simp only [fin, name, term, LinearMap.comp_apply]
    split_ifs with now
    · rw [name_done]
      · simp only [Step.name, comp_joined, if_pos now, LinearMap.smul_apply, LinearMap.comp_apply, h0, map_smul, smul_smul]
        by_cases z : m.budget q h = 0
        · have := sum_sel m ok.1.allows seen ψ
          rw [show m.cost κ = 0 by omega, Nat.cast_zero, zero_mul, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff] at this
          have := this _ (Finset.mem_univ n.2.1)
          rw [ind, if_pos now.2, one_mul, nsq, Finset.sum_eq_zero_iff] at this
          rw [show sel κ P.1.touch n.2.1 ψ = 0 from funext fun b => by simpa using this b (Finset.mem_univ _)]; simp
        · rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (by positivity))]
      · by_cases m' : m = .ask
        · subst m'; left; have := now.2.2; cases κ <;> simp_all [Kind.see]
        · rcases hd with l | l | l
          · exact .inr ⟨m', by rw [now.1]; cases m <;> simp_all [Mode.clock]⟩
          · exact (m' l).elim
          · exact (l _ _ now.2).elim
    · rw [← e]
      refine ih _ _ _ _ _ _ (c' _) (ok.2 _) ?_ ?_
      · simp only [Step.name, comp_joined, LinearMap.smul_apply, LinearMap.comp_apply, h0, map_smul, smul_smul, e]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
        by_cases z : m.budget q h = 0
        · simp [z]
        · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 z)]
      · simp only [Step.name, comp_joined, if_neg now, LinearMap.comp_apply, hn, map_zero]
end Skel
end Vrf.Select

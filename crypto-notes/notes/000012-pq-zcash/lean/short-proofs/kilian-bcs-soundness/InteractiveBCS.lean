import Mathlib
import KilianSoundness
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Classical
noncomputable section
namespace ForkRerunSoundness

section splice
variable {I X : Type} [Fintype I] [Fintype X] {w : I → X → ℝ}
def sp (D : I → Prop) (G G' : I → X) : I → X := fun i => if D i then G i else G' i
lemma splice (D : I → Prop) (H : (I → X) → (I → X) → ℝ) :
    E (pi w) (fun G => E (pi w) (H G)) = E (pi w) fun G => E (pi w) fun G' => H (sp D G G') (sp D G' G) := by
  have inv : Function.Involutive fun z : (I → X) × (I → X) => (sp D z.1 z.2, sp D z.2 z.1) := fun z => by
    ext i <;> simp only [sp] <;> split_ifs <;> rfl
  simp only [E, mul_sum]
  rw [← sum_product', ← sum_product', univ_product_univ, ← Equiv.sum_comp inv.toPerm]
  refine sum_congr rfl fun z _ => ?_
  simp only [Function.Involutive.coe_toPerm, ← mul_assoc]; congr 1
  simp only [pi, ← prod_mul_distrib]; refine prod_congr rfl fun i _ => ?_
  simp only [sp]; split_ifs; exacts [rfl, mul_comm _ _]
def pr2 {A B : Type} (p : A → ℝ) (q : B → ℝ) (z : A × B) : ℝ := p z.1 * q z.2
lemma E_pr2 {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (q : B → ℝ) (g : A → B → ℝ) :
    E (pr2 p q) (fun z => g z.1 z.2) = E p fun a => E q (g a) := by
  simp only [E, pr2, mul_sum, Fintype.sum_prod_type, mul_assoc]
lemma pr2_law {A B : Type} [Fintype A] [Fintype B] {p : A → ℝ} {q : B → ℝ} (h : Law p) (k : Law q) : Law (pr2 p q) :=
  ⟨fun z => mul_nonneg (h.nn _) (k.nn _), by simp only [pr2, Fintype.sum_prod_type, ← mul_sum, k.one, mul_one, h.one]⟩
section
variable {X : Type}
/-- the first rerun with property A -/
def first {R : ℕ} (r : Fin R → X) (A : X → Prop) : Option X := (List.ofFn r).find? fun x => decide (A x)
lemma first_none {R : ℕ} {r : Fin R → X} {A : X → Prop} (h : first r A = none) (i : Fin R) : ¬A (r i) := by
  have := List.find?_eq_none.1 h (r i) (List.mem_ofFn.2 ⟨i, rfl⟩); simpa using this
lemma first_some {R : ℕ} {r : Fin R → X} {A : X → Prop} {x : X} (h : first r A = some x) : A x ∧ ∃ i, r i = x :=
  ⟨by simpa using List.find?_some h, List.mem_ofFn.1 (List.mem_of_find?_eq_some h)⟩
end
end splice

section ibcs
variable {K A St Cm Pf V : Type} {r : ℕ} {P : Fin r → Type} [Fintype K] [Fintype A] [∀ j, Fintype (P j)] [Fintype V] [Nonempty V] [Inhabited A]
lemma sp_sp {I X : Type} (D : I → Prop) (a b c : I → X) : sp D (sp D a b) c = sp D a c := by ext i; simp only [sp]; split_ifs <;> rfl
lemma splice1 {I X : Type} [Fintype I] [Fintype X] {w : I → X → ℝ} (hw : ∀ i, Law (w i)) (D : I → Prop) (g : (I → X) → ℝ) :
    E (pi w) g = E (pi w) fun G => E (pi w) fun G' => g (sp D G G') := by
  have := splice (w := w) D fun G _ => g G
  simpa only [E_const (pi_law hw)] using this
/-- IBCS, r rounds, public coins ρ_j ~ w j, statistical IOP soundness (any causal prover). Finder j: run, rewind to coin j, run again (strict time 2t). -/
theorem ibcs (pk : K → ℝ) (hk : Law pk) (w : Fin r → A → ℝ) (hw : ∀ j, Law (w j)) (C : PCP St (Fin r → A) (Σ j, P j) V) (Lang : St → Prop) (ε : ℝ) (ε0 : 0 ≤ ε)
    (snd : ∀ x (π : (Fin r → A) → (Σ j, P j) → V), (∀ ρ ρ' z, (∀ i < z.1, ρ i = ρ' i) → π ρ z = π ρ' z) → ¬Lang x →
      Pr (pi w) (fun ρ => C.Vf x ρ (π ρ)) ≤ ε)
    (chk : K → ∀ j, Cm → (P j → Option V) × Pf → Prop) (x : K → St) (cm : K → Fin r → (Fin r → A) → Cm)
    (hcm : ∀ k j ρ ρ', (∀ i < j, ρ i = ρ' i) → cm k j ρ = cm k j ρ') (rs : K → (Fin r → A) → ∀ j, (P j → Option V) × Pf) :
    E pk (fun k => Pr (pi w) fun ρ => ¬Lang (x k) ∧ (∀ j, chk k j (cm k j ρ) (rs k ρ j)) ∧
        ∃ π, (∀ z ∈ C.qs (x k) ρ π, (rs k ρ z.1).1 z.2 = some (π z)) ∧ C.Vf (x k) ρ π) ≤
      ε + ∑ j, √(Fintype.card (P j) * E pk fun k => E (pi w) fun ρ => Pr (pi w) fun ρ' =>
        chk k j (cm k j ρ) (rs k ρ j) ∧ chk k j (cm k j ρ) (rs k (sp (· < j) ρ ρ') j) ∧ Cf (rs k ρ j).1 (rs k (sp (· < j) ρ ρ') j).1) := by
  have L : Law (pi w) := by convert pi_law hw
  have sl : ∀ D g, E (pi w) g = E (pi w) fun G => E (pi w) fun G' => g (sp D G G') := fun D g => by convert splice1 hw D g
  have cs : ∀ k j ρ ρ', cm k j (sp (· < j) ρ ρ') = cm k j ρ := fun k j ρ ρ' => hcm _ _ _ _ fun i hi => by simp [sp, hi]
  choose t ht using fun k j σ => plur L (fun ρ => chk k j (cm k j σ) (rs k (sp (· < j) σ ρ) j)) (fun ρ => (rs k (sp (· < j) σ ρ) j).1) univ (fun _ q _ _ => mem_univ q)
  calc _ ≤ E pk fun k => ε + ∑ j, Pr (pi w) fun ρ => chk k j (cm k j ρ) (rs k ρ j) ∧ ¬Agr (t k j (sp (· < j) ρ default)) (rs k ρ j).1 := by
        refine E_mono hk fun k => ?_
        rw [Pr_split _ (fun ρ => ∀ j, Agr (t k j (sp (· < j) ρ default)) (rs k ρ j).1)]
        refine add_le_add ?_ ?_
        · by_cases l : Lang (x k)
          · exact E_le L fun ρ => (ind_f fun z => z.1.1 l).le.trans ε0
          · refine (Pr_mono L fun ρ z => ?_).trans (snd _ (fun ρ z => t k z.1 (sp (· < z.1) ρ default) z.2) (fun ρ ρ' z h => ?_) l)
            · obtain ⟨⟨_, _, π, a, b⟩, g⟩ := z
              exact C.loc _ _ π _ (fun q hq => g q.1 q.2 _ (a q hq)) b
            · congr 1; ext i; simp only [sp]; split_ifs with c; exacts [h i c, rfl]
        · simp only [Pr, ← E_sum]
          refine E_mono L fun ρ => (ind_mono fun z => ?_).trans (ind_ex univ _)
          obtain ⟨j, hj⟩ := not_forall.1 z.2
          exact ⟨j, mem_univ j, z.1.2.1 j, hj⟩
    _ ≤ _ := by
        rw [E_add, E_const hk, E_sum]; refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
        have c := wcs univ (pr2 pk (pi w)) _ _ (pr2_law hk L).nn fun z _ => ht z.1 j (sp (· < j) z.2 default)
        rw [(pr2_law hk L).one, one_mul] at c
        simp only [sp_sp, cs] at c
        convert c using 1
        · refine Eq.trans ?_ (E_pr2 pk (pi w) fun k σ => Pr (pi w) fun ρ => chk k j (cm k j σ) (rs k (sp (· < j) σ ρ) j) ∧
            ¬Agr (t k j (sp (· < j) σ default)) (rs k (sp (· < j) σ ρ) j).1).symm
          congr; ext k; rw [Pr, sl (· < j)]; simp only [sp_sp, cs]; rfl
        · congr 1
          refine Eq.trans ?_ (E_pr2 pk (pi w) fun k σ => (#(univ : Finset (P j)) : ℝ) * E (pi w) fun a => Pr (pi w) fun b =>
            chk k j (cm k j σ) (rs k (sp (· < j) σ a) j) ∧ chk k j (cm k j σ) (rs k (sp (· < j) σ b) j) ∧
              Cf (rs k (sp (· < j) σ a) j).1 (rs k (sp (· < j) σ b) j).1).symm
          rw [← E_mul]; congr; ext k; rw [E_mul, sl (· < j)]; simp only [sp_sp, cs]; rfl
end ibcs

section variants
variable {X : Type} [Fintype X] {p : X → ℝ}
lemma plur0 {V : Type} [Fintype V] [Nonempty V] (U : X → Prop) (o : X → Option V) :
    ∃ t : V, ∀ v, Pr p (fun y => U y ∧ o y ≠ some t) ≤ Pr p fun y => U y ∧ o y ≠ some v := by
  obtain ⟨t, ht⟩ := Finite.exists_min fun v => Pr p fun y => U y ∧ o y ≠ some v
  exact ⟨t, ht⟩
lemma iid_succ (K : ℕ) (f : (Fin (K + 1) → X) → ℝ) : E (iid p (K + 1)) f = E p fun x => E (iid p K) fun r => f (Fin.cons x r) := by
  rw [← E_pr2 p (iid p K) fun x r => f (Fin.cons x r)]
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ => X) _ _ fun z => ?_).symm
  simp [pr2, iid, pi, Fin.prod_univ_succ, Fin.consEquiv]
/-- draw up to K times until A -/
lemma untilK (h : Law p) (A B : X → Prop) (K : ℕ) :
    K * Pr p (fun x => A x ∧ B x) ≤ (1 + K * Pr p A) * Pr (iid p K) fun r => ∃ y, first r A = some y ∧ B y := by
  induction K with
  | zero => simpa using Pr_nn (iid_law h 0) _
  | succ K ih =>
    have e : (Pr (iid p (K + 1)) fun r => ∃ y, first r A = some y ∧ B y) =
        Pr p (fun x => A x ∧ B x) + (Pr (iid p K) fun r => ∃ y, first r A = some y ∧ B y) * (1 - Pr p A) := by
      rw [Pr, iid_succ, ← Pr_not h, Pr, Pr, Pr, ← E_mul, ← E_add]; congr; ext x
      by_cases a : A x
      · simp [first, List.ofFn_succ, a, E_const (iid_law h K), ind_f]
      · simp [first, List.ofFn_succ, a, ind_f, ind_t]
    rw [e]; push_cast
    have a0 := Pr_nn h A; have b0 := Pr_nn h fun x => A x ∧ B x
    have a1 : 0 ≤ 1 - Pr p A := by linarith [Pr_not h A, Pr_nn h fun x => ¬A x]
    have g0 := Pr_nn (iid_law h K) fun r => ∃ y, first r A = some y ∧ B y
    nlinarith [mul_le_mul_of_nonneg_right ih a1, mul_nonneg a0 b0, mul_nonneg a0 (mul_nonneg g0 a1)]
variable {K A St Cm Pf V : Type} {r : ℕ} {P : Fin r → Type} [Fintype K] [Fintype A] [∀ j, Fintype (P j)] [Fintype V] [Nonempty V] [Inhabited A]
lemma sum3 {Z : Type} [Fintype Z] (pk : K → ℝ) (q : X → ℝ) (g : Z → K → X → ℝ) :
    ∑ f : Z × K × X, pr2 pk q f.2 * g f.1 f.2.1 f.2.2 = ∑ z, E pk fun k => E q (g z k) := by
  rw [Fintype.sum_prod_type]; exact sum_congr rfl fun z _ => E_pr2 pk q (g z)
/-- robust form: non-adaptive queries en x ρ i (i < q); ε bounds acceptance after changing < kk asked answers (kk = 1: plain).
Finder: run, pick i, draw up to N coin vectors until that position is asked, rerun once. -/
theorem ibcsRobust (pk : K → ℝ) (hk : Law pk) (w : Fin r → A → ℝ) (hw : ∀ j, Law (w j)) {q N kk : ℕ} (q0 : 0 < q) (N0 : 0 < N) (k0 : 0 < kk)
    (Vf : St → (Fin r → A) → ((Σ j, P j) → V) → Prop) (en : St → (Fin r → A) → Fin q → Σ j, P j) (Lang : St → Prop) (ε : ℝ) (ε0 : 0 ≤ ε)
    (snd : ∀ x (π : (Fin r → A) → (Σ j, P j) → V), (∀ ρ ρ' z, (∀ i < z.1, ρ i = ρ' i) → π ρ z = π ρ' z) → ¬Lang x →
      Pr (pi w) (fun ρ => ∃ π', #{z | (∃ i, en x ρ i = z) ∧ π' z ≠ π ρ z} < kk ∧ Vf x ρ π') ≤ ε)
    (chk : K → ∀ j, Cm → (P j → Option V) × Pf → Prop) (x : K → St) (cm : K → Fin r → (Fin r → A) → Cm)
    (hcm : ∀ k j ρ ρ', (∀ i < j, ρ i = ρ' i) → cm k j ρ = cm k j ρ') (rs : K → (Fin r → A) → ∀ j, (P j → Option V) × Pf) :
    E pk (fun k => Pr (pi w) fun ρ => ¬Lang (x k) ∧ (∀ j, chk k j (cm k j ρ) (rs k ρ j)) ∧
        ∃ π, (∀ z, (∃ i, en (x k) ρ i = z) → (rs k ρ z.1).1 z.2 = some (π z)) ∧ Vf (x k) ρ π) ≤
      ε + √(q * (q + Fintype.card (Σ j, P j) / N) * E pk fun k => E (pi w) fun ρ => E (fun _ : Fin q => 1 / q) fun i => Pr (iid (pi w) N) fun c =>
        ∃ ρ', first c (fun y => ∃ i', en (x k) (sp (· < (en (x k) ρ i).1) ρ y) i' = en (x k) ρ i) = some ρ' ∧ ∀ j, j = (en (x k) ρ i).1 →
        chk k j (cm k j ρ) (rs k ρ j) ∧ chk k j (cm k j ρ) (rs k (sp (· < j) ρ ρ') j) ∧ Cf (rs k ρ j).1 (rs k (sp (· < j) ρ ρ') j).1) / kk := by
  have L : Law (pi w) := by convert pi_law hw
  have q1 : (0:ℝ) < q := by exact_mod_cast q0
  have N1 : (0:ℝ) < N := by exact_mod_cast N0
  have k1 : (0:ℝ) < kk := by exact_mod_cast k0
  have sl : ∀ D g, E (pi w) g = E (pi w) fun G => E (pi w) fun G' => g (sp D G G') := fun D g => by convert splice1 hw D g
  have cs : ∀ k j ρ ρ', cm k j (sp (· < j) ρ ρ') = cm k j ρ := fun k j ρ ρ' => hcm _ _ _ _ fun i hi => by simp [sp, hi]
  let ask : K → (Fin r → A) → (Σ j, P j) → Prop := fun k ρ z => ∃ i, en (x k) ρ i = z
  choose t ht using fun k (z : Σ j, P j) σ => plur0 (p := pi w) (fun ρ => ask k (sp (· < z.1) σ ρ) z ∧ chk k z.1 (cm k z.1 σ) (rs k (sp (· < z.1) σ ρ) z.1) ∧ (rs k (sp (· < z.1) σ ρ) z.1).1 z.2 ≠ none)
    (fun ρ => (rs k (sp (· < z.1) σ ρ) z.1).1 z.2)
  let dev : K → (Fin r → A) → (Σ j, P j) → Prop := fun k ρ z =>
    (ask k ρ z ∧ chk k z.1 (cm k z.1 ρ) (rs k ρ z.1) ∧ (rs k ρ z.1).1 z.2 ≠ none) ∧ (rs k ρ z.1).1 z.2 ≠ some (t k z (sp (· < z.1) ρ default))
  let d : (Σ j, P j) → K → (Fin r → A) → ℝ := fun z k σ => Pr (pi w) fun ρ => dev k (sp (· < z.1) σ ρ) z
  let a : (Σ j, P j) → K → (Fin r → A) → ℝ := fun z k σ => (Pr (pi w) fun ρ => ask k (sp (· < z.1) σ ρ) z) + 1 / N
  have a0 : ∀ z k σ, 0 < a z k σ := fun z k σ => add_pos_of_nonneg_of_pos (Pr_nn L _) (by positivity)
  have c := wcs univ (fun f : (Σ j, P j) × K × (Fin r → A) => pr2 pk (pi w) f.2 * a f.1 f.2.1 f.2.2) (fun f => d f.1 f.2.1 f.2.2 / a f.1 f.2.1 f.2.2) _
    (fun f => mul_nonneg ((pr2_law hk L).nn _) (a0 _ _ _).le) fun f _ => le_rfl
  have e1 : ∀ z k σ, a z k σ * (d z k σ / a z k σ) = d z k σ := fun z k σ => mul_div_cancel₀ _ (a0 z k σ).ne'
  simp only [mul_assoc, sq, e1] at c
  simp only [← mul_assoc (a _ _ _), e1] at c
  rw [sum3, sum3, sum3 pk (pi w) fun z k σ => d z k σ * (d z k σ / a z k σ)] at c
  have cnt : ∀ k ρ (g : (Σ j, P j) → ℝ), (∀ z, 0 ≤ g z) → ∑ z, g z * ind (ask k ρ z) ≤ ∑ i, g (en (x k) ρ i) := fun k ρ g g0 => by
    calc _ ≤ ∑ z, ∑ i, g z * ind (en (x k) ρ i = z) := sum_le_sum fun z _ => by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ((ind_mono fun ⟨i, h⟩ => ⟨i, mem_univ i, h⟩).trans (ind_ex univ _)) (g0 z)
      _ = _ := by rw [sum_comm]; simp [ind]
  calc _ ≤ E pk fun k => ε + (1 / kk) * ∑ z, E (pi w) (d z k) := by
        refine E_mono hk fun k => ?_
        rw [Pr_split _ (fun ρ => #{z | dev k ρ z} < kk)]
        refine add_le_add ?_ ?_
        · by_cases l : Lang (x k)
          · exact E_le L fun ρ => (ind_f fun z => z.1.1 l).le.trans ε0
          · refine (Pr_mono L fun ρ z => ?_).trans (snd _ (fun ρ z => t k z (sp (· < z.1) ρ default)) (fun ρ ρ' z h => ?_) l)
            · obtain ⟨⟨_, e, π, a, b⟩, g⟩ := z
              refine ⟨π, lt_of_le_of_lt (card_le_card fun q hq => ?_) g, b⟩
              have hq := (mem_filter.1 hq).2
              exact mem_filter.2 ⟨mem_univ _, ⟨hq.1, e _, by simp [a q hq.1]⟩, by rw [a q hq.1]; exact fun e => hq.2 (Option.some.inj e)⟩
            · congr 1; ext i; simp only [sp]; split_ifs with c; exacts [h i c, rfl]
        · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (sl (· < z.1) fun ρ => ind (dev k ρ z)).le) (by positivity))
          rw [← E_sum, ← E_mul]
          refine E_mono L fun ρ => ind_le (mul_nonneg (by positivity) (sum_nonneg fun _ _ => ind_nn _)) fun z => ?_
          rw [one_div, inv_mul_eq_div, le_div_iff₀ k1, one_mul]
          simp only [ind, sum_boole]; exact_mod_cast (not_lt.1 z.2).trans (le_of_eq (by congr))
    _ ≤ _ := by
        rw [E_add, E_const hk, E_mul, E_sum, one_div, inv_mul_eq_div]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right (c.trans (Real.sqrt_le_sqrt ?_)) k1.le)
        rw [mul_comm (q:ℝ), mul_assoc]
        refine mul_le_mul ?_ ?_ (sum_nonneg fun z _ => E_nn hk fun k => E_nn L fun σ => mul_nonneg (Pr_nn L _) (div_nonneg (Pr_nn L _) (a0 _ _ _).le)) (by positivity)
        · rw [← E_sum]; refine E_le hk fun k => ?_
          have : ∀ z, E (pi w) (a z k) = E (pi w) (fun ρ => 1 * ind (ask k ρ z)) + 1 / N := fun z => by
            simp only [a, one_mul]; rw [E_add, E_const L, sl (· < z.1) fun ρ => ind (ask k ρ z)]; rfl
          simp only [this]; rw [sum_add_distrib, ← E_sum]
          exact add_le_add (E_le L fun ρ => (cnt k ρ _ fun _ => zero_le_one).trans (by simp)) (by simp [div_eq_mul_inv])
        · rw [← E_sum, ← E_mul]; refine E_mono hk fun k => ?_
          have e : ∀ z, E (pi w) (fun σ => d z k σ * (d z k σ / a z k σ)) = E (pi w) fun ρ => d z k ρ / a z k ρ * ind (dev k ρ z) := fun z => by
            rw [sl (· < z.1) fun ρ => d z k ρ / a z k ρ * ind (dev k ρ z)]; congr; ext σ
            simp only [d, a, sp_sp]; rw [E_mul, mul_comm]; rfl
          simp only [e]; rw [← E_sum, ← E_mul]; refine E_mono L fun ρ => ?_
          refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) ((cnt k ρ (fun z => d z k ρ / a z k ρ * ind (dev k ρ z))
            fun z => mul_nonneg (div_nonneg (Pr_nn L _) (a0 _ _ _).le) (ind_nn _)).trans ?_)
          · rw [mul_assoc, ← ind_and, and_iff_left_of_imp fun h : dev k ρ z => h.1.1]
          rw [E, mul_sum]; refine sum_le_sum fun i _ => ?_
          rw [← mul_assoc, mul_one_div_cancel q1.ne', one_mul]
          generalize en (x k) ρ i = z
          by_cases s : dev k ρ z
          swap
          · rw [ind_f s, mul_zero]; exact Pr_nn (iid_law L N) _
          rw [ind_t s, mul_one, div_le_iff₀' (a0 _ _ _), ← mul_le_mul_iff_right₀ N1, ← mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ N1.le) ((untilK L _ _ N).trans (le_of_eq (by congr 1; simp only [a]; field_simp; ring)))
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 s.1.2.2
          have := ht k z (sp (· < z.1) ρ default) v
          simp only [sp_sp, cs] at this
          refine le_trans (le_of_eq ?_) (this.trans (Pr_mono L fun y a => ⟨a.1.1, ?_⟩))
          · simp only [d, dev, sp_sp, cs]
          · rintro j rfl; exact ⟨s.1.2.1, a.1.2.1, z.2, s.1.2.2, a.1.2.2, by rw [hv]; exact a.2.symm⟩
end variants

end ForkRerunSoundness
#print axioms ForkRerunSoundness.ibcs
#print axioms ForkRerunSoundness.ibcsRobust

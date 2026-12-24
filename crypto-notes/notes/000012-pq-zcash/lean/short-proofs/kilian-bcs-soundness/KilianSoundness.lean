import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Classical
noncomputable section
namespace ForkRerunSoundness
def E {X : Type} [Fintype X] (p f : X → ℝ) : ℝ := ∑ x, p x * f x
def ind (A : Prop) : ℝ := if A then 1 else 0
def Pr {X : Type} [Fintype X] (p : X → ℝ) (A : X → Prop) : ℝ := E p fun x => ind (A x)
structure Law {X : Type} [Fintype X] (p : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  one : ∑ x, p x = 1
/-- product law -/
def pi {I : Type} [Fintype I] {X : I → Type} (p : ∀ i, X i → ℝ) (c : ∀ i, X i) : ℝ := ∏ i, p i (c i)
section basic
variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ}
lemma ind_nn (A : Prop) : 0 ≤ ind A := by unfold ind; split_ifs <;> norm_num
lemma ind_t {A : Prop} (h : A) : ind A = 1 := by simp [ind, h]
lemma ind_f {A : Prop} (h : ¬A) : ind A = 0 := by simp [ind, h]
lemma ind_and (A B : Prop) : ind (A ∧ B) = ind A * ind B := by
  unfold ind; by_cases A <;> by_cases B <;> simp [*]
lemma ind_le {A : Prop} {b : ℝ} (b0 : 0 ≤ b) (h : A → 1 ≤ b) : ind A ≤ b := by
  unfold ind; split_ifs with a; exacts [h a, b0]
lemma ind_mono {A B : Prop} (h : A → B) : ind A ≤ ind B := ind_le (ind_nn _) fun a => (ind_t (h a)).ge
lemma ind_or (A B : Prop) : ind (A ∨ B) ≤ ind A + ind B := by
  unfold ind; by_cases A <;> by_cases B <;> simp [*]
lemma ind_ex {I : Type} (s : Finset I) (A : I → Prop) : ind (∃ i ∈ s, A i) ≤ ∑ i ∈ s, ind (A i) :=
  ind_le (sum_nonneg fun _ _ => ind_nn _) fun ⟨i, hi, a⟩ => (ind_t a).ge.trans (single_le_sum (f := fun i => ind (A i)) (fun _ _ => ind_nn _) hi)
lemma E_mono (h : Law p) {f g : X → ℝ} (k : ∀ x, f x ≤ g x) : E p f ≤ E p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (k x) (h.nn x)
lemma E_const (h : Law p) (a : ℝ) : E p (fun _ => a) = a := by unfold E; rw [← sum_mul, h.one, one_mul]
lemma E_le (h : Law p) {f : X → ℝ} {a : ℝ} (k : ∀ x, f x ≤ a) : E p f ≤ a := (E_mono h k).trans (E_const h a).le
lemma E_nn (h : Law p) {f : X → ℝ} (k : ∀ x, 0 ≤ f x) : 0 ≤ E p f := (E_const h 0).ge.trans (E_mono h k)
lemma E_add (f g : X → ℝ) : E p (fun x => f x + g x) = E p f + E p g := by simp [E, mul_add, sum_add_distrib]
lemma E_mul (a : ℝ) (f : X → ℝ) : E p (fun x => a * f x) = a * E p f := by simp [E, mul_sum, mul_left_comm]
lemma E_sum {I : Type} (s : Finset I) (f : I → X → ℝ) : E p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E p (f i) := by
  simp only [E, mul_sum]; exact sum_comm
lemma E_comm (q : Y → ℝ) (f : X → Y → ℝ) : E p (fun x => E q (f x)) = E q (fun y => E p (fun x => f x y)) := by
  simp only [E, mul_sum]; rw [sum_comm]; simp only [mul_left_comm]
lemma Pr_nn (h : Law p) (A : X → Prop) : 0 ≤ Pr p A := E_nn h fun _ => ind_nn _
lemma Pr_mono (h : Law p) {A B : X → Prop} (k : ∀ x, A x → B x) : Pr p A ≤ Pr p B := E_mono h fun x => ind_mono (k x)
lemma Pr_not (h : Law p) (A : X → Prop) : Pr p (fun x => ¬A x) = 1 - Pr p A := by
  have : Pr p (fun x => ¬A x) + Pr p A = 1 := by
    unfold Pr; rw [← E_add, ← E_const h 1]; congr; ext x; unfold ind; by_cases A x <;> simp [*]
  linarith
variable {I : Type} [Fintype I] {Z : I → Type} [∀ i, Fintype (Z i)] {w : ∀ i, Z i → ℝ}
lemma E_prod (g : ∀ i, Z i → ℝ) : E (pi w) (fun c => ∏ i, g i (c i)) = ∏ i, E (w i) (g i) := by
  simp only [E, pi, ← prod_mul_distrib]; rw [prod_univ_sum]; simp
lemma pi_law (h : ∀ i, Law (w i)) : Law (pi w) :=
  ⟨fun c => prod_nonneg fun i _ => (h i).nn _, by
    have := E_prod (w := w) (fun _ _ => 1); simpa [E, fun i => (h i).one] using this⟩
lemma marg (h : ∀ i, Law (w i)) (i : I) (f : Z i → ℝ) : E (pi w) (fun c => f (c i)) = E (w i) f := by
  have := E_prod (w := w) (Function.update (fun _ _ => 1) i f)
  rw [prod_eq_single i (fun b _ hb => by rw [Function.update_of_ne hb, E_const (h b)]) (by simp), Function.update_self] at this
  rw [← this]; congr; ext c
  rw [prod_eq_single i (fun b _ hb => by rw [Function.update_of_ne hb]) (by simp), Function.update_self]
/-- R independent samples -/
def iid (p : X → ℝ) (R : ℕ) : (Fin R → X) → ℝ := pi fun _ => p
lemma iid_law (h : Law p) (R : ℕ) : Law (iid p R) := by
  have := pi_law (I := Fin R) (w := fun _ => p) fun _ => h; unfold iid; convert this
end basic

section plur
variable {X P V : Type} [Fintype X] {p : X → ℝ}
def Cf (o o' : P → Option V) : Prop := ∃ q, o q ≠ none ∧ o' q ≠ none ∧ o q ≠ o' q
def Agr (t : P → V) (o : P → Option V) : Prop := ∀ q v, o q = some v → t q = v
lemma Pr_split (A B : X → Prop) : Pr p A = Pr p (fun x => A x ∧ B x) + Pr p (fun x => A x ∧ ¬B x) := by
  unfold Pr; rw [← E_add]; congr; ext x; unfold ind; by_cases A x <;> by_cases B x <;> simp [*]
/-- plurality table: miss^2 ≤ l * Pr[two independent useful runs conflict] -/
theorem plur [Fintype V] [Nonempty V] (h : Law p) (U : X → Prop) (op : X → P → Option V) (L : Finset P) (hL : ∀ x q, U x → op x q ≠ none → q ∈ L) :
    ∃ t : P → V, Pr p (fun x => U x ∧ ¬Agr t (op x)) ^ 2 ≤ L.card * E p fun x => Pr p fun y => U x ∧ U y ∧ Cf (op x) (op y) := by
  have : ∀ q, ∃ v, ∀ v', Pr p (fun y => (U y ∧ op y q ≠ none) ∧ op y q = some v') ≤ Pr p (fun y => (U y ∧ op y q ≠ none) ∧ op y q = some v) :=
    fun q => Finite.exists_max _
  choose t ht using this
  refine ⟨t, ?_⟩
  have : ∀ x, ∃ k : Option P, U x ∧ ¬Agr t (op x) → ∃ q v, k = some q ∧ op x q = some v ∧ t q ≠ v := fun x => by
    by_cases c : Agr t (op x)
    · exact ⟨none, fun z => absurd c z.2⟩
    · unfold Agr at c; push Not at c; obtain ⟨q, v, a, b⟩ := c; exact ⟨some q, fun _ => ⟨q, v, rfl, a, b⟩⟩
  choose k hk using this
  set b : P → ℝ := fun q => Pr p fun x => (U x ∧ ¬Agr t (op x)) ∧ k x = some q with hb
  have h1 : Pr p (fun x => U x ∧ ¬Agr t (op x)) ≤ ∑ q ∈ L, b q := by
    simp only [hb]; unfold Pr; rw [← E_sum]
    refine E_mono h fun x => (ind_mono fun z => ?_).trans (ind_ex _ _)
    obtain ⟨q, v, a, c, _⟩ := hk x z
    exact ⟨q, hL x q z.1 (by simp [c]), z, a⟩
  have h2 : ∑ q ∈ L, b q ^ 2 ≤ E p fun x => Pr p fun y => U x ∧ U y ∧ Cf (op x) (op y) := by
    have : ∑ q ∈ L, b q ^ 2 = E p fun x => ∑ q ∈ L, b q * ind ((U x ∧ ¬Agr t (op x)) ∧ k x = some q) := by
      rw [E_sum]; exact sum_congr rfl fun q _ => by rw [E_mul, sq]; rfl
    rw [this]; refine E_mono h fun x => ?_
    by_cases z : U x ∧ ¬Agr t (op x)
    · obtain ⟨q, v, a, c, d⟩ := hk x z
      rw [sum_eq_single q (fun q' _ n => by rw [ind_f (fun w => n (Option.some.inj (w.2.symm.trans a))), mul_zero])
        (fun n => absurd (hL x q z.1 (by simp [c])) n), ind_t ⟨z, a⟩, mul_one]
      have s1 := Pr_split (p := p) (fun y => U y ∧ op y q ≠ none) (fun y => op y q = some v)
      have s2 := Pr_split (p := p) (fun y => U y ∧ op y q ≠ none) (fun y => op y q = some (t q))
      have s3 : b q ≤ Pr p fun y => (U y ∧ op y q ≠ none) ∧ ¬op y q = some (t q) := Pr_mono h fun y w => by
        obtain ⟨q', v', a', c', d'⟩ := hk y w.1
        obtain rfl : q' = q := Option.some.inj (a'.symm.trans w.2)
        exact ⟨⟨w.1.1, by simp [c']⟩, by rw [c']; exact fun e => d' (Option.some.inj e).symm⟩
      have s4 : Pr p (fun y => (U y ∧ op y q ≠ none) ∧ ¬op y q = some v) ≤ Pr p fun y => U x ∧ U y ∧ Cf (op x) (op y) :=
        Pr_mono h fun y w => ⟨z.1, w.1.1, q, by simp [c], w.1.2, by rw [c]; exact fun e => w.2 e.symm⟩
      linarith [ht q v]
    · rw [sum_eq_zero fun q _ => by rw [ind_f (fun w => z w.1), mul_zero]]; exact Pr_nn h _
  calc _ ≤ (∑ q ∈ L, b q) ^ 2 := pow_le_pow_left₀ (Pr_nn h _) h1 2
    _ ≤ L.card * ∑ q ∈ L, b q ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
/-- weighted Cauchy-Schwarz: m_f^2 ≤ c_f gives sum Z m ≤ sqrt(sum Z * sum Z c) -/
lemma wcs {F : Type} (s : Finset F) (Z m c : F → ℝ) (Z0 : ∀ f, 0 ≤ Z f) (hm : ∀ f ∈ s, m f ^ 2 ≤ c f) :
    ∑ f ∈ s, Z f * m f ≤ √((∑ f ∈ s, Z f) * ∑ f ∈ s, Z f * c f) := by
  apply Real.le_sqrt_of_sq_le
  calc _ ≤ (∑ f ∈ s, Z f) * ∑ f ∈ s, Z f * m f ^ 2 :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun f _ => Z0 f) (fun f _ => mul_nonneg (Z0 f) (sq_nonneg _)) fun f _ => le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hm f hf) (Z0 f)) (sum_nonneg fun f _ => Z0 f)
end plur
section kilian
variable {K A St Cm Pf P V : Type} [Fintype K] [Fintype A] [Fintype P] [Fintype V] [Nonempty V]
/-- PCP with adaptive queries: Vf x ρ π decides reading π only on qs x ρ π. -/
structure PCP (St A P V : Type) where
  Vf : St → A → (P → V) → Prop
  qs : St → A → (P → V) → Set P
  loc : ∀ x ρ π π', (∀ q ∈ qs x ρ π, π' q = π q) → Vf x ρ π → Vf x ρ π'
/-- Kilian's verifier: the openings check, and the PCP verifier accepts reading opened positions only. -/
def KAcc (C : PCP St A P V) (chk : Cm → (P → Option V) → Pf → Prop) (x : St) (cm : Cm) (ρ : A) (z : (P → Option V) × Pf) : Prop :=
  chk cm z.1 z.2 ∧ ∃ π, (∀ q ∈ C.qs x ρ π, z.1 q = some (π q)) ∧ C.Vf x ρ π
/-- k = (commitment key, advice, prover coins). The prover picks statement x k and commitment cm k, gets ρ ~ w, answers rs k ρ.
The binding adversary runs the last move twice, on independent ρ, ρ' (strict time 2t), and wins if both openings check and disagree. -/
theorem kilian (pk : K → ℝ) (hk : Law pk) (w : A → ℝ) (hw : Law w) (C : PCP St A P V) (Lang : St → Prop) (ε : ℝ) (ε0 : 0 ≤ ε)
    (snd : ∀ x π, ¬Lang x → Pr w (fun ρ => C.Vf x ρ π) ≤ ε)
    (chk : K → Cm → (P → Option V) → Pf → Prop) (x : K → St) (cm : K → Cm) (rs : K → A → (P → Option V) × Pf) :
    E pk (fun k => Pr w fun ρ => ¬Lang (x k) ∧ KAcc C (chk k) (x k) (cm k) ρ (rs k ρ)) ≤
      ε + √(Fintype.card P * E pk fun k => E w fun ρ => Pr w fun ρ' =>
        chk k (cm k) (rs k ρ).1 (rs k ρ).2 ∧ chk k (cm k) (rs k ρ').1 (rs k ρ').2 ∧ Cf (rs k ρ).1 (rs k ρ').1) := by
  choose t ht using fun k => plur hw (fun ρ => chk k (cm k) (rs k ρ).1 (rs k ρ).2) (fun ρ => (rs k ρ).1) univ (fun _ q _ _ => mem_univ q)
  have c := wcs univ pk _ _ hk.nn fun k _ => ht k
  rw [hk.one, one_mul] at c
  rw [← E_mul, ← E_const hk ε]
  refine le_trans ?_ (add_le_add le_rfl c)
  refine le_trans ?_ (E_add (p := pk) _ _).le
  refine E_mono hk fun k => ?_
  rw [Pr_split _ (fun ρ => Agr (t k) (rs k ρ).1)]
  refine add_le_add ?_ (Pr_mono hw fun ρ z => ⟨z.1.2.1, z.2⟩)
  by_cases l : Lang (x k)
  · exact E_le hw fun ρ => (ind_f fun z => z.1.1 l).le.trans ε0
  · refine (Pr_mono hw fun ρ z => ?_).trans (snd _ (t k) l)
    obtain ⟨⟨_, _, π, a, b⟩, g⟩ := z
    exact C.loc _ _ π _ (fun q hq => g q _ (a q hq)) b
end kilian

end ForkRerunSoundness
#print axioms ForkRerunSoundness.plur
#print axioms ForkRerunSoundness.kilian

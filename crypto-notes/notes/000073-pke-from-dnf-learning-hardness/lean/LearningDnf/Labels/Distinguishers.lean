import LearningDnf.Labels.Defs
import LearningDnf.Learning.Learners

/-! # What hard labels say about distinguishers

Each proof that the hint problem is hard turns a solver into a probabilistic circuit that tells the true labels from coin
tosses. By definition there is none that does so on average over the formula. A circuit cannot even do so for a noticeable
fraction of the formulas, with advantages of either sign: on two blocks of examples we could square its advantage. -/

noncomputable section
namespace LearningDnf.Distinguishers
open Pke Finset

variable {α β A Ω Ξ : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] {s t : ℕ}

/-! ## Independent samples -/

/-- Independent samples of X, one for each element of A. -/
def samples (A : Type) [Finite A] (X : Ω → α) : Law (A → α) := law fun (ξ : A → Ω) a => X (ξ a)

theorem ex_samples [Finite A] (X : Ω → α) (φ : (A → α) → ℝ) :
    (samples A X).ex φ = (unif (A → Ω)).ex fun ξ => φ fun a => X (ξ a) := rfl

theorem ex_unif_pairs [Finite A] (F : (A → Ω × Ξ) → ℝ) :
    (unif (A → Ω × Ξ)).ex F = (unif (A → Ω)).ex fun ω => (unif (A → Ξ)).ex fun ξ => F fun a => (ω a, ξ a) := by
  let e := (Equiv.arrowProdEquivProdArrow A (fun _ => Ω) fun _ => Ξ).symm
  rw [← law_bijective e.bijective]
  exact ex_unif_pair fun p => F (e p)

/-- The two halves of a list of samples are independent. -/
theorem ex_two_blocks [Finite A] (X : Ω → α) (φ ψ : (A → α) → ℝ) :
    ((samples (A ⊕ A) X).ex fun e => φ (fun a => e (.inl a)) * ψ fun a => e (.inr a)) =
      (samples A X).ex φ * (samples A X).ex ψ := by
  rw [ex_samples, ← law_bijective (Equiv.sumArrowEquivProdArrow A A Ω).symm.bijective, ← Law.ex_prod_mul]
  exact ex_unif_pair fun p : (A → Ω) × (A → Ω) => φ (fun a => X (p.1 a)) * ψ fun a => X (p.2 a)

/-! ## Probabilistic circuits -/

variable [Bits α] [Bits β] {φ ψ : α → ℝ}

/-- φ is the probability with which some probabilistic circuit of size s accepts. -/
def IsTest (s : ℕ) (φ : α → ℝ) : Prop :=
  ∃ (Γ : Coins) (T : Γ → α → F2), (∀ γ, HasCirc (T γ) s) ∧ ∀ e, φ e = (unif Γ).pr fun γ => T γ e = 1

theorem IsTest.of_circuits {T : Ω → α → F2} (h : ∀ ω, HasCirc (T ω) s) : IsTest s fun e => (unif Ω).pr fun ω => T ω e = 1 :=
  ⟨.of Ω, T, h, fun _ => rfl⟩

theorem IsTest.of_circuit {T : α → F2} (h : HasCirc T s) : IsTest s fun e => if T e = 1 then 1 else 0 :=
  ⟨.of Unit, fun _ => T, fun _ => h, fun e => by rw [Law.pr_eq, Law.ex_const]⟩

theorem IsTest.mono (h : IsTest s φ) (le : s ≤ t) : IsTest t φ :=
  let ⟨Γ, T, small, eq⟩ := h
  ⟨Γ, T, fun γ => (small γ).mono le, eq⟩

theorem IsTest.comp_proj (h : IsTest s φ) {g : β → α} (hg : IsProj g) : IsTest s fun b => φ (g b) :=
  let ⟨Γ, T, small, eq⟩ := h
  ⟨Γ, fun γ b => T γ (g b), fun γ => (small γ).comp_proj hg, fun _ => eq _⟩

/-- A test may first apply a random circuit to its input. -/
theorem IsTest.after (h : IsTest s φ) {g : Ξ → β → α} (hg : ∀ ξ, HasCirc (g ξ) t) :
    IsTest (s + t) fun b => (unif Ξ).ex fun ξ => φ (g ξ b) := by
  obtain ⟨Γ, T, small, eq⟩ := h
  refine ⟨.of (Ξ × Γ), fun (p : Ξ × Γ) b => T p.2 (g p.1 b), fun p => (small _).comp (hg _), fun b => ?_⟩
  simp only [eq]
  exact (pr_unif_prod fun p : Ξ × Γ => T p.2 (g p.1 b) = 1).symm

theorem IsTest.mul (h : IsTest s φ) (h' : IsTest t ψ) : IsTest (s + t + 1) fun e => φ e * ψ e := by
  obtain ⟨Γ, T, small, eq⟩ := h
  obtain ⟨Γ', T', small', eq'⟩ := h'
  refine ⟨.of (Γ × Γ'), fun (p : Γ × Γ') e => T p.1 e * T' p.2 e, fun p => (small _).mul (small' _), fun e => ?_⟩
  refine Eq.trans ?_ (pr_unif_prod fun p : Γ × Γ' => T p.1 e * T' p.2 e = 1).symm
  simp only [eq, eq', Law.pr_eq]
  rw [← Law.ex_prod_mul]
  refine congrArg (unif Γ).ex (funext fun γ => congrArg (unif Γ').ex (funext fun γ' => ?_))
  by_cases a : T γ e = 1 <;> simp [F2.mul_eq_one_iff, a]

theorem IsTest.fooled [Finite α] {μ ν : Law α} {ε : ℝ} (h : IsTest s φ) (alike : μ ≈[s, ε] ν) : |μ.ex φ - ν.ex φ| ≤ ε := by
  obtain ⟨Γ, T, small, eq⟩ := h
  have swap (μ : Law α) : μ.ex φ = (unif Γ).ex fun γ => μ.pr fun e => T γ e = 1 := by
    simp only [funext eq, Law.pr_eq]
    exact Law.ex_comm ..
  rw [swap, swap]
  exact alike.prob _ small

/-! ## Hard labels -/

variable {N L : ℕ} {C : Class N} (d : HardLabels C L)

def trueExample (ω : d.Ω) (ξ : d.Ξ) : Example N := (d.point ω ξ, d.f ω (d.point ω ξ))

def tossedExample (ω : d.Ω) (p : d.Ξ × F2) : Example N := (d.point ω p.1, p.2)

variable [Fintype A]

/-- The advantage of a test in telling the labels of the formula ω from coin tosses. -/
def advantage (φ : (A → Example N) → ℝ) (ω : d.Ω) : ℝ :=
  (samples A (trueExample d ω)).ex φ - (samples A (tossedExample d ω)).ex φ

theorem mean_advantage_le {φ : (A → Example N) → ℝ} (test : IsTest (2 ^ L) φ) (few : Fintype.card A ≤ 2 ^ L) :
    |(unif d.Ω).ex (advantage d φ)| ≤ 1 / 2 ^ L := by
  have zip : IsProj fun (p : (A → V N) × (A → F2)) a => (p.1 a, p.2 a) := by fun_prop
  refine le_of_eq_of_le (congrArg _ ?_) ((test.comp_proj zip).fooled (d.random A few))
  unfold advantage
  simp only [Law.ex_sub, ex_samples, ex_unif_pairs, law, Law.ex_map, ex_unif_pair]
  rfl

/-- The advantage is small for almost every single formula. -/
theorem mean_square_advantage_le {φ : (A → Example N) → ℝ} (test : IsTest s φ) (small : s + s + 1 ≤ 2 ^ L)
    (few : Fintype.card A + Fintype.card A ≤ 2 ^ L) : ((unif d.Ω).ex fun ω => advantage d φ ω ^ 2) ≤ 3 * (1 / 2 ^ L) := by
  let both (ψ : (A → Example N) → ℝ) (e : A ⊕ A → Example N) : ℝ := φ (fun a => e (.inl a)) * ψ fun a => e (.inr a)
  have fooled {ψ} (h : IsTest s ψ) : |(unif d.Ω).ex (advantage d (both ψ))| ≤ 1 / 2 ^ L :=
    mean_advantage_le d (((test.comp_proj (by fun_prop)).mul (h.comp_proj (by fun_prop))).mono small) (by simpa using few)
  -- The same test, after it has replaced the labels by its own coin tosses.
  let blind (e : A → Example N) : ℝ := (unif (A → F2)).ex fun y => φ fun a => ((e a).1, y a)
  have blind_test : IsTest s blind :=
    test.after (t := 0) (g := fun (y : A → F2) (e : A → Example N) a => ((e a).1, y a)) fun y => IsProj.hasCirc (by fun_prop)
  have square (ω) : advantage d φ ω ^ 2 = advantage d (both φ) ω - 2 * advantage d (both blind) ω := by
    have on_true : (samples A (trueExample d ω)).ex blind = (samples A (tossedExample d ω)).ex φ :=
      (ex_unif_pairs fun ξ => φ fun a => tossedExample d ω (ξ a)).symm
    have on_tossed : (samples A (tossedExample d ω)).ex blind = (samples A (trueExample d ω)).ex blind := by
      rw [ex_samples, ex_unif_pairs]
      exact congrArg (unif _).ex (funext fun ξ => Law.ex_const _ (blind fun a => trueExample d ω (ξ a)))
    simp only [advantage, both, ex_two_blocks, on_tossed, on_true]
    ring
  simp only [square, Law.ex_sub, Law.ex_const_mul]
  linarith [abs_le.1 (fooled test) |>.2, abs_le.1 (fooled blind_test) |>.1]

/-- So a distinguisher gains nothing from a little advice g about the formula, even if it then has to be lucky with its
coins u. -/
theorem advice_does_not_help {G : Type} [Fintype G] {φ : G → Ω → (A → Example N) → ℝ} {p η : ℝ} (test : ∀ g u, IsTest s (φ g u))
    (small : s + s + 1 ≤ 2 ^ L) (few : Fintype.card A + Fintype.card A ≤ 2 ^ L) (pos : 0 < η)
    (works : ∀ ω, ∃ g, p ≤ (unif Ω).pr fun u => η ≤ |advantage d (φ g u) ω|) :
    p * η ^ 2 ≤ Fintype.card G * (3 * (1 / 2 ^ L)) := by
  have each (ω) : p * η ^ 2 ≤ ∑ g, (unif Ω).ex fun u => advantage d (φ g u) ω ^ 2 := by
    obtain ⟨g, often⟩ := works ω
    have markov := (unif Ω).pr_ge_le (fun u => sq_nonneg (advantage d (φ g u) ω)) (pow_pos pos 2)
    have squared := (unif Ω).pr_mono fun u (h : η ≤ |advantage d (φ g u) ω|) => (pow_le_pow_left₀ pos.le h 2).trans (sq_abs _).le
    exact ((le_div_iff₀ (pow_pos pos 2)).1 (often.trans (squared.trans markov))).trans
      (single_le_sum (f := fun g => (unif Ω).ex fun u => advantage d (φ g u) ω ^ 2)
        (fun g _ => Law.ex_nonneg _ _ fun _ => sq_nonneg _) (mem_univ g))
  refine ((unif d.Ω).const_le_ex each).trans ?_
  rw [Law.ex_sum]
  refine (sum_le_sum (g := fun _ => 3 * (1 / 2 ^ L)) fun g _ => ?_).trans (by simp)
  rw [Law.ex_comm]
  exact Law.ex_le_const _ fun u => mean_square_advantage_le d (test g u) small few

end LearningDnf.Distinguishers

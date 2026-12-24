import LearningDnf.Background.Chance
import LearningDnf.Labels.Distinguishers

/-! # Equations in lookups, and searching by counting

The unknowns are k pointers j. An equation says that some sum of products of lookups is 1, and a system is an AND of ORs of
equations. The parity of the number of solutions, counted with random weights, shows whether there is a solution. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace LearningDnf.Equations
open Pke Finset Distinguishers Chance

/-- For each product in W, a coefficient and k tables with entries indexed by D. -/
abbrev Equation (W : Type) (k : ℕ) (D : Type) : Type := W → F2 × (Fin k → D → F2)

/-- For each clause in I, a list of equations indexed by I'. -/
abbrev System (I I' W : Type) (k : ℕ) (D : Type) : Type := I → I' → Equation W k D

variable {I I' W D : Type} [Fintype I] [Fintype I'] [Fintype W] [Fintype D] {k : ℕ}

def value (E : Equation W k D) (j : Fin k → D) : F2 := ∑ w, (E w).1 * ∏ a, (E w).2 a (j a)

def Solves (j : Fin k → D) (S : System I I' W k D) : Prop := ∀ i, ∃ i', value (S i i') j = 1

/-- The bit that says whether j is a solution. -/
def solves (j : Fin k → D) (S : System I I' W k D) : F2 := ∏ i, (∏ i', (value (S i i') j + 1) + 1)

omit [Fintype D] in
theorem solves_eq_one {j : Fin k → D} {S : System I I' W k D} : solves j S = 1 ↔ Solves j S := by
  simp only [solves, Solves, prod_bits_eq_one, F2.add_one_eq_one_iff, not_forall, not_not]

/-- The number of solutions modulo 2, when each counts with the product of the weights of its pointers. -/
def weightedCount (p : System I I' W k D × (Fin k → D → F2)) : F2 := ∑ j : Fin k → D, solves j p.1 * ∏ a, p.2 a (j a)

/-- Circuits of size s count the solutions of all systems in k pointers of ρ bits that have n clauses, n equations in a
clause, and 2^ρ products in an equation. -/
def CountingIsEasy (k n ρ s : ℕ) : Prop := ∀ (I I' W D : Type) [Fintype I] [Fintype I'] [Fintype W] [Fintype D],
  Fintype.card I ≤ n → Fintype.card I' ≤ n → Fintype.card W ≤ 2 ^ ρ → Fintype.card D ≤ 2 ^ ρ →
    HasCirc (weightedCount : System I I' W k D × _ → F2) s

theorem CountingIsEasy.mono {n ρ ρ' s s' : ℕ} (h : CountingIsEasy k n ρ s) (shorter : ρ' ≤ ρ) (larger : s ≤ s') :
    CountingIsEasy k n ρ' s' := fun I I' W D _ _ _ _ hI hI' hW hD =>
  have fewer := Nat.pow_le_pow_right two_pos shorter
  (h I I' W D hI hI' (hW.trans fewer) (hD.trans fewer)).mono larger

theorem pr_dotProduct_eq_half {v : D → F2} (nonzero : v ≠ 0) (c : F2) : ((unif (D → F2)).pr fun r => v ⬝ᵥ r = c) = 1 / 2 := by
  simpa using pr_eq_of_unif (law_dotProduct nonzero) c

/-- **Isolation.** A nonzero multilinear form in k vectors is 1 with probability at least 2^-k. -/
theorem isolation : ∀ {k : ℕ} (F : (Fin k → D) → F2) (j : Fin k → D), F j = 1 →
    1 / 2 ^ k ≤ (unif (Fin k → D → F2)).pr fun r => ∑ j : Fin k → D, F j * ∏ a, r a (j a) = 1
  | 0, F, j, h => by
    have all (j') : F j' = 1 := Subsingleton.elim j j' ▸ h
    simp [all, Law.pr_eq]
  | k + 1, F, j, h => by
    let G (r : Fin k → D → F2) (x : D) : F2 := ∑ j : Fin k → D, F (Fin.cons x j) * ∏ a, r a (j a)
    have split (r₀ : D → F2) (r) : ∑ j, F j * ∏ a, (Fin.cons r₀ r : Fin (k + 1) → D → F2) a (j a) = G r ⬝ᵥ r₀ := by
      rw [← (Fin.consEquiv fun _ => D).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => Eq.trans (sum_congr rfl fun j _ => ?_) (sum_mul ..).symm
      change F (Fin.cons x j) * ∏ a, (Fin.cons r₀ r : Fin (k + 1) → D → F2) a ((Fin.cons x j : Fin (k + 1) → D) a) = _
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have rest := isolation (fun j' => F (Fin.cons (j 0) j')) (Fin.tail j) (by simpa only [Fin.cons_self_tail] using h)
    rw [Law.pr_eq] at rest
    rw [Law.pr_eq, ex_cons, Law.ex_comm]
    calc (1 / 2 ^ (k + 1) : ℝ) = 1 / 2 * (1 / 2 ^ k) := by rw [pow_succ]; field_simp
      _ ≤ 1 / 2 * (unif _).ex fun r => if G r (j 0) = 1 then 1 else 0 := mul_le_mul_of_nonneg_left rest (by norm_num)
      _ ≤ _ := ?_
    rw [← Law.ex_const_mul]
    refine Law.ex_mono _ fun r => ?_
    simp only [split, ← Law.pr_eq]
    split_ifs with one
    · rw [pr_dotProduct_eq_half fun zero => zero_ne_one ((congrFun zero _).symm.trans one), mul_one]
    · rw [mul_zero]
      exact Law.pr_nonneg ..

/-- **Pseudorandom labels make counting hard.** Suppose that a list of examples can be turned into a system of equations,
using coins γ, such that for true labels the system often has a solution, while for coin tosses each single j is very
unlikely to solve it. Then counting solutions would tell the two cases apart. -/
theorem counting_is_hard {N L n ρ p S : ℕ} {C : Class N} {A Γ : Type} [Fintype A] [Finite Γ] [Nonempty Γ] (d : HardLabels C L)
    (system : Γ → (A → Example N) → System I I' W k D) (cheap : ∀ γ, LocalCirc (system γ) (2 ^ ρ))
    (complete : 1 / 2 ^ p ≤ (unif d.Ω).ex fun ω => (unif Γ).ex fun γ =>
      (samples A (trueExample d ω)).pr fun e => ∃ j, Solves j (system γ e))
    (sound : ∀ ω γ j, ((samples A (tossedExample d ω)).pr fun e => Solves j (system γ e)) ≤ 1 / 2 ^ (ρ * k + (k + p + 2)))
    (hI : Fintype.card I ≤ n) (hI' : Fintype.card I' ≤ n) (hW : Fintype.card W ≤ 2 ^ ρ) (hD : Fintype.card D ≤ 2 ^ ρ)
    (hA : Fintype.card A ≤ 2 ^ L) (size : S + ρ + 2 ≤ L) (level : k + p + 2 ≤ L) : ¬CountingIsEasy k n ρ (2 ^ S) := by
  intro easy
  let φ (e : A → Example N) : ℝ := (unif Γ).ex fun γ => (unif (Fin k → D → F2)).pr fun r => weightedCount (system γ e, r) = 1
  have fits : 2 ^ S + (2 * 2 ^ S + 1) * 2 ^ ρ ≤ 2 ^ L := le_trans
    (by rw [pow_add, pow_add]; nlinarith [S.two_pow_pos, ρ.two_pow_pos]) (Nat.pow_le_pow_right two_pos size)
  have test : IsTest (2 ^ L) φ := ⟨.of (Γ × (Fin k → D → F2)), fun (c : Γ × _) e => weightedCount (system c.1 e, c.2),
    fun c => ((easy I I' W D hI hI' hW hD).comp_local ((cheap _).prodMk (IsProj.const _).localCirc)).mono fits,
    fun e => (pr_unif_prod fun c : Γ × (Fin k → D → F2) => weightedCount (system c.1 e, c.2) = 1).symm⟩
  have accepts (ω) : 1 / 2 ^ k * ((unif Γ).ex fun γ => (samples A (trueExample d ω)).pr fun e => ∃ j, Solves j (system γ e)) ≤
      (samples A (trueExample d ω)).ex φ := by
    classical
    rw [← Law.ex_const_mul, (samples A _).ex_comm]
    refine Law.ex_mono _ fun γ => ?_
    rw [Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun e => ?_
    split_ifs with h
    · exact (mul_one _).trans_le (isolation (solves · (system γ e)) _ (solves_eq_one.2 h.choose_spec))
    · exact (mul_zero _).trans_le (Law.pr_nonneg ..)
  have rejects (ω) : (samples A (tossedExample d ω)).ex φ ≤ 1 / 2 ^ (k + p + 2) := by
    classical
    rw [(samples A _).ex_comm]
    refine Law.ex_le_const _ fun γ => le_trans ?_ ((Law.pr_exists_le_card_mul_const _ (sound ω γ)).trans ?_)
    · rw [(samples A _).pr_eq]
      refine Law.ex_mono _ fun e => ?_
      split_ifs with h
      · exact Law.pr_le_one ..
      · have none (j) : solves j (system γ e) = 0 := F2.ne_one_iff.1 fun one => h ⟨j, solves_eq_one.1 one⟩
        exact (pr_never _ fun r => by simp [weightedCount, none]).le
    · have few : Fintype.card (Fin k → D) ≤ 2 ^ (ρ * k) := by simpa [pow_mul] using Nat.pow_le_pow_left hD k
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (by positivity)).trans (le_of_eq ?_)
      rw [pow_add _ (ρ * k)]
      push_cast
      field_simp
  have fooled := (abs_le.1 (mean_advantage_le d test hA)).2.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two level))
  have lower := (unif d.Ω).ex_mono accepts
  rw [Law.ex_const_mul] at lower
  replace lower := (mul_le_mul_of_nonneg_left complete (by positivity)).trans lower
  have quarter : (1 / 2 ^ k * (1 / 2 ^ p) : ℝ) = 4 * (1 / 2 ^ (k + p + 2)) := by rw [pow_add, pow_add]; field_simp; norm_num
  unfold advantage at fooled
  rw [Law.ex_sub] at fooled
  linarith [(unif d.Ω).ex_le_const rejects, show (0 : ℝ) < 1 / 2 ^ (k + p + 2) by positivity]

end LearningDnf.Equations

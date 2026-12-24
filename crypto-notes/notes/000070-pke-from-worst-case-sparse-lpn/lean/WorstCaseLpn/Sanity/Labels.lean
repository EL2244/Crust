import WorstCaseLpn.Definitions.Labels
import Shared.Complexity.Circuit.Boolean
import Shared.Cryptography.Spaces
import Shared.Probability.Concentration.CountingEvents
import Shared.Probability.Part

/-! # Long labels determine the key

So the conclusions of Theorem 5.4 and Proposition 8.1 are about the cost alone: a large circuit finds the key. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

open ThreeXors.Paper (Description hintInstance) in
/-- The hint problem is not hard for free. Pick a bit `b`, and answer `b` if some key that starts with `b` computes the label
for it. An inactive label passes this test with probability at most 1/2. -/
theorem hint_fails (y : ℕ) : ∃ L, ¬HintIsHard y L := by
  classical
  let G := Description (2 ^ y) ((2 ^ y) ^ 3) (2 ^ y * 2 ^ y)
  let Fits (g : G) (b : F2) (label : Str (2 ^ y)) : Prop :=
    ∃ c ∈ ({c | c 0 = b} : Finset (Str (2 ^ y))), label = fun j => g.run c (finProdFinEquiv (0, j))
  let guess (b : F2) (q : G × (Fin (2 ^ y) → F2 → Str (2 ^ y))) : F2 := if Fits q.1 b (q.2 0 b) then b else b + 1
  obtain ⟨S, small⟩ : ∃ S, ∀ b, HasCirc (guess b) S := ⟨_, fun b => .table _⟩
  refine ⟨S + 2, fun hard => hard ⟨fun q => law (guess · q), ⟨1, guess, fun b => (small b).mono ?_, fun _ => rfl⟩, fun g c => ?_⟩⟩
  · exact (Nat.le_add_right S 2).trans Nat.lt_two_pow_self.le
  have right (z) : guess (c 0) (hintInstance g c z) = c 0 := ite_eq_left ⟨c, by simp, by simp [hintInstance]⟩
  have half : (#{c' : Str (2 ^ y) | c' 0 = c 0 + 1} : ℝ) * (1 / Fintype.card (Str (2 ^ y))) = 1 / 2 := by
    rw [mul_one_div, ← pr_unif, pr_unif_comp (law_apply (K := fun _ => F2) (0 : Fin (2 ^ y))) (· = c 0 + 1), pr_unif_eq]
    simp
  have label : (law fun z : Fin (2 ^ y) → F2 → Str (2 ^ y) => z 0 (c 0 + 1)) = unif _ :=
    (law_comp (law_apply (K := fun _ => F2 → Str (2 ^ y)) (0 : Fin (2 ^ y))) fun w => w (c 0 + 1)).trans (law_apply _)
  have fooled : ((unif (Fin (2 ^ y) → F2 → Str (2 ^ y))).pr fun z => Fits g (c 0 + 1) (z 0 (c 0 + 1))) ≤ 1 / 2 := by
    rw [pr_unif_comp label (Fits g (c 0 + 1))]
    exact (Law.pr_exists_mem_le_card_mul _ _ fun _ _ => (pr_unif_eq _).le).trans_eq half
  have wrong : 1 / 2 ≤ (unif (Fin (2 ^ y) → F2 → Str (2 ^ y))).pr fun z => guess (c 0 + 1) (hintInstance g c z) = c 0 := by
    refine le_trans (by rw [Law.pr_not]; linarith) (Law.pr_mono _ (E := fun z => ¬Fits g (c 0 + 1) (z 0 (c 0 + 1))) fun z no => ?_)
    have shown : (hintInstance g c z).2 0 (c 0 + 1) = z 0 (c 0 + 1) := by simp [hintInstance]
    simp only [guess, shown]
    exact (ite_eq_right no).trans (LinearBits.add_add_cancel_right _ _)
  have quarter : (1 : ℝ) / 2 ^ (S + 2) ≤ 1 / 2 ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have split : ((law (hintInstance g c)).bind fun q => law (guess · q)).pr (· = c 0) =
      (unif F2).ex fun b => (unif _).pr fun z => guess b (hintInstance g c z) = c 0 := Law.ex_comm _ _ _
  have sure : ((unif (Fin (2 ^ y) → F2 → Str (2 ^ y))).pr fun z => guess (c 0) (hintInstance g c z) = c 0) = 1 := by simp [right]
  refine le_of_le_of_eq ?_ split.symm
  rw [ex_unif_F2]
  rcases F2.eq_zero_or_one (c 0) with bit | bit <;> rw [bit] at sure wrong ⊢
  · rw [zero_add] at wrong
    linarith
  · rw [show (1 + 1 : F2) = 0 from rfl] at wrong
    linarith

/-- Nor is a planted distribution, once a label has a few more bits than the logarithm of the key's length. Then the key is probably
the only one that computes its labels. -/
theorem planted_fails {n l : ℕ} (long : 8 * n ≤ 2 ^ l) (T : ℕ) : ∃ S, ¬HardPlanted n l T S := by
  classical
  let size (r : ℕ) := Fintype.card (Str r × (Fin n → F2 → Str l)) * (len (Str r × (Fin n → F2 → Str l)) + 2 * len (Str n))
  refine ⟨∑ r ∈ range (T + 1), size r, fun ⟨r, short, φ, draw, _, hard⟩ => ?_⟩
  let Fits (q : Str r × (Fin n → F2 → Str l)) (c : Str n) : Prop := ∀ v, q.2 v (c v) = φ (q.1, c) v
  let search (q : Str r × (Fin n → F2 → Str l)) : Str n := if h : ∃ c, Fits q c then h.choose else 0
  have bound := hard search ((HasCirc.table search).mono
    (single_le_sum (f := size) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le short))))
  have finds (ρ : Str r) (c : Str n) : 6 / 7 ≤ (unif (Fin n → Str l)).pr fun z => search (ρ, labels c (φ (ρ, c)) z) = c := by
    let p : ℝ := 1 / 2 ^ l
    have other (c' : Str n) : ((unif (Fin n → Str l)).pr fun z => Fits (ρ, labels c (φ (ρ, c)) z) c') ≤
        ∏ v, if c' v = c v then 1 else p := by
      refine (Law.pr_mono _ (E' := fun z => ∀ v ∈ ({v | ¬c' v = c v} : Finset (Fin n)), z v = φ (ρ, c') v)
        fun z fits v differs => ?_).trans_eq ?_
      · simpa [labels, (mem_filter.1 differs).2] using fits v
      · rw [pr_unif_forall_mem fun v y => y = φ (ρ, c') v, prod_ite, prod_const_one, one_mul]
        exact prod_congr rfl fun v _ => (pr_unif_eq _).trans (by simp [p])
    have total : ∑ c' : Str n, ∏ v, (if c' v = c v then 1 else p) = (1 + p) ^ n := by
      have one (b : F2) : ∑ b' : F2, (if b' = b then 1 else p) = 1 + p := by
        rw [show (univ : Finset F2) = {b, b + 1} by revert b; decide, sum_pair (by simp)]
        simp
      rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun v b => if b = c v then 1 else p]
      simp only [one, prod_const, card_fin]
    have rare : n * p ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (by omega : n * 8 ≤ 1 * 2 ^ l)
    have power : (1 + p) ^ n ≤ 8 / 7 :=
      calc _ ≤ Real.exp p ^ n := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p]) n
        _ ≤ Real.exp (1 / 8) := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 rare
        _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
    have ambiguous := ((unif (Fin n → Str l)).pr_exists_mem_le (univ.erase c) _).trans (sum_le_sum fun c' _ => other c')
    rw [sum_erase_eq_sub (mem_univ c), total] at ambiguous
    simp only [ite_true, prod_const_one] at ambiguous
    refine le_trans (by rw [Law.pr_not]; linarith) (Law.pr_mono _
      (E := fun z => ¬∃ c' ∈ univ.erase c, Fits (ρ, labels c (φ (ρ, c)) z) c') fun z unique => ?_)
    have some : ∃ c', Fits (ρ, labels c (φ (ρ, c)) z) c' := ⟨c, fun v => ite_eq_left rfl⟩
    by_contra wrong
    exact unique ⟨_, mem_erase.2 ⟨wrong, mem_univ _⟩, by simpa only [search, dite_eq_left some] using some.choose_spec⟩
  have found : 6 / 7 ≤ (planted φ draw).pr fun q => search q.1 = q.2 := draw.const_le_ex fun q => finds q.1 q.2
  linarith

/-- Empty labels hide a uniform key from every circuit. -/
theorem planted_without_labels (S : ℕ) : HardPlanted 1 0 0 S := by
  refine ⟨0, le_rfl, fun _ => 0, (unif (Str 1)).map (0, ·), (IsProj.const 0).hasCirc, fun A _ => ?_⟩
  have blind (c : Str 1) : ((unif (Fin 1 → Str 0)).pr fun z => A (0, labels c 0 z) = c) = (Law.pure c).pr (· = A 0) := by
    simp only [Subsingleton.elim (_ : Str 0 × (Fin 1 → F2 → Str 0)) 0, eq_comm (a := A 0)]
    exact Law.ex_const _ _
  refine le_of_eq_of_le ((unif (Str 1)).ex_congr blind) ((pr_unif_eq (A 0)).trans_le ?_)
  norm_num

end WorstCaseLpn

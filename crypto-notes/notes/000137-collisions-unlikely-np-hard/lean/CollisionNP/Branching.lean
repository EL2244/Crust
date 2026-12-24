import CollisionNP.Tickets
import Shared.Probability.Concentration.Chebyshev

/-!
# The tree of surviving runs does not die out too often

This is the second-moment argument of Lemma 8.3. Each level of a tree has its own lottery, which is applied to the whole path
from the root, so two paths fare independently after they part. If every node has at most one surviving child on average, and
`W` accepting paths of length `d` survive on average, then one of them survives with probability at least `W / (d + 1)`.
-/

noncomputable section

namespace CollisionNP

open Finset

section
variable {G : Type} (H : Law G) {d : ℕ}

/-- The first lottery is independent of the later ones. -/
theorem ex_head_mul_tail (φ : G → ℝ) (ψ : (Fin d → G) → ℝ) :
    ((H.iid (Fin (d + 1))).ex fun g => φ (g 0) * ψ (Fin.tail g)) = H.ex φ * (H.iid (Fin d)).ex ψ := by
  rw [Law.iid, Law.pi_finCons]
  simp only [Law.ex_bind, Law.ex_map, Fin.cons_zero, Fin.tail_cons, Law.ex_const_mul, Law.ex_mul_const]

theorem ex_ite_head_tail (E : G → Prop) [DecidablePred E] (ψ : (Fin d → G) → ℝ) :
    ((H.iid (Fin (d + 1))).ex fun g => if E (g 0) then ψ (Fin.tail g) else 0) = H.pr E * (H.iid (Fin d)).ex ψ := by
  rw [H.pr_eq, ← ex_head_mul_tail]
  exact Law.ex_congr _ fun g => by split_ifs <;> simp

theorem pr_head_and_tail (E : G → Prop) (F : (Fin d → G) → Prop) :
    ((H.iid (Fin (d + 1))).pr fun g => E (g 0) ∧ F (Fin.tail g)) = H.pr E * (H.iid (Fin d)).pr F := by
  classical
  rw [Law.pr_eq _ F, ← ex_ite_head_tail, Law.pr_eq]
  exact Law.ex_congr _ fun g => by by_cases h : E (g 0) <;> simp [h]

end

/-- A tree whose nodes carry states. The children of a node are reached by distinct tokens of total weight at most 1. -/
structure Branching (σ T : Type) where
  children : σ → Finset (T × σ)
  weight : σ → T → ℝ
  weight_nonneg : ∀ s a, 0 ≤ weight s a
  distinct : ∀ s, Set.InjOn Prod.fst (children s : Set (T × σ))
  thin : ∀ s, ∑ x ∈ children s, weight s x.1 ≤ 1

namespace Branching

variable {σ T : Type} (B : Branching σ T) (accept : σ → Prop) (H : Law (List T → ℚ))

open Classical in
/-- The number of accepting paths of length `d` that survive the lotteries `g`, below the node that has the state `s` and was
reached by the tokens `path`. This is the paper's `X`. -/
def survivors : (d : ℕ) → (path : List T) → (s : σ) → (g : Fin d → List T → ℚ) → ℝ
  | 0, _, s, _ => if accept s then 1 else 0
  | d + 1, path, s, g => ∑ x ∈ B.children s,
    if g 0 (path ++ [x.1]) ≤ B.weight s x.1 then survivors d (path ++ [x.1]) x.2 (Fin.tail g) else 0

/-- The mean number of survivors, the paper's `W`. -/
def mean (d : ℕ) (path : List T) (s : σ) : ℝ := (H.iid (Fin d)).ex (B.survivors accept d path s)

theorem mean_succ (d : ℕ) (path : List T) (s : σ) : B.mean accept H (d + 1) path s = ∑ x ∈ B.children s,
    (H.pr fun g => g (path ++ [x.1]) ≤ B.weight s x.1) * B.mean accept H d (path ++ [x.1]) x.2 :=
  (Law.ex_sum ..).trans (sum_congr rfl fun x _ => ex_ite_head_tail H (fun g => g (path ++ [x.1]) ≤ B.weight s x.1) _)

theorem ex_mul_succ (d : ℕ) (path path' : List T) (s s' : σ) :
    ((H.iid (Fin (d + 1))).ex fun g => B.survivors accept (d + 1) path s g * B.survivors accept (d + 1) path' s' g) =
      ∑ x ∈ B.children s, ∑ y ∈ B.children s',
        (H.pr fun g => g (path ++ [x.1]) ≤ B.weight s x.1 ∧ g (path' ++ [y.1]) ≤ B.weight s' y.1) * (H.iid (Fin d)).ex
          fun g => B.survivors accept d (path ++ [x.1]) x.2 g * B.survivors accept d (path' ++ [y.1]) y.2 g := by
  simp only [survivors, sum_mul_sum, Law.ex_sum, ← ex_ite_head_tail]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => Law.ex_congr _ fun g => ?_
  by_cases h : g 0 (path ++ [x.1]) ≤ B.weight s x.1 <;> simp [h]

theorem mean_nonneg (d : ℕ) (path : List T) (s : σ) : 0 ≤ B.mean accept H d path s := by
  induction d generalizing path s with
  | zero => exact Law.ex_nonneg _ _ fun _ => by unfold survivors; split_ifs <;> norm_num
  | succ d ih =>
    rw [mean_succ]
    exact sum_nonneg fun x _ => mul_nonneg (H.pr_nonneg _) (ih ..)

variable {H} {N : ℕ} {δ : ℝ} (lottery : IsLottery H {path | path.length ≤ N} δ)
include lottery

theorem mean_le_one (d : ℕ) (path : List T) (s : σ) : B.mean accept H d path s ≤ 1 := by
  induction d generalizing path s with
  | zero => exact Law.ex_le_const _ fun _ => by unfold survivors; split_ifs <;> norm_num
  | succ d ih =>
    rw [mean_succ]
    exact (sum_le_sum fun x _ => (mul_le_of_le_one_right (H.pr_nonneg _) (ih ..)).trans
      (lottery.pr_le _ _ (B.weight_nonneg ..))).trans (B.thin s)

/-- Two paths that have parted fare independently. -/
theorem ex_mul_of_ne {d : ℕ} {path path' : List T} (ne : path ≠ path') (le : path.length + d ≤ N)
    (le' : path'.length + d ≤ N) (s s' : σ) :
    ((H.iid (Fin d)).ex fun g => B.survivors accept d path s g * B.survivors accept d path' s' g) =
      B.mean accept H d path s * B.mean accept H d path' s' := by
  induction d generalizing path path' s s' with
  | zero => exact (Law.ex_const ..).trans (congrArg₂ _ (Law.ex_const ..).symm (Law.ex_const ..).symm)
  | succ d ih =>
    rw [ex_mul_succ, mean_succ, mean_succ, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have parted : path ++ [x.1] ≠ path' ++ [y.1] := fun h => ne (List.append_inj' h rfl).1
    rw [lottery.indep _ (by simp; omega) _ (by simp; omega) parted, ih parted (by simp; omega) (by simp; omega)]
    ring

/-- The second moment: two paths can part at `d + 1` places, and each place contributes at most the mean. -/
theorem ex_mul_self_le {d : ℕ} {path : List T} (le : path.length + d ≤ N) (s : σ) :
    ((H.iid (Fin d)).ex fun g => B.survivors accept d path s g * B.survivors accept d path s g) ≤
      (d + 1) * B.mean accept H d path s := by
  classical
  induction d generalizing path s with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    exact Law.ex_mono _ fun _ => by unfold survivors; split_ifs <;> norm_num
  | succ d ih =>
    let m (x : T × σ) := (H.pr fun g => g (path ++ [x.1]) ≤ B.weight s x.1) * B.mean accept H d (path ++ [x.1]) x.2
    have total : ∑ x ∈ B.children s, m x = B.mean accept H (d + 1) path s := (B.mean_succ ..).symm
    calc
      _ ≤ ∑ x ∈ B.children s, ∑ y ∈ B.children s, ((if x = y then (d + 1) * m x else 0) + m x * m y) := by
        rw [ex_mul_succ]
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        split_ifs with same
        · subst same
          simp only [and_self]
          refine le_trans ?_ (le_add_of_nonneg_right (mul_self_nonneg _))
          exact (mul_le_mul_of_nonneg_left (ih (by simp; omega) _) (H.pr_nonneg _)).trans_eq (mul_left_comm ..)
        · have parted : path ++ [x.1] ≠ path ++ [y.1] := fun h => same (B.distinct s hx hy (by simpa using h))
          rw [lottery.indep _ (by simp; omega) _ (by simp; omega) parted,
            B.ex_mul_of_ne accept lottery parted (by simp; omega) (by simp; omega), zero_add]
          exact (mul_mul_mul_comm ..).le
      _ = (d + 1) * ∑ x ∈ B.children s, m x + (∑ x ∈ B.children s, m x) * ∑ x ∈ B.children s, m x := by
        rw [sum_mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x hx => by rw [sum_add_distrib, sum_ite_eq, ite_eq_left hx]
      _ ≤ _ := by
        rw [total]
        push_cast
        linarith [mul_le_of_le_one_right (B.mean_nonneg accept H (d + 1) path s)
          (B.mean_le_one accept lottery (d + 1) path s)]

/-- Some accepting path survives with probability at least `W / (d + 1)`. -/
theorem mean_div_le_pr (s : σ) :
    B.mean accept H N [] s / (N + 1) ≤ (H.iid (Fin N)).pr (B.survivors accept N [] s · ≠ 0) := by
  have cauchy := (H.iid (Fin N)).ex_ite_sq_le (B.survivors accept N [] s) (B.survivors accept N [] s · ≠ 0)
  rw [Law.ex_congr _ (ψ := B.survivors accept N [] s) fun g => by split_ifs <;> simp_all] at cauchy
  simp only [sq] at cauchy
  have second := mul_le_mul_of_nonneg_left (B.ex_mul_self_le accept lottery (d := N) (path := []) (by simp) s)
    ((H.iid (Fin N)).pr_nonneg (B.survivors accept N [] s · ≠ 0))
  rcases (B.mean_nonneg accept H N [] s).eq_or_lt with zero | pos
  · rw [← zero, zero_div]
    exact Law.pr_nonneg ..
  · rw [div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (cauchy.trans (second.trans_eq (mul_assoc ..).symm)) pos

end Branching

end CollisionNP

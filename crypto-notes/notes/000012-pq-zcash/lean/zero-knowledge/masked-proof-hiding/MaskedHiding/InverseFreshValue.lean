import MaskedHiding.QueryClosure
import MaskedHiding.QuantumHiddenSets
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B X Y R : Type} [Fintype B] [Fintype X] [Fintype Y] [Nonempty Y]

def Wq (Q : Finset X) (Φ : (X → Y) → Vec B) (O : X → Y) : ℝ := ∑ z, if z ∈ Q then 0 else wt Φ O z
def Iq (Q : Finset X) (Φ : (X → Y) → Vec B) : ℝ := (unif (X → Y)).E (Wq Q Φ)
theorem wt0 (Θ : (X → Y) → Vec B) (O x) : 0 ≤ wt Θ O x := E_nonneg _ fun _ => sq_nonneg _
theorem Wq_mono {Q Q' : Finset X} (h : Q ⊆ Q') (Φ : (X → Y) → Vec B) (O) : Wq Q' Φ O ≤ Wq Q Φ O :=
  sum_le_sum fun z _ => by
    have := wt0 Φ O z
    split_ifs with a b b
    exacts [le_rfl, this, absurd (h b) a, le_rfl]
theorem Iq0 (Q : Finset X) (Φ : (X → Y) → Vec B) : 0 ≤ Iq Q Φ :=
  E_nonneg _ fun O => sum_nonneg fun z _ => by have := wt0 Φ O z; split_ifs <;> linarith
def Pot (α β κ : ℝ) (Q : Finset X) (Φ Ψ : (X → Y) → Vec B) : ℝ :=
  α * nn (fun O => Φ O - Ψ O) + β * (nn Φ + nn Ψ) + κ * (Iq Q Φ + Iq Q Ψ)
/-- a fresh value at a point outside S (res O) changes res with chance at most η -/
def Sens (res : (X → Y) → R) (S : R → Finset X) (η : ℝ) : Prop :=
  ∀ O z, z ∉ S (res O) → ((unif Y).Pr fun y => res (Function.update O z y) ≠ res O) ≤ η

theorem E_img (res : (X → Y) → R) (g : R → (X → Y) → ℝ) : ((unif (X → Y)).E fun O => g (res O) O)
    = ∑ r ∈ univ.image res, (unif (X → Y)).E fun O => if res O = r then g r O else 0 := by
  rw [← E_sum]; refine E_congr _ fun O => ?_
  rw [sum_ite_eq, if_pos (mem_image_of_mem _ (mem_univ _))]

theorem branchI {res : (X → Y) → R} {S η} (η0 : 0 ≤ η) (h : Sens res S η) (Q : Finset X) {ξ : ℝ}
    (hk : (univ.filter (· ∉ Q)).card * η ≤ ξ) (Θ : R → (X → Y) → Vec B) :
    ∑ r ∈ univ.image res, Iq (Q ∪ S r) (fun O => if res O = r then Θ r O else 0)
      ≤ ((unif (X → Y)).E fun O => Wq (Q ∪ S (res O)) (Θ (res O)) O)
        + 2 * ξ * nn fun O => Θ (res O) O := by
  have e : (∑ z : X, if z ∉ Q then 2 * (η * nn fun O => Θ (res O) O) else 0)
      ≤ 2 * ξ * (nn fun O => Θ (res O) O) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hk (nn_nonneg fun O => Θ (res O) O)]
  refine le_trans ?_ (add_le_add le_rfl e)
  unfold Iq Wq
  simp only [E_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases zq : z ∈ Q
  · simp [zq]
  rw [if_pos zq]
  let u : (X → Y) → (X → Y) → ℝ := fun O O' => if res O' ≠ res O ∧ z ∉ S (res O) then ‖Θ (res O) O‖ ^ 2 else 0
  have u0 : ∀ O O', 0 ≤ u O O' := fun O O' => by simp only [u]; split_ifs <;> positivity
  have hu : ((unif (X → Y)).E fun O => (unif Y).E fun y => u O (Function.update O z y))
      ≤ η * nn fun O => Θ (res O) O := by
    rw [nn, ← E_mul]
    refine E_mono _ fun O => ?_
    by_cases c : z ∈ S (res O)
    · simp only [u, c, not_true, and_false, if_false, E_const]; positivity
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h O z c) (sq_nonneg _))
      rw [Pr, ← E_mul']
      exact E_congr _ fun y => by simp [u, c]
  have sw := swap_upd z u
  have k : (∑ r ∈ univ.image res, (unif (X → Y)).E fun O => if z ∈ Q ∪ S r then 0 else
      wt (fun O => if res O = r then Θ r O else 0) O z) ≤ (unif (X → Y)).E fun O => (unif Y).E fun y =>
        ((if z ∈ Q ∪ S (res O) then 0 else ‖Θ (res O) O - Θ (res O) (Function.update O z y)‖ ^ 2)
          + u O (Function.update O z y)) + u (Function.update O z y) O := by
    rw [← E_sum]
    refine E_mono _ fun O => ?_
    have : ∀ r, (if z ∈ Q ∪ S r then 0 else wt (fun O => if res O = r then Θ r O else 0) O z)
        = (unif Y).E fun y => if z ∈ Q ∪ S r then 0 else ‖(if res O = r then Θ r O else 0)
          - if res (Function.update O z y) = r then Θ r (Function.update O z y) else 0‖ ^ 2 := fun r => by
      by_cases c : z ∈ Q ∪ S r
      · simp only [if_pos c, E_const]
      · simp only [if_neg c]; rfl
    simp only [this, ← E_sum]
    refine E_mono _ fun y => ?_
    generalize Function.update O z y = O'
    have t0 : (0 : ℝ) ≤ if z ∈ Q ∪ S (res O) then 0 else ‖Θ (res O) O - Θ (res O) O'‖ ^ 2 := by
      split_ifs <;> positivity
    refine (sum_le_sum (g := fun r => (if res O = r then (if z ∈ Q ∪ S (res O) then 0 else
      ‖Θ (res O) O - Θ (res O) O'‖ ^ 2) + u O O' else 0) + if res O' = r then u O' O else 0) fun r _ => ?_).trans ?_
    · have a := u0 O O'; have b := u0 O' O
      by_cases c : z ∈ Q ∪ S r
      · rw [if_pos c]; refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
      · have c' : z ∉ S r := fun m => c (mem_union_right _ m)
        rw [if_neg c]
        by_cases c1 : res O = r <;> by_cases c2 : res O' = r
        · subst c1; simp only [if_pos c2, if_true, if_neg c]; linarith
        · subst c1
          have : u O O' = ‖Θ (res O) O‖ ^ 2 := if_pos ⟨c2, c'⟩
          simp only [if_neg c2, if_true, sub_zero]; linarith
        · subst c2
          have : u O' O = ‖Θ (res O') O'‖ ^ 2 := if_pos ⟨c1, c'⟩
          simp only [if_neg c1, if_true, zero_sub, norm_neg]; linarith
        · simp [c1, c2]
    · rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_image_of_mem _ (mem_univ _)),
        if_pos (mem_image_of_mem _ (mem_univ _))]
  have e2 : ((unif (X → Y)).E fun O => (unif Y).E fun y => if z ∈ Q ∪ S (res O) then 0 else
      ‖Θ (res O) O - Θ (res O) (Function.update O z y)‖ ^ 2) = (unif (X → Y)).E fun O =>
      if z ∈ Q ∪ S (res O) then 0 else wt (Θ (res O)) O z := E_congr _ fun O => by
    split_ifs
    · simp
    · rfl
  simp only [E_add, e2] at k
  linarith

theorem branch2 {res : (X → Y) → R} {S η} (η0 : 0 ≤ η) (h : Sens res S η) (Q : Finset X) {ξ : ℝ}
    (hk : (univ.filter (· ∉ Q)).card * η ≤ ξ) (bad : R → Prop)
    (F0 F1 : R → (X → Y) → Vec B → ℝ) (z0 : ∀ r O, F0 r O 0 = 0) (z1 : ∀ r O, F1 r O 0 = 0)
    (hF : ∀ r O a b, F0 r O a - F1 r O b ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2) {α β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hb : ∀ O', ¬ bad (res O') → ∀ Φ Ψ, ((unif (X → Y)).E fun O => F0 (res O') O (Φ O))
      - ((unif (X → Y)).E fun O => F1 (res O') O (Ψ O)) ≤ Pot α β κ (Q ∪ S (res O')) Φ Ψ)
    (Φ : (X → Y) → Vec B) (Θ : R → (X → Y) → Vec B) :
    ((unif (X → Y)).E fun O => F0 (res O) O (Φ O)) - ((unif (X → Y)).E fun O => F1 (res O) O (Θ (res O) O))
      ≤ ((unif (X → Y)).E fun O => if bad (res O) then ‖Φ O‖ ^ 2 + ‖Θ (res O) O‖ ^ 2
          else α * ‖Φ O - Θ (res O) O‖ ^ 2)
        + (β + κ * (2 * ξ)) * (nn Φ + nn fun O => Θ (res O) O)
        + κ * (Iq Q Φ + (unif (X → Y)).E fun O => Wq (Q ∪ S (res O)) (Θ (res O)) O) := by
  have a := branchI η0 h Q hk fun _ => Φ
  have b := branchI η0 h Q hk Θ
  have a' : ((unif (X → Y)).E fun O => Wq (Q ∪ S (res O)) Φ O) ≤ Iq Q Φ :=
    E_mono _ fun O => Wq_mono subset_union_left _ _
  have k : ((unif (X → Y)).E fun O => F0 (res O) O (Φ O) - F1 (res O) O (Θ (res O) O))
      ≤ ((unif (X → Y)).E fun O => (if bad (res O) then ‖Φ O‖ ^ 2 + ‖Θ (res O) O‖ ^ 2
          else α * ‖Φ O - Θ (res O) O‖ ^ 2) + β * (‖Φ O‖ ^ 2 + ‖Θ (res O) O‖ ^ 2))
        + κ * (∑ r ∈ univ.image res, Iq (Q ∪ S r) (fun O => if res O = r then Φ O else 0)
          + ∑ r ∈ univ.image res, Iq (Q ∪ S r) fun O => if res O = r then Θ r O else 0) := by
    rw [E_img res fun r O => F0 r O (Φ O) - F1 r O (Θ r O), E_img res fun r O =>
      (if bad r then ‖Φ O‖ ^ 2 + ‖Θ r O‖ ^ 2 else α * ‖Φ O - Θ r O‖ ^ 2) + β * (‖Φ O‖ ^ 2 + ‖Θ r O‖ ^ 2),
      ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨O', -, rfl⟩ := mem_image.mp hr
    by_cases c : bad (res O')
    · refine le_add_of_le_of_nonneg (E_mono _ fun O => ?_) (mul_nonneg hκ (add_nonneg (Iq0 _ _) (Iq0 _ _)))
      simp only [if_pos c]
      split_ifs
      · exact le_add_of_le_of_nonneg (hF _ _ _ _) (by positivity)
      · exact le_rfl
    · have := hb O' c (fun O => if res O = res O' then Φ O else 0) fun O => if res O = res O' then Θ (res O') O else 0
      simp only [Pot, nn, ← E_mul, ← E_add, ← E_sub] at this
      refine le_trans (le_of_eq (E_congr _ fun O => ?_)) (this.trans (le_of_eq ?_))
      · split_ifs <;> simp [z0, z1]
      · congr 1; exact E_congr _ fun O => by simp only [if_neg c]; split_ifs <;> simp
  simp only [E_sub, E_add, E_mul] at k
  have := mul_le_mul_of_nonneg_left (add_le_add (a.trans (add_le_add a' le_rfl)) b) hκ
  unfold nn at *
  linarith

theorem up_step {x : (X → Y) → Option X} (h : ∀ O y, x (up x O y) = x O) (Φ Ψ : (X → Y) → Vec B) :
    ((unif (X → Y)).E fun O => (unif Y).E fun y => ‖Φ O - Ψ (up x O y)‖ ^ 2) ≤ nn (fun O => Φ O - Ψ O)
      + (unif (X → Y)).E fun O => (x O).elim 0 fun z => (wt Φ O z + wt Ψ O z) / 2 := by
  have s1 := swap_up h fun O O1 => ‖Φ O - Ψ O1‖ ^ 2
  have s2 := swap_up h fun O _ => ‖Φ O - Ψ O‖ ^ 2
  have c := (unif (X → Y)).E_mono fun O => (unif Y).E_mono fun y => quad (Φ O) (Φ (up x O y)) (Ψ O) (Ψ (up x O y))
  have w2 : ((unif (X → Y)).E fun O => (x O).elim 0 fun z => (wt Φ O z + wt Ψ O z) / 2)
      = (((unif (X → Y)).E fun O => (unif Y).E fun y => ‖Φ O - Φ (up x O y)‖ ^ 2)
        + (unif (X → Y)).E fun O => (unif Y).E fun y => ‖Ψ O - Ψ (up x O y)‖ ^ 2) / 2 := by
    rw [← E_add, ← E_div]; exact E_congr _ fun O => by unfold up wt; cases x O <;> simp
  simp only [E_add, E_const] at s2 c
  rw [w2]; unfold nn; linarith

theorem istep {res : (X → Y) → R} {S} (h : Sens res S 0) (px : R → Option X)
    (h1 : ∀ O y, px (res (up (fun O => px (res O)) O y)) = px (res O))
    (h2 : ∀ O x, px (res O) = some x → x ∈ S (res O)) (Q : Finset X)
    (F0 F1 : R → (X → Y) → Vec B → ℝ) (z0 : ∀ r O, F0 r O 0 = 0) (z1 : ∀ r O, F1 r O 0 = 0)
    (hF : ∀ r O a b, F0 r O a - F1 r O b ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2) {α β κ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hb : ∀ O' Φ Ψ, ((unif (X → Y)).E fun O => F0 (res O') O (Φ O))
      - ((unif (X → Y)).E fun O => F1 (res O') O (Ψ O)) ≤ Pot α β κ (Q ∪ S (res O')) Φ Ψ)
    (Φ Ψ : (X → Y) → Vec B) :
    ((unif (X → Y)).E fun O => F0 (res O) O (Φ O)) - ((unif (X → Y)).E fun O => (unif Y).E fun y =>
        F1 (res (up (fun O => px (res O)) O y)) (up (fun O => px (res O)) O y) (Ψ O))
      ≤ Pot α β κ Q Φ Ψ + (unif (X → Y)).E fun O => (px (res O)).elim 0 fun z =>
        if z ∈ Q then ‖Φ O‖ ^ 2 + ‖Ψ O‖ ^ 2 else α * ((wt Φ O z + wt Ψ O z) / 2) := by
  set x := fun O => px (res O) with hx
  rw [swap_up h1 fun O O1 => F1 (res O1) O1 (Ψ O), E_comm (unif (X → Y)) (unif Y)]
  have a := (unif Y).E_mono fun y => branch2 le_rfl h Q (ξ := 0) (by simp) (fun r => ∃ z ∈ Q, px r = some z) F0 F1 z0 z1 hF hβ hκ
    (α := α) (fun O' _ => hb O') Φ fun r O => Ψ ((px r).elim O fun z => Function.update O z y)
  simp only [E_add, E_sub, E_mul, E_const, mul_zero, add_zero] at a
  refine a.trans ?_
  have n1 : ((unif Y).E fun y => nn fun O => Ψ (up x O y)) = nn Ψ := by
    unfold nn; rw [← E_comm, swap_up h1 fun _ O => ‖Ψ O‖ ^ 2]; simp
  have n2 : ((unif Y).E fun y => (unif (X → Y)).E fun O => Wq (Q ∪ S (res O))
      (fun O' => Ψ ((px (res O)).elim O' fun z => Function.update O' z y)) O) ≤ Iq Q Ψ := by
    have s := swap_up (x := x) h1 fun _ O => Wq Q Ψ O
    rw [E_comm]
    simp only [E_const] at s
    refine le_trans (E_mono _ fun O => E_mono _ fun y => ?_) s.le
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) (Wq_mono (subset_union_left (s₂ := S (res O))) _ _)
    split_ifs with c
    · rfl
    · have := h2 O
      simp only [wt, up, hx]
      rcases e : px (res O) with _ | w
      · rfl
      · have ne : z ≠ w := fun k => c (mem_union_right _ (k ▸ this w e))
        simp only [Option.elim_some, Function.update_comm ne]
  let x' : (X → Y) → Option X := fun O => if ∃ z ∈ Q, x O = some z then none else x O
  have u' : ∀ O y, up x' O y = if ∃ z ∈ Q, x O = some z then O else up x O y := fun O y => by
    simp only [up, x']; split_ifs <;> rfl
  have h1' : ∀ O y, x (up x O y) = x O := h1
  have n3 := mul_le_mul_of_nonneg_left (up_step (x := x') (fun O y => by
    rw [u']; split_ifs
    · rfl
    · simp only [x', h1']) Φ Ψ) hα
  have s3 := swap_up (x := x) h1 fun O O1 => if ∃ z ∈ Q, x O = some z then ‖Ψ O1‖ ^ 2 else 0
  simp only [h1', E_const] at s3
  have n4 : ((unif Y).E fun y => (unif (X → Y)).E fun O => if ∃ z ∈ Q, x O = some z then
      ‖Φ O‖ ^ 2 + ‖Ψ (up x O y)‖ ^ 2 else α * ‖Φ O - Ψ (up x O y)‖ ^ 2)
      ≤ (unif (X → Y)).E fun O => (unif Y).E fun y => ((if ∃ z ∈ Q, x O = some z then ‖Φ O‖ ^ 2 else 0)
        + if ∃ z ∈ Q, x O = some z then ‖Ψ (up x O y)‖ ^ 2 else 0) + α * ‖Φ O - Ψ (up x' O y)‖ ^ 2 := by
    rw [E_comm]
    refine E_mono _ fun O => E_mono _ fun y => ?_
    rw [u']; split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · simp
  have n5 : ((unif (X → Y)).E fun O => (x O).elim 0 fun z =>
        if z ∈ Q then ‖Φ O‖ ^ 2 + ‖Ψ O‖ ^ 2 else α * ((wt Φ O z + wt Ψ O z) / 2))
      = (unif (X → Y)).E fun O => ((if ∃ z ∈ Q, x O = some z then ‖Φ O‖ ^ 2 else 0)
        + if ∃ z ∈ Q, x O = some z then ‖Ψ O‖ ^ 2 else 0)
        + α * (x' O).elim 0 fun z => (wt Φ O z + wt Ψ O z) / 2 := E_congr _ fun O => by
    simp only [x']
    rcases x O with _ | w
    · simp
    · by_cases c : w ∈ Q <;> simp [c]
  simp only [E_add, E_mul, E_const] at n4 n5
  have n2' := mul_le_mul_of_nonneg_left n2 hκ
  have n1' : ((unif Y).E fun y => nn fun O => Ψ ((px (res O)).elim O fun z => Function.update O z y)) = nn Ψ := n1
  have n4' : ((unif Y).E fun y => (unif (X → Y)).E fun O => if ∃ z ∈ Q, px (res O) = some z then
      ‖Φ O‖ ^ 2 + ‖Ψ ((px (res O)).elim O fun z => Function.update O z y)‖ ^ 2
      else α * ‖Φ O - Ψ ((px (res O)).elim O fun z => Function.update O z y)‖ ^ 2) ≤ _ := n4
  rw [n1', show ((unif (X → Y)).E fun O => (px (res O)).elim 0 fun z =>
        if z ∈ Q then ‖Φ O‖ ^ 2 + ‖Ψ O‖ ^ 2 else α * ((wt Φ O z + wt Ψ O z) / 2)) = _ from n5]
  unfold Pot
  refine le_trans (add_le_add (add_le_add (le_trans (le_of_eq (by congr!)) n4') le_rfl) le_rfl) ?_
  linarith
end MaskedHiding

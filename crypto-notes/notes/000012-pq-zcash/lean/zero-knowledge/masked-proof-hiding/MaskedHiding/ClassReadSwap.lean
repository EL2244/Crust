import MaskedHiding.FreshLinePatch
import MaskedHiding.ResamplingCost
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B X Y Sn R : Type} [Fintype B] [Fintype X] [Fintype Y] [Nonempty Y]

def pc (cls : X → Sn) (j : Sn) (g O : X → Y) : X → Y := fun z => if cls z = j then O z else g z
def Dg (cls : X → Sn) (c : ℕ) (Φ : (X → Y) → Vec B) : Prop :=
  ∀ j g, (fun O => Φ (pc cls j g O)) ∈ Deg (c + 1)
/-- res reads at most one point of each class -/
def One (cls : X → Sn) (res : (X → Y) → R) : Prop := ∀ j g, ∃ S : Finset X, S.card ≤ 1 ∧
  ∀ O O', (∀ x ∈ S, O x = O' x) → res (pc cls j g O) = res (pc cls j g O')

theorem deg_sel {S : Finset X} {res : (X → Y) → R} (h : ∀ O O', (∀ x ∈ S, O x = O' x) → res O = res O')
    {c : ℕ} (Ψ : R → (X → Y) → Vec B) (hΨ : ∀ r, Ψ r ∈ Deg c) : (fun O => Ψ (res O) O) ∈ Deg (c + S.card) := by
  have e : (fun O => Ψ (res O) O) = ∑ r ∈ univ.image res, fun O => if res O = r then Ψ r O else 0 := by
    funext O; simp only [Finset.sum_apply]
    rw [sum_ite_eq, if_pos (mem_image_of_mem _ (mem_univ _))]
  rw [e]
  refine Submodule.sum_mem _ fun r _ => ?_
  have := Deg.pw (D := Deg (c + S.card)) (fun O => if res O = r then LinearMap.id else 0) id
    (fun S' Φ hS hJ => Submodule.subset_span ⟨S' ∪ S, by have := card_union_le S' S; omega,
      fun O O' k => by
        simp only [id, h O O' fun x hx => k x (mem_union_right _ hx),
          hJ O O' fun z hz => k z (mem_union_left _ hz)]⟩) _ (hΨ r)
  convert this using 2
  split_ifs <;> simp

variable {cls : X → Sn}
theorem Dg.sel {res : (X → Y) → R} (h : One cls res) {c : ℕ} (Ψ : R → (X → Y) → Vec B)
    (hΨ : ∀ r, Dg cls c (Ψ r)) : Dg cls (c + 1) fun O => Ψ (res O) O := fun j g => by
  obtain ⟨S, hS, h⟩ := h j g
  exact Deg.mono (by omega) (deg_sel h (fun r O => Ψ r (pc cls j g O)) fun r => hΨ r j g)
theorem Dg.zero (c : ℕ) : Dg cls c fun _ : X → Y => (0 : Vec B) := fun _ _ => Submodule.zero_mem _
theorem Dg.ite {c : ℕ} {Φ : (X → Y) → Vec B} (h : Dg cls c Φ) (p : Prop) [Decidable p] :
    Dg cls c fun O => if p then Φ O else 0 := by
  split_ifs
  · exact h
  · exact Dg.zero c
theorem Dg.upd {c : ℕ} {Φ : (X → Y) → Vec B} (h : Dg cls c Φ) (o : Option X) (y : Y) :
    Dg cls c fun O => Φ (o.elim O fun x => Function.update O x y) := by
  rcases o with _ | x
  · exact h
  intro j g
  by_cases e : cls x = j
  · convert deg_upd x y _ (h j g) using 3
    funext z; by_cases k : z = x
    · subst k; simp [pc, e]
    · simp [pc, k]
  · convert h j (Function.update g x y) using 3
    funext z; by_cases k : z = x
    · subst k; simp [pc, e]
    · simp [pc, k]

theorem E_pc (j : Sn) (F : (X → Y) → ℝ) :
    (unif (X → Y)).E F = (unif (X → Y)).E fun g => (unif (X → Y)).E fun O => F (pc cls j g O) := by
  have := resample (fun _ : X => unif Y) (fun z => cls z = j) F
  rw [pi_unif] at this
  rw [this, E_comm]; rfl

theorem Dg.infl {c : ℕ} {Φ : (X → Y) → Vec B} (h : Dg cls c Φ) (j : Sn) :
    ∑ x, (if cls x = j then infl x Φ else 0) ≤ 2 * c * nn Φ := by
  have a := (unif (X → Y)).E_mono fun g => infl_sum c _ (h j g)
  rw [E_mul, E_sum] at a
  refine le_trans (sum_le_sum fun x _ => ?_) (a.trans (le_of_eq ?_))
  · split_ifs with e
    · unfold MaskedHiding.infl
      rw [E_pc (cls := cls) j]
      refine le_of_eq (E_congr _ fun g => E_congr _ fun O => E_congr _ fun y => ?_)
      have : Function.update (pc cls j g O) x y = pc cls j g (Function.update O x y) := by
        funext z; by_cases k : z = x
        · subst k; simp [pc, e]
        · simp [pc, k]
      simp only [this]
    · exact E_nonneg _ fun g => infl_nonneg _ _
  · unfold nn; rw [E_pc (cls := cls) j fun O => ‖Φ O‖ ^ 2]

def up (x : (X → Y) → Option X) (O : X → Y) (y : Y) : X → Y := (x O).elim O fun z => Function.update O z y

theorem swap_up {x : (X → Y) → Option X} (h : ∀ O y, x (up x O y) = x O) (G : (X → Y) → (X → Y) → ℝ) :
    ((unif (X → Y)).E fun O => (unif Y).E fun y => G O (up x O y))
      = (unif (X → Y)).E fun O => (unif Y).E fun y => G (up x O y) O := by
  have k : ∀ O y, up x (up x O y) ((x O).elim y O) = O := fun O y => by
    rw [up, h]; unfold up; cases x O <;> simp
  have i : Function.Involutive fun p : (X → Y) × Y => (up x p.1 p.2, (x p.1).elim p.2 p.1) := fun p => by
    simp only [k, h]
    refine Prod.ext rfl ?_
    unfold up; cases x p.1 <;> simp
  have := E_unif_equiv i.toPerm fun p => G p.1 (up x p.1 p.2)
  rw [E_unif_prod, E_unif_prod] at this
  simpa [k] using this.symm

theorem branch {res : (X → Y) → R} (F0 F1 : R → (X → Y) → Vec B → ℝ) (z0 : ∀ r O, F0 r O 0 = 0)
    (z1 : ∀ r O, F1 r O 0 = 0) {α β γ : ℝ} (Φ Ψ : (X → Y) → Vec B)
    (h : ∀ O', ((unif (X → Y)).E fun O => F0 (res O') O (if res O = res O' then Φ O else 0))
      - ((unif (X → Y)).E fun O => F1 (res O') O (if res O = res O' then Ψ O else 0))
      ≤ α * nn (fun O => (if res O = res O' then Φ O else 0) - if res O = res O' then Ψ O else 0)
        + β * nn (fun O => if res O = res O' then Φ O else 0)
        + γ * nn (fun O => if res O = res O' then Ψ O else 0)) :
    ((unif (X → Y)).E fun O => F0 (res O) O (Φ O)) - ((unif (X → Y)).E fun O => F1 (res O) O (Ψ O))
      ≤ α * nn (fun O => Φ O - Ψ O) + β * nn Φ + γ * nn Ψ := by
  simp only [nn, ← E_mul, ← E_add, ← E_sub] at h ⊢
  refine zsplit_le _ _ res res (fun r O => F0 r O (Φ O) - F1 r O (Ψ O))
    (fun r O => α * ‖Φ O - Ψ O‖ ^ 2 + β * ‖Φ O‖ ^ 2 + γ * ‖Ψ O‖ ^ 2) fun r => ?_
  by_cases c : ∃ O', res O' = r
  · obtain ⟨O', rfl⟩ := c
    refine le_trans (le_of_eq (E_congr _ fun O => ?_)) ((h O').trans (le_of_eq (E_congr _ fun O => ?_)))
    · split_ifs <;> simp [z0, z1]
    · split_ifs <;> simp
  · simp only [not_exists] at c; simp [c]

def wt (Φ : (X → Y) → Vec B) (O : X → Y) (x : X) : ℝ :=
  (unif Y).E fun y => ‖Φ O - Φ (Function.update O x y)‖ ^ 2

structure Two (cls : X → Sn) (res : (X → Y) → R) (x0 x1 : (X → Y) → Option X) : Prop where
  h0 : ∀ O y, x0 (up x0 O y) = x0 O
  h1 : ∀ O y, x1 (up x1 O y) = x1 O
  h01 : ∀ O y, x0 (up x1 O y) = x0 O
  ne : ∀ O a b, x0 O = some a → x1 O = some b → a ≠ b
  one : One cls fun O => (res O, x0 O, x1 O)

theorem two_step {res : (X → Y) → R} {x0 x1} (t : Two cls res x0 x1) (F0 F1 : R → (X → Y) → Vec B → ℝ)
    (z0 : ∀ r O, F0 r O 0 = 0) (z1 : ∀ r O, F1 r O 0 = 0) {α β γ : ℝ} (hα : 0 ≤ α) {T : ℕ}
    (hb : ∀ O' Φ Ψ, Dg cls (T + 1) Φ → Dg cls (T + 1) Ψ →
      ((unif (X → Y)).E fun O => F0 (res O') O (Φ O)) - ((unif (X → Y)).E fun O => F1 (res O') O (Ψ O))
      ≤ α * nn (fun O => Φ O - Ψ O) + β * nn Φ + γ * nn Ψ)
    (Φ Ψ : (X → Y) → Vec B) (hΦ : Dg cls T Φ) (hΨ : Dg cls T Ψ) :
    ((unif (X → Y)).E fun O => (unif Y).E fun y0 => F0 (res (up x0 O y0)) (up x0 O y0) (Φ O))
      - ((unif (X → Y)).E fun O => (unif Y).E fun y0 => (unif Y).E fun y =>
        F1 (res (up x1 (up x0 O y0) y)) (up x1 (up x0 O y0) y) (Ψ O))
      ≤ α * nn (fun O => Φ O - Ψ O) + β * nn Φ + γ * nn Ψ + α * (unif (X → Y)).E fun O =>
        (unif Y).E fun y0 => (x1 (up x0 O y0)).elim 0 fun x => (wt Φ O x + wt Ψ O x) / 2 := by
  rw [swap_up t.h0 fun O O1 => F0 (res O1) O1 (Φ O),
    swap_up t.h0 fun O O1 => (unif Y).E fun y => F1 (res (up x1 O1 y)) (up x1 O1 y) (Ψ O),
    swap_up t.h0 fun O O1 => (x1 O1).elim 0 fun x => (wt Φ O x + wt Ψ O x) / 2]
  have n0 : ∀ Θ : (X → Y) → Vec B, nn Θ = (unif Y).E fun y => nn fun O => Θ (up x0 O y) := fun Θ => by
    unfold nn; rw [← E_comm, swap_up t.h0 fun _ O => ‖Θ O‖ ^ 2]; simp
  have n1 : ∀ Θ : (X → Y) → Vec B, ((unif Y).E fun y => nn fun O => Θ (up x1 O y)) = nn Θ := fun Θ => by
    unfold nn; rw [← E_comm, swap_up t.h1 fun _ O => ‖Θ O‖ ^ 2]; simp
  rw [n0 Φ, n0 Ψ, n0 fun O => Φ O - Ψ O, E_comm _ (unif Y), E_comm (unif (X → Y)) (unif Y),
    E_comm (unif (X → Y)) (unif Y)]
  simp only [← E_mul (unif Y), ← E_add (unif Y), ← E_sub (unif Y)]
  refine E_mono _ fun y0 => ?_
  rw [swap_up t.h1 fun O O1 => F1 (res O1) O1 (Ψ (up x0 O y0)), E_comm (unif (X → Y)) (unif Y)]
  have a := (unif Y).E_mono fun y => branch (res := res) F0 F1 z0 z1 (α := α) (β := β) (γ := γ)
    (fun O => Φ (up x0 O y0)) (fun O => Ψ (up x0 (up x1 O y) y0)) fun O' => hb O' _ _
      (Dg.sel t.one (fun r O => if r.1 = res O' then Φ (r.2.1.elim O fun x => Function.update O x y0) else 0)
        fun r => (hΦ.upd _ _).ite _)
      (by
        have := Dg.sel t.one (fun r O => if r.1 = res O' then (fun O => Ψ (r.2.1.elim O fun x =>
          Function.update O x y0)) (r.2.2.elim O fun x => Function.update O x y) else 0)
          fun r => ((hΨ.upd _ _).upd _ _).ite _
        convert this using 4
        rw [up, t.h01]; rfl)
  simp only [E_add, E_sub, E_mul, E_const, n1 fun O => Ψ (up x0 O y0)] at a
  have s1 := swap_up t.h1 fun O O1 => ‖Φ (up x0 O y0) - Ψ (up x0 O1 y0)‖ ^ 2
  have s2 := swap_up t.h1 fun O _ => ‖Φ (up x0 O y0) - Ψ (up x0 O y0)‖ ^ 2
  have c := (unif (X → Y)).E_mono fun O => (unif Y).E_mono fun y =>
    quad (Φ (up x0 O y0)) (Φ (up x0 (up x1 O y) y0)) (Ψ (up x0 O y0)) (Ψ (up x0 (up x1 O y) y0))
  have w : ∀ Θ : (X → Y) → Vec B, ∀ O, ((unif Y).E fun y => ‖Θ (up x0 O y0) - Θ (up x0 (up x1 O y) y0)‖ ^ 2)
      = (x1 O).elim 0 (wt Θ (up x0 O y0)) := fun Θ O => by
    have k := t.h01 O
    have ne := t.ne O
    simp only [show ∀ y, up x0 (up x1 O y) y0 = (x0 O).elim (up x1 O y) fun z =>
      Function.update (up x1 O y) z y0 from fun y => by rw [up, k]]
    unfold up wt
    rcases e1 : x1 O with _ | b
    · simp
    · rcases e0 : x0 O with _ | a
      · rfl
      · simp only [Option.elim_some, Function.update_comm (ne a b e0 e1)]
  have w2 : ((unif (X → Y)).E fun O => (x1 O).elim 0 fun x =>
      (wt Φ (up x0 O y0) x + wt Ψ (up x0 O y0) x) / 2) = (((unif (X → Y)).E fun O =>
      (x1 O).elim 0 (wt Φ (up x0 O y0))) + (unif (X → Y)).E fun O => (x1 O).elim 0 (wt Ψ (up x0 O y0))) / 2 := by
    rw [← E_add, ← E_div]; exact E_congr _ fun O => by cases x1 O <;> simp
  simp only [E_add, E_const, w] at s2 c
  have d : ((unif Y).E fun y => nn fun O => Φ (up x0 O y0) - Ψ (up x0 (up x1 O y) y0))
      ≤ (nn fun O => Φ (up x0 O y0) - Ψ (up x0 O y0)) + (unif (X → Y)).E fun O => (x1 O).elim 0 fun x =>
      (wt Φ (up x0 O y0) x + wt Ψ (up x0 O y0) x) / 2 := by
    rw [w2]; unfold nn; rw [← E_comm]; linarith
  have := mul_le_mul_of_nonneg_left d hα
  linarith
end MaskedHiding

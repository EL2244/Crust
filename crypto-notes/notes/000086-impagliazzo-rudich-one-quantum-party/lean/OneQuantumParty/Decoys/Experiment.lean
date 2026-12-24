import OneQuantumParty.Decoys.AliceSide
import OneQuantumParty.Picture.Basic

/-!
# The decoy experiment (Definition 8.1)

Bob's view and the decoys are drawn independently from `ν`, and all their answers are written over a table `G`. A
learner queries the result, and now and then it receives a decoy. This file is purely classical.

A history is described by its likelihood, relative to a world in which the answers are uniform and the decoys that the
learner receives have nothing to do with them. Likelihoods are martingales in that world, and so we never have to
normalize.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Function Cryptography
variable {X Y B α : Type}

/-! ## A crowd of views -/

/-- A list of independent samples. -/
def draw (ν : Law α) : ℕ → Law (List α)
  | 0 => .pure []
  | j + 1 => ν.bind fun a => (draw ν j).map (a :: ·)

theorem pr_draw_exists_le (ν : Law α) (E : α → Prop) : ∀ j, ((draw ν j).pr fun l => ∃ a ∈ l, E a) ≤ j * ν.pr E
  | 0 => by simp [draw, Law.pr]
  | j + 1 => by
    have union := (ν.prod (draw ν j)).pr_or_le (E ·.1) fun z => ∃ a ∈ z.2, E a
    rw [← Law.pr_map _ Prod.fst E, ← Law.pr_map _ Prod.snd fun l => ∃ a ∈ l, E a, Law.prod_map_fst, Law.prod_map_snd,
      Law.pr_prod] at union
    simp only [draw, Law.pr_bind, Law.pr_map, List.mem_cons, exists_eq_or_imp, Nat.cast_succ]
    linarith [pr_draw_exists_le ν E j]

variable [Nonempty Y]

open Classical in
/-- The paper's G[v₀, …, v_J]. Where several views have queried a point, the value is chosen from the set of their
answers, so that the order of the views does not matter. -/
def withCrowd (G : X → Y) (crowd : List (View X Y B)) (x : X) : Y :=
  if ∃ v ∈ crowd, v.table x ≠ none then epsilon fun y => ∃ v ∈ crowd, v.table x = some y else G x

theorem withCrowd_perm (G : X → Y) {l l' : List (View X Y B)} (h : l.Perm l') : withCrowd G l = withCrowd G l' := by
  funext x
  simp only [withCrowd, h.mem_iff]

/-- A view that overlaps no other at `x` may as well be written first. -/
theorem withCrowd_cons (G : X → Y) {v : View X Y B} {l : List (View X Y B)} {x : X}
    (alone : v.table x ≠ none → ∀ d ∈ l, d.table x = none) :
    withCrowd G (v :: l) x = withCrowd (overwrite G v.table) l x := by
  cases own : v.table x with
  | none => simp [withCrowd, overwrite, own]
  | some y =>
    have others := alone (by simp [own])
    rw [withCrowd, withCrowd, ite_eq_left ⟨v, by simp, by simp [own]⟩, ite_eq_right (by simpa using others), overwrite_of_some own]
    obtain ⟨d, hd, value⟩ :=
      Classical.epsilon_spec (p := fun y => ∃ d ∈ v :: l, d.table x = some y) ⟨y, v, by simp, own⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact Option.some_injective _ (value.symm.trans own)
    · cases (others d hd).symm.trans value

/-! ## Histories -/

/-- The answers that the learner has read, the decoys that it has received, and the number of decoys still hidden. -/
structure History (X Y B : Type) where
  answers : PartialTable X Y
  received : List (View X Y B)
  hidden : ℕ

namespace History
variable (ν : Law (View X Y B)) (h : History X Y B)

def start (J : ℕ) : History X Y B := ⟨fun _ => none, [], J⟩

/-- The history after the answer `y` at the point `x`. -/
def read [DecidableEq X] (x : X) (y : Y) : History X Y B := { h with answers := update h.answers x (some y) }

/-- The history after the decoy `d` is received. -/
def receive (d : View X Y B) : History X Y B := { h with received := d :: h.received, hidden := h.hidden - 1 }

/-- The learner's oracle, if Bob's view is `v` and the hidden decoys are `l`. -/
def oracle (v : View X Y B) (l : List (View X Y B)) (G : X → Y) : X → Y := withCrowd G (v :: (l ++ h.received))

theorem oracle_receive (d v : View X Y B) (l : List (View X Y B)) (G : X → Y) :
    (h.receive d).oracle v l G = h.oracle v (d :: l) G :=
  withCrowd_perm G (.cons v List.perm_middle)

end History

variable [Fintype X] [Fintype Y]

open Classical in
/-- The likelihood of the answers `r` given the oracle `H`, relative to uniform answers. -/
def fit (r : PartialTable X Y) (H : X → Y) : ℝ := ∏ x, (r x).elim 1 fun y => if H x = y then Fintype.card Y else 0

omit [Nonempty Y] in
theorem fit_nonneg (r : PartialTable X Y) (H : X → Y) : 0 ≤ fit r H := prod_nonneg fun x _ => by
  cases r x with
  | none => exact zero_le_one
  | some y => simp only [Option.elim]; split_ifs <;> simp

omit [Nonempty Y] in
open Classical in
theorem fit_update [DecidableEq X] {r : PartialTable X Y} {x : X} (new : r x = none) (H : X → Y) (y : Y) :
    fit (update r x (some y)) H = (if H x = y then Fintype.card Y else 0) * fit r H := by
  rw [fit, fit, ← mul_prod_erase _ _ (mem_univ x), ← mul_prod_erase _ _ (mem_univ x), new, update_self,
    prod_congr rfl fun z hz => by rw [update_of_ne (ne_of_mem_erase hz)]]
  simp

/-- Of all the answers at a new point, only the true one fits. -/
theorem ex_fit_update [DecidableEq X] {r : PartialTable X Y} {x : X} (new : r x = none) (H : X → Y) (φ : Y → ℝ) :
    ((unif Y).ex fun y => fit (update r x (some y)) H * φ y) = fit r H * φ (H x) := by
  classical
  simp [ex_unif, fit_update new, mul_assoc]

namespace History
variable (ν : Law (View X Y B)) (h : History X Y B)

/-- The likelihood of the history, given Bob's view and the table. -/
def joint (v : View X Y B) (G : X → Y) : ℝ := (draw ν h.hidden).ex fun l => fit h.answers (h.oracle v l G)

/-- The likelihood of the history given the table alone. Up to a factor, this is the paper's g_h. -/
def likelihood (G : X → Y) : ℝ := ν.ex (h.joint ν · G)

@[simp] theorem joint_start (J : ℕ) (v : View X Y B) : (start J).joint ν v = fun _ => 1 := by
  funext G
  simp [joint, fit, start]

@[simp] theorem likelihood_start (J : ℕ) : (start J).likelihood ν = fun _ => 1 := by
  funext G
  simp [likelihood]

theorem isLikelihood_joint (v : View X Y B) : IsLikelihood (domain h.answers) (h.joint ν v) := by
  refine .ex _ fun l => ⟨fun G => fit_nonneg _ _, fun G G' same => prod_congr rfl fun x _ => ?_⟩
  cases answer : h.answers x with
  | none => rfl
  | some y =>
    rw [show h.oracle v l G x = h.oracle v l G' x by simp only [oracle, withCrowd, same x (by simp [answer])]]

theorem isLikelihood : IsLikelihood (domain h.answers) (h.likelihood ν) := .ex ν (h.isLikelihood_joint ν)

variable {h}

theorem ex_joint_receive (left : 0 < h.hidden) (v : View X Y B) (G : X → Y) :
    (ν.ex fun d => (h.receive d).joint ν v G) = h.joint ν v G := by
  simp only [joint, oracle_receive]
  rw [← Nat.sub_add_cancel left]
  rfl

/-- **Bob is just like the next decoy.** To receive the decoy `v` is as informative as to learn that Bob's view is
`v`. -/
theorem likelihood_receive (left : 0 < h.hidden) (v : View X Y B) : (h.receive v).likelihood ν = h.joint ν v := by
  funext G
  rw [← ex_joint_receive ν left]
  refine ν.ex_congr fun d => Law.ex_congr _ fun l => ?_
  rw [oracle_receive, oracle_receive]
  exact congrArg (fit h.answers) (withCrowd_perm G (.swap ..))

variable [DecidableEq X] {x : X}

theorem ex_joint_read (new : h.answers x = none) (v : View X Y B) (G : X → Y) :
    ((unif Y).ex fun y => (h.read x y).joint ν v G) = h.joint ν v G :=
  (Law.ex_comm _ (draw ν h.hidden) _).trans <| Law.ex_congr _ fun l => by
    simpa only [mul_one, read, oracle] using ex_fit_update new (h.oracle v l G) fun _ => 1

theorem ex_likelihood_read (new : h.answers x = none) (G : X → Y) :
    ((unif Y).ex fun y => (h.read x y).likelihood ν G) = h.likelihood ν G :=
  (Law.ex_comm _ ν _).trans (ν.ex_congr fun v => ex_joint_read ν new v G)

end History
end OneQuantumParty.Decoys

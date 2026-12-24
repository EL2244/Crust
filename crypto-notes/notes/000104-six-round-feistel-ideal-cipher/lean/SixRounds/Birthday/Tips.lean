import SixRounds.Birthday.Tables

/-!
# Rules for tips and reaches

Two vertices lie on the same chain exactly when they have the same tips. Most later arguments about the position of a chain are
linear arithmetic on `ahead` and `reach`, starting from `reach_add` and `ahead_not`.
-/

noncomputable section
namespace SixRounds.Birthday.Network
open Classical

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {T B : List (Entry r Tag W)} {d : Bool}
  {σ τ : Vertex r K X}

/-- Induction along a chain, from its tip backwards. -/
theorem chain_induction (net : Network r K Tag W X) (T : List (Entry r Tag W)) (d : Bool) {motive : Vertex r K X → Prop}
    (stop : ∀ σ, ¬net.Open T d σ → motive σ) (step : ∀ σ, net.Open T d σ → motive (net.move T d σ) → motive σ)
    (σ : Vertex r K X) : motive σ :=
  if h : net.Open T d σ then step σ h (chain_induction net T d stop step _) else stop σ h
termination_by ahead d σ
decreasing_by have := h.ahead_move; omega

theorem tip_of_not_open (h : ¬net.Open T d σ) : net.tip T d σ = σ :=
  Function.iterate_fixed (f := fun σ => if net.Open T d σ then net.move T d σ else σ) (ite_eq_right h) r

theorem Open.tip_move (h : net.Open T d σ) : net.tip T d (net.move T d σ) = net.tip T d σ := by
  let f σ := if net.Open T d σ then net.move T d σ else σ
  have stable (n : ℕ) : ∀ σ, ahead d σ ≤ n → f^[n] (f σ) = f^[n] σ := by
    induction n with
    | zero => exact fun σ h => ite_eq_right fun o : net.Open T d σ => by have := o.1; omega
    | succ n ih =>
      intro σ hσ
      by_cases o : net.Open T d σ
      · exact ih (f σ) (by have := o.ahead_move; simp only [f, o, ite_true]; omega)
      · rw [show f σ = σ from ite_eq_right o]
  have := stable r σ (ahead_le d σ)
  rwa [show f σ = _ from ite_eq_left h] at this

theorem not_open_tip (T : List (Entry r Tag W)) (d : Bool) (σ : Vertex r K X) : ¬net.Open T d (net.tip T d σ) := by
  induction σ using net.chain_induction T d with
  | stop σ h => rwa [tip_of_not_open h]
  | step σ h ih => rwa [← h.tip_move]

theorem reach_add (net : Network r K Tag W X) (T : List (Entry r Tag W)) (d : Bool) (σ : Vertex r K X) :
    net.reach T d σ + ahead d (net.tip T d σ) = ahead d σ := by
  refine Nat.sub_add_cancel ?_
  induction σ using net.chain_induction T d with
  | stop σ h => rw [tip_of_not_open h]
  | step σ h ih => rw [← h.tip_move]; have := h.ahead_move; omega

@[simp] theorem key_tip : (net.tip T d σ).2.1 = σ.2.1 := by
  induction σ using net.chain_induction T d with
  | stop σ h => rw [tip_of_not_open h]
  | step σ h ih => rw [← h.tip_move, ih, move, net.key_next]

theorem Open.reach_move (h : net.Open T d σ) : net.reach T d (net.move T d σ) + 1 = net.reach T d σ := by
  have := h.tip_move ▸ net.reach_add T d (net.move T d σ)
  have := net.reach_add T d σ
  have := h.ahead_move
  omega

theorem reach_of_not_open (h : ¬net.Open T d σ) : net.reach T d σ = 0 := by simp [reach, tip_of_not_open h]

theorem open_iff : net.Open T d σ ↔ 0 < net.reach T d σ :=
  ⟨fun h => by have := h.reach_move; omega, fun h => by_contra fun o => by have := reach_of_not_open o; omega⟩

theorem open_of_le {n : ℕ} (h : n + 1 ≤ net.reach T d σ) : net.Open T d σ ∧ n ≤ net.reach T d (net.move T d σ) := by
  have o : net.Open T d σ := open_iff.2 (by omega)
  exact ⟨o, by have := o.reach_move; omega⟩

theorem open_of_tip_eq (h : net.tip T d τ = net.tip T d σ) (lt : ahead d τ < ahead d σ) : net.Open T d σ := by
  have := h ▸ net.reach_add T d τ
  have := net.reach_add T d σ
  exact open_iff.2 (by omega)

/-- The rounds of the two endpoints of a chain differ by its length plus one. -/
theorem before_far (h : 0 < ahead d σ) (h' : 0 < ahead (!d) (net.tip T (!d) σ)) :
    before d (net.point d σ).1 = before d (net.point (!d) (net.tip T (!d) σ)).1 + net.reach T (!d) σ + 1 := by
  have := net.round_point h
  have := net.round_point h'
  have := before_not d (net.point (!d) (net.tip T (!d) σ)).1
  have := net.reach_add T (!d) σ
  have := ahead_not d σ
  omega

/-- Nothing lies behind the vertex at which an encryption starts. -/
theorem tip_start (h : ahead d σ = r) : net.tip T (!d) σ = σ :=
  tip_of_not_open fun o => by have := o.1; have := ahead_not d σ; omega

@[simp] theorem reach_tip : net.reach T d (net.tip T d σ) = 0 := reach_of_not_open (not_open_tip T d σ)

@[simp] theorem tip_nil : net.tip [] d σ = σ := tip_of_not_open (by simp [Open])
@[simp] theorem reach_nil : net.reach [] d σ = 0 := by simp [reach]

namespace Valid
variable (hT : net.Valid T)
include hT

/-- All vertices of a chain have the same tips. -/
theorem tip_move (h : net.Open T d σ) : ∀ e, net.tip T e (net.move T d σ) = net.tip T e σ :=
  forall_dir d h.tip_move (by rw [← h.back.tip_move, hT.move_move h])

theorem tip_tip (e d : Bool) (σ : Vertex r K X) : net.tip T e (net.tip T d σ) = net.tip T e σ := by
  induction σ using net.chain_induction T d with
  | stop σ h => rw [tip_of_not_open h]
  | step σ h ih => rw [← h.tip_move, ih, hT.tip_move h]

theorem tip_congr (h : net.tip T d σ = net.tip T d τ) (e : Bool) : net.tip T e σ = net.tip T e τ := by
  rw [← hT.tip_tip e d, h, hT.tip_tip]

theorem reach_back (h : net.Open T d σ) : net.reach T (!d) (net.move T d σ) = net.reach T (!d) σ + 1 := by
  have := hT.tip_move h (!d) ▸ net.reach_add T (!d) (net.move T d σ)
  have := net.reach_add T (!d) σ
  have := h.ahead_move
  have := ahead_not d σ
  have := ahead_not d (net.move T d σ)
  omega

theorem reach_back' (h : net.Open T (!d) σ) : net.reach T d (net.move T (!d) σ) = net.reach T d σ + 1 := by
  simpa using hT.reach_back h

/-- From its tip, one can go back along the whole chain. -/
theorem reach_tip (d : Bool) (σ : Vertex r K X) :
    net.reach T (!d) (net.tip T d σ) = net.reach T (!d) σ + net.reach T d σ := by
  have := hT.tip_tip (!d) d σ ▸ net.reach_add T (!d) (net.tip T d σ)
  have := net.reach_add T (!d) σ
  have := net.reach_add T d σ
  have := ahead_not d σ
  have := ahead_not d (net.tip T d σ)
  omega

theorem reach_tip' (d : Bool) (σ : Vertex r K X) :
    net.reach T d (net.tip T (!d) σ) = net.reach T d σ + net.reach T (!d) σ := by simpa using hT.reach_tip (!d) σ

/-- Going back `l` entries along a chain. -/
theorem back {l : ℕ} (h : l ≤ net.reach T (!d) σ) :
    letI μ := (net.move T !d)^[l] σ
    (net.move T d)^[l] μ = σ ∧ l ≤ net.reach T d μ ∧ ahead d μ = ahead d σ + l ∧
      net.reach T (!d) μ + l = net.reach T (!d) σ ∧ net.tip T (!d) μ = net.tip T (!d) σ := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨there, _, _, _, tip⟩ := ih (by omega)
    rw [Function.iterate_succ_apply' (net.move T !d), Function.iterate_succ_apply]
    generalize (net.move T !d)^[l] σ = μ at *
    have o : net.Open T (!d) μ := open_iff.2 (by omega)
    have := hT.reach_back' o
    have := o.reach_move
    have := o.ahead_move
    have := ahead_not d μ
    have := ahead_not d (net.move T (!d) μ)
    exact ⟨by rwa [hT.move_move' o], by omega, by omega, by omega, by rwa [o.tip_move]⟩

theorem iterate_move {l : ℕ} (h : l ≤ net.reach T (!d) σ) :
    net.tip T d ((net.move T !d)^[l] σ) = net.tip T d σ ∧ ahead d ((net.move T !d)^[l] σ) = ahead d σ + l :=
  have ⟨_, _, level, _, tip⟩ := hT.back h
  ⟨hT.tip_congr tip d, level⟩

/-- A chain has at most one vertex of each level. -/
theorem eq_of_tip_eq (h : net.tip T d σ = net.tip T d τ) (level : ahead d σ = ahead d τ) : σ = τ := by
  have same {σ τ} (h : net.tip T d σ = net.tip T d τ) (level : ahead d σ = ahead d τ) :
      net.Open T d σ ↔ net.Open T d τ := by simp only [open_iff, reach, h, level]
  induction σ using net.chain_induction T d generalizing τ with
  | stop σ o =>
    have o' := mt (same h level).2 o
    rwa [tip_of_not_open o, tip_of_not_open o'] at h
  | step σ o ih =>
    have o' := (same h level).1 o
    rw [← hT.move_move o, ← hT.move_move o', ih (τ := net.move T d τ) (by rwa [o.tip_move, o'.tip_move])
      (by have := o.ahead_move; have := o'.ahead_move; omega)]

/-- A path whose entries are in the table lies on one chain. -/
theorem tip_walk {ys : List W} (sub : ∀ e ∈ net.path d σ ys, e ∈ T) (len : ys.length ≤ ahead d σ) (e : Bool) :
    net.tip T e (net.walk d σ ys) = net.tip T e σ := by
  induction ys generalizing σ with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons] at len
    have mem : (net.point d σ, y) ∈ net.both T := mem_both.2 (.inl (sub _ List.mem_cons_self))
    have o : net.Open T d σ := ⟨by omega, mem_points mem⟩
    rw [← hT.tip_move o, move, hT.answer_eq mem]
    exact ih (fun e h => sub e (List.mem_cons_of_mem _ h)) (by have := net.ahead_next o.1 y; omega)

end Valid

/-! ## Adding entries -/

/-- A chain of the smaller table lies on one chain of the larger. -/
theorem Valid.tip_append (hT : net.Valid (T ++ B)) (e d : Bool) (σ : Vertex r K X) :
    net.tip (T ++ B) e (net.tip T d σ) = net.tip (T ++ B) e σ := by
  induction σ using net.chain_induction T d with
  | stop σ h => rw [tip_of_not_open h]
  | step σ h ih => rw [← h.tip_move, ih, ← h.move_append (B := B), hT.tip_move h.append]

/-- A tip stays where it is unless its point becomes defined. -/
theorem Valid.tip_stays (hT : net.Valid (T ++ B)) (h : ¬net.Open B d (net.tip T d σ)) :
    net.tip (T ++ B) d σ = net.tip T d σ := by
  rw [← hT.tip_append d d, tip_of_not_open fun o => (open_append.1 o).elim (not_open_tip T d σ) h]

theorem Valid.reach_le_append (hT : net.Valid (T ++ B)) (d : Bool) (σ : Vertex r K X) :
    net.reach T d σ ≤ net.reach (T ++ B) d σ := by
  have := hT.tip_append d d σ ▸ net.reach_add (T ++ B) d (net.tip T d σ)
  unfold reach
  omega

theorem iterate_move_append {l : ℕ} (h : l ≤ net.reach T d σ) : (net.move (T ++ B) d)^[l] σ = (net.move T d)^[l] σ := by
  induction l generalizing σ with
  | zero => rfl
  | succ l ih => simp only [Function.iterate_succ_apply, (open_of_le h).1.move_append, ih (open_of_le h).2]

end SixRounds.Birthday.Network

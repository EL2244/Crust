import SixRounds.Birthday.Tips

/-!
# The entries of a path

The entries that the simulator adds in one go lie along a path. They belong to different rounds, so they cannot contradict each
other.
-/

noncomputable section
namespace SixRounds.Birthday.Network
open Classical

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {B : List (Entry r Tag W)} {d : Bool} {σ : Vertex r K X}
  {z z' : Point r Tag W} {e e' : Entry r Tag W} {ys : List W}

/-! ## Entries of different rounds -/

/-- Among entries of different rounds, the round and the sign determine an entry. -/
theorem entry_unique (h : (B.map (·.1.1)).Nodup) (he : e ∈ net.both B) (he' : e' ∈ net.both B) (round : e.1.1 = e'.1.1)
    (sign : net.sign e.1.2.1 = net.sign e'.1.2.1) : e = e' := by
  rcases mem_both.1 he with a | a <;> rcases mem_both.1 he' with b | b <;>
    have eq := List.inj_on_of_nodup_map h a b (by simp only [net.round_flip, round])
  · exact eq
  · exact eq.trans (flip_eq_of_sign (eq ▸ sign))
  · exact (flip_eq_of_sign (eq ▸ sign.symm)).symm.trans eq
  · rw [← net.flip_flip e, eq, net.flip_flip]

theorem point_unique (h : (B.map (·.1.1)).Nodup) (hz : z ∈ net.points B) (hz' : z' ∈ net.points B)
    (round : before d z.1 = before d z'.1) (sign : net.w = 1 → net.sign z.2.1 = net.sign z'.2.1) : z = z' :=
  congrArg Prod.fst (entry_unique h (answer_mem hz) (answer_mem hz') (before_injective round)
    (net.width.elim sign fun w => by simp only [net.sign_eq w]))

theorem valid_of_nodup (h : (B.map (·.1.1)).Nodup) : net.Valid B := fun _ _ _ a b =>
  congrArg Prod.snd (entry_unique h a b rfl rfl)

/-! ## Paths -/

/-- The entries of a path belong to the rounds that follow its first vertex. -/
theorem round_of_mem_path (len : ys.length ≤ ahead d σ) (h : e ∈ net.path d σ ys) :
    r ≤ before d e.1.1 + ahead d σ ∧ before d e.1.1 + ahead d σ < r + ys.length := by
  induction ys generalizing σ with
  | nil => cases h
  | cons y ys ih =>
    rw [List.length_cons] at len ⊢
    have pos : 0 < ahead d σ := by omega
    have := net.ahead_next pos y
    rcases List.mem_cons.1 h with rfl | h
    · have := net.round_point pos; dsimp only; omega
    · have := ih (by omega) h; omega

theorem nodup_path (len : ys.length ≤ ahead d σ) : ((net.path d σ ys).map (·.1.1)).Nodup := by
  induction ys generalizing σ with
  | nil => exact .nil
  | cons y ys ih =>
    rw [List.length_cons] at len
    have pos : 0 < ahead d σ := by omega
    have := net.ahead_next pos y
    refine List.nodup_cons.2 ⟨fun h => ?_, ih (by omega)⟩
    obtain ⟨e, he, eq⟩ := List.mem_map.1 h
    have := (round_of_mem_path (by omega) he).1
    have := net.round_point pos
    simp only [eq] at *
    omega

theorem round_of_mem_points_path (len : ys.length ≤ ahead d σ) (h : z ∈ net.points (net.path d σ ys)) :
    r ≤ before d z.1 + ahead d σ ∧ before d z.1 + ahead d σ < r + ys.length := by
  rcases mem_both.1 (answer_mem h) with h | h <;> simpa only [net.round_flip] using round_of_mem_path len h

theorem path_append (xs ys : List W) : net.path d σ (xs ++ ys) = net.path d σ xs ++ net.path d (net.walk d σ xs) ys := by
  induction xs generalizing σ <;> simp [path, *]

/-- A vertex between two entries of a path lies on it, since it has the same two points as the path's vertex of its level. -/
theorem exists_walk_eq {τ : Vertex r K X} (len : ys.length ≤ ahead d σ) (h : ∀ e, net.Open (net.path d σ ys) e τ) :
    ∃ xs xs', ys = xs ++ xs' ∧ τ = net.walk d σ xs := by
  have nodup := nodup_path (net := net) len
  have last := (valid_of_nodup nodup).tip_walk (fun _ h => h) len
  have := round_of_mem_points_path len (h d).2
  have := round_of_mem_points_path len (h !d).2
  have := net.round_point (h d).1
  have := net.round_point (h !d).1
  have := before_not d (net.point (!d) τ).1
  have := ahead_not d τ
  have := ahead_not d σ
  have := net.ahead_walk len
  obtain ⟨xs, xs', rfl, level⟩ : ∃ xs xs', ys = xs ++ xs' ∧ xs.length = ahead d σ - ahead d τ :=
    ⟨_, _, (List.take_append_drop (ahead d σ - ahead d τ) ys).symm, by rw [List.length_take]; omega⟩
  have le : xs.length ≤ ahead d σ := by omega
  have := net.ahead_walk le
  have := ahead_not d (net.walk d σ xs)
  have on := (valid_of_nodup (net := net) nodup).tip_walk (fun _ h => by simp [path_append, h]) le
  have o : ∀ e, net.Open (net.path d σ (xs ++ xs')) e (net.walk d σ xs) ∧ ahead e τ = ahead e (net.walk d σ xs) :=
    forall_dir d ⟨open_of_tip_eq ((last d).trans (on d).symm) (by omega), by omega⟩
      ⟨open_of_tip_eq (on !d).symm (by omega), by omega⟩
  have same (e) : net.point e τ = net.point e (net.walk d σ xs) := point_unique (d := e) nodup (h e).2 (o e).1.2
    (by have := net.round_point (h e).1; have := net.round_point (o e).1.1; have := (o e).2; omega)
    fun w => by simp only [net.sign_point w]
  exact ⟨xs, xs', rfl, net.eq_of_points (h d).1 (h !d).1 (o d).1.1 (same _) (same _)⟩

end SixRounds.Birthday.Network

import Vrf.Hash.Clock.Proof.Correct
/-! The owner serves each request while it has keys. -/
noncomputable section
namespace Vrf.Hash.Clock.Runs
open Classical Common
variable {s : Shape} {Msg : Type} {g : Point s Msg → Node}

theorem spend_count (u : State s) (m) (l : List (Entry s)) : let r := spend (M := Id) g u m l
    r.1.toList.length + r.2.length + (l.takeWhile fun e => least (M := Id) g e.1 e.2.2 u.now m = none).length = l.length ∧
      (r.1 = none → r.2 = []) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons e l ih =>
    rw [spend_cons, List.takeWhile_cons]
    cases least (M := Id) g e.1 e.2.2 u.now m with
    | none => exact ⟨by simpa [← add_assoc] using ih.1, ih.2⟩
    | some d => exact ⟨by simp [add_comm], fun h => nomatch h⟩
theorem tick_keys (u : State s) (h : u.now + 1 < s.N) : (tick (M := Id) g u).now = u.now + 1 ∧
    (tick (M := Id) g u).keys.length = if (u.now + 1) % s.w = 0 then s.m else u.keys.length := by
  rw [tick, if_neg (not_le.2 h)]
  split_ifs with a
  · exact ⟨Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero a), (congrArg List.length (mapM_id ..)).trans (by simp)⟩
  · exact ⟨rfl, (congrArg List.length (mapM_id ..)).trans (by simp)⟩
/-- The keys that are left before the tick. -/
def left (g : Point s Msg → Node) (u : State s) (c : Option Msg) : List (Entry s) :=
  c.elim u.keys fun m => (spend (M := Id) g u m u.keys).2
theorem slot_eq (u : State s) (c) : slot g u c = tick (M := Id) g { u with keys := left g u c } := by
  cases c with
  | none => rfl
  | some m => simp only [slot, Option.elim, sign_id, left]; split_ifs <;> rfl
theorem slot_keys (u : State s) (c) (h : u.now + 1 < s.N) : (slot g u c).now = u.now + 1 ∧
    (slot g u c).keys.length = if (u.now + 1) % s.w = 0 then s.m else (left g u c).length := by
  rw [slot_eq]; exact tick_keys _ h
theorem enters (l : List (Option Msg)) (u : State s) (h : u.now + l.length < s.N) (a : u.now % s.w = 0 → u.keys.length = s.m) :
    let v := l.foldl (slot g) u; v.now = u.now + l.length ∧ (v.now % s.w = 0 → v.keys.length = s.m) := by
  induction l generalizing u with
  | nil => exact ⟨rfl, a⟩
  | cons c l ih =>
    rw [List.length_cons] at h
    obtain ⟨b, d⟩ := slot_keys (g := g) u c (by omega)
    have := ih (slot g u c) (by omega) fun e => by rw [d, ← b, if_pos e]
    exact ⟨by rw [List.foldl_cons, this.1, b, List.length_cons]; omega, this.2⟩
theorem within (k : ℕ) (hk : (k + 1) * s.w ≤ s.N) (l : List (Option Msg)) (u : State s) (j : ℕ) (a : u.now = k * s.w + j)
    (b : j + l.length ≤ s.w) : let r := served g u l
    r.2 ≤ u.keys.length ∧ r.1 = min (l.countP (·.isSome)) (u.keys.length - r.2) := by
  induction l generalizing u j with
  | nil => simp [served]
  | cons c l ih =>
    rw [List.length_cons] at b
    have key : let r := served g (slot g u c) l
        r.2 ≤ (left g u c).length ∧ r.1 = min (l.countP (·.isSome)) ((left g u c).length - r.2) := by
      cases l with
      | nil => simp [served]
      | cons c' l =>
        rw [List.length_cons] at b
        rw [add_mul, one_mul] at hk
        obtain ⟨d, e⟩ := slot_keys (g := g) u c (by omega)
        rw [if_neg (by rw [a, add_assoc, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega)] at e
        exact e ▸ ih (slot g u c) (j + 1) (by omega) (by rw [List.length_cons]; omega)
    cases c with
    | none => simpa [served, left] using key
    | some m =>
      obtain ⟨d, e⟩ := spend_count (g := g) u m u.keys
      simp only [served, Option.elim, Prod.fst_add, Prod.snd_add, sign_id, List.countP_cons, Option.isSome_some, if_true, left] at key ⊢
      cases f : (spend (M := Id) g u m u.keys).1 with
      | none => simp only [f, e f, Option.toList_none, List.length_nil] at *; omega
      | some σ => simp only [f, Option.toList_some, List.length_singleton] at *; omega
end Vrf.Hash.Clock.Runs
namespace Vrf.Hash.Clock
theorem serves : Serves := fun s Msg g x k l l' hk a b => by
  have w := s.hw.1
  have n : (k + 1) * s.w ≤ s.N := Nat.mul_le_mul_right _ hk
  have z : (keygen (M := Id) g x).2.now = 0 := Nat.zero_mul _
  obtain ⟨c, d⟩ := Runs.enters (g := g) l (keygen (M := Id) g x).2 (by rw [z, a]; rw [add_mul] at n; omega)
    fun _ => (congrArg List.length (mapM_id ..)).trans (by simp)
  rw [z, a, zero_add] at c
  have := (Runs.within (g := g) k n l' _ 0 c (by omega)).2
  rwa [d (by rw [c, Nat.mul_mod_left])] at this
end Vrf.Hash.Clock

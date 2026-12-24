import Vrf.Hash.Lottery.Proof.Run
import Vrf.Hash.Lottery.Statement.Fixed
/-! # What the verifier accepts -/
namespace Vrf.Hash.Lottery
open Common
/-- Equal values. -/
def Sim.equal : Sim Id Id := { rel a b := a = b, pure _ := rfl, bind := fun {_ _ p _ _ _} h k => by cases h; exact k p }
namespace Terms
variable (T : Terms)
section Monads
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
  {H : Point Node Node Draw → M Node} {H' : Point Node Node Draw → M' Node} (h : ∀ x, S.rel (H x) (H' x))
include h
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_seek (pk c path k n x) : S.rel (seek H pk c path k n x) (seek H' pk c path k n x) := by
  induction k generalizing n x with
  | zero => exact S.pure _
  | succ k ih => exact S.bind (S.climb (fun _ _ _ _ => h _) ..) fun _ => S.ite (S.pure _) (S.bind (h _) fun _ => ih ..)
theorem sim_trail (n x) : S.rel (trail H n x) (trail H' n x) := by
  induction n generalizing x with
  | zero => exact S.pure _
  | succ n ih => exact S.bind (h _) fun _ => S.map _ (ih _)
theorem sim_verify (pk a β t r π) : S.rel (T.verify H pk a β t r π) (T.verify H' pk a β t r π) := by
  refine S.ite (S.bind (S.bind (ChainTree.sim_down S h ..) fun _ => sim_seek S h ..) fun n => ?_) (S.pure _)
  cases n with
  | none => exact S.pure _
  | some n =>
    exact S.bind (sim_trail S h ..) fun xs => S.bind (T.sim_replay S _ _ (fun _ => True) (fun _ _ _ _ => trivial)
      (fun _ _ _ => S.map _ (h _)) _ trivial) fun _ => S.ite (S.bind (h _) fun _ => S.pure _) (S.pure _)
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_outputs (seed pk x) : S.rel (T.outputs H seed pk x) (T.outputs H' seed pk x) := ChainTree.sim_eval S h ..
theorem sim_claim (seed pk a β t r) : S.rel (T.claim H seed pk a β t r) (T.claim H' seed pk a β t r) := by
  refine S.bind (T.sim_candidate S (sim_outputs T S h seed pk) ..) fun c => ?_
  cases c with
  | none => exact S.pure _
  | some c => exact S.ite (S.map _ (ChainTree.sim_prove S h ..)) (S.pure _)
theorem sim_audit (seed) : S.rel (T.audit H seed) (T.audit H' seed) :=
  S.bind (ChainTree.sim_key S h ..) fun _ => S.bind (S.mapM (fun _ => S.bind
    (S.siblings (fun _ _ _ _ => h _) (fun _ => ChainTree.sim_secret S h ..) ..) fun _ => S.mapM (fun _ => S.bind
      (ChainTree.sim_secret S h ..) fun _ => S.climb (fun _ _ _ _ => h _) ..) _) _) fun _ => S.pure _
end Monads

variable (g : Fn)
/-- One step towards the head. -/
abbrev hop (x : Node) : Node := g (.step x)
/-- The root above a head. -/
abbrev top (c : ℕ) (path : List Node) (x : Node) : Node := climbI (ChainTree.par (M := Id) g) 0 c x path
theorem seek_eq {pk c path k n x j} : seek (M := Id) g pk c path k n x = some j ↔
    ∃ i < k, j = n + i ∧ top g c path ((hop g)^[i] x) = pk ∧ ∀ i' < i, top g c path ((hop g)^[i'] x) ≠ pk := by
  induction k generalizing n x with
  | zero => simp [seek, pure]
  | succ k ih =>
    show (if top g c path x = pk then some n else seek (M := Id) g pk c path k (n + 1) (hop g x)) = _ ↔ _
    split_ifs with e
    · refine ⟨fun h => ⟨0, by omega, by cases h; rfl, e, by simp⟩, fun ⟨i, _, a, _, b⟩ => ?_⟩
      rcases i with _ | i
      · rw [a]; rfl
      · exact (b 0 (by omega) e).elim
    · rw [ih]
      refine ⟨fun ⟨i, a, b, c, d⟩ => ⟨i + 1, by omega, by omega, c, fun i' h => ?_⟩, fun ⟨i, a, b, c, d⟩ => ?_⟩
      · rcases i' with _ | i'
        exacts [e, d i' (by omega)]
      · rcases i with _ | i
        exacts [(e c).elim, ⟨i, by omega, by omega, c, fun i' h => d (i' + 1) (by omega)⟩]
abbrev trailI (n : ℕ) (x : Node) : List Node := trail (M := Id) g n x
theorem trail_length (n x) : (trailI g n x).length = n + 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show (trailI g n (hop g x) ++ [x]).length = _; rw [List.length_append, ih]; rfl
theorem trail_getD (n x d) {i} (h : i ≤ n) : (trailI g n x).getD i d = (hop g)^[n - i] x := by
  induction n generalizing x with
  | zero => cases Nat.le_zero.1 h; rfl
  | succ n ih =>
    show (trailI g n (hop g x) ++ [x]).getD i d = _
    rcases h.eq_or_lt with rfl | l
    · rw [List.getD_append_right _ _ _ _ (by rw [trail_length]), trail_length]; simp
    · rw [List.getD_append _ _ _ _ (by rw [trail_length]; omega), ih _ (by omega), show n + 1 - i = n - i + 1 by omega]; rfl
variable {skip : State → ℕ} {t last : ℕ} {s : State}
theorem replay_iff (hs : t / T.window ≤ s.slot / T.window) : T.replay (M := Id) skip t last s = true ↔
    ∃ s', T.Reach skip s s' ∧ s'.spent = last ∧ T.lands s' (skip s') = some t := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [replay]
  split_ifs with c
  · show (if s.spent = last ∧ T.lands s (skip s) ≠ none then decide (T.lands s (skip s) = some t) else
      T.replay (M := Id) skip t last (T.next s (skip s))) = true ↔ _
    have lt := T.lt_next s (skip s)
    split_ifs with d
    · rw [decide_eq_true_iff]
      refine ⟨fun h => ⟨s, .refl, d.1, h⟩, fun ⟨s', r, a, b⟩ => r.cases_head.elim (fun e => e ▸ b) fun r => ?_⟩
      have l := T.lands_eq.1 b
      have w : s'.slot / T.window ≤ t / T.window := Nat.div_le_div_right (by omega)
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 d.2
      have := T.lands_eq.1 hu
      have k := r.later
      rcases T.next_cases s (skip s) with h | h | h <;> rw [h.1] at k
      · have := T.start_window (s.slot / T.window + 1); rcases k with rfl | k <;> simp [Later] at * <;> omega
      · have := T.window_eq (s := s) (t := s.slot + skip s + 1) (by omega) h.2.2.1
        rcases k with rfl | k <;> simp [Later] at * <;> omega
      · omega
    · rw [ih _ (by omega) (hs.trans (Nat.div_le_div_right lt.le)) rfl]
      exact ⟨fun ⟨s', r, h⟩ => ⟨s', r.head, h⟩, fun ⟨s', r, a, b⟩ =>
        r.cases_head.elim (fun e => by subst e; exact (d ⟨a, by simp [b]⟩).elim) fun r => ⟨s', r, a, b⟩⟩
  · refine ⟨nofun, fun ⟨s', r, _, b⟩ => ?_⟩
    have := r.le; have := T.lands_eq.1 b; omega
/-- The gaps and values on fixed outputs. -/
def skipOf (out : T.shape.Pos × Draw → Node) (a : Node) (β : Beacons) (s : State) : ℕ := T.gap (out (T.input a β false s))
def valueOf (out : T.shape.Pos × Draw → Node) (a : Node) (β : Beacons) (s : State) : Node := out (T.input a β true s)
variable {out out' : T.shape.Pos × Draw → Node} {a pk : Node} {β : Beacons} {c : Candidate}
/-- The whole schedule. -/
abbrev whole (out : T.shape.Pos × Draw → Node) (a : Node) (β : Beacons) : List Candidate :=
  T.runI (T.skipOf out a β) (T.valueOf out a β) T.slots (T.start 0)
theorem schedule_eq (stop s) : T.schedule (M := Id) out a β stop s = T.runI (T.skipOf out a β) (T.valueOf out a β) stop s := rfl
theorem input_landed {k : ℕ} (h : T.lands s k = some t) (v) : T.input a β v ⟨t, s.spent⟩ = T.input a β v s := by
  have := T.lands_eq.1 h; have := T.ends_le s
  unfold input; dsimp only; rw [T.window_eq (s := s) (by omega) (by omega), T.epoch_eq (s := s) (by omega) (by omega)]
theorem candidate_iff : T.candidate (M := Id) out a β t = some c ↔ c.slot = t ∧ c.output = out (T.input a β true ⟨t, c.spent⟩) ∧
    ∃ s, T.Reach (T.skipOf out a β) (T.start (t / T.window)) s ∧ s.spent = c.spent ∧ T.lands s (T.skipOf out a β s) = some t := by
  show List.find? _ (T.runI ..) = _ ↔ _
  rw [find_of_mem (T.runI_sorted _), mem_runI]
  constructor
  · rintro ⟨⟨s, r, -, l, n, o⟩, rfl⟩; exact ⟨rfl, by rw [n, T.input_landed l]; exact o, s, r, n.symm, l⟩
  · rintro ⟨rfl, o, s, r, n, l⟩
    exact ⟨⟨s, r, by have := T.lands_eq.1 l; omega, l, n.symm, by rw [o, ← n, T.input_landed l]⟩, rfl⟩
theorem candidate_whole (h : t < T.slots) : T.candidate (M := Id) out a β t = some c ↔
    c ∈ T.whole out a β ∧ c.slot = t := by
  show List.find? _ (T.runI ..) = _ ↔ _
  rw [T.find_whole h, find_of_mem (T.runI_sorted _)]; rfl
theorem candidate_lt (h : T.candidate (M := Id) out a β t = some c) : c.spent < T.m := by
  obtain ⟨-, -, s, r, n, -⟩ := T.candidate_iff.1 h
  exact n ▸ r.good T T.places.1
/-- Passes up to a state of the first window read no later position. -/
theorem Reach.congr {skip' : State → ℕ} {w n : ℕ} {s' : State} (r : T.Reach skip (T.start w) s') (hw : s'.slot / T.window = w)
    (hn : s'.spent ≤ n) (e : ∀ s, s.slot / T.window = w → s.spent ≤ n → s.slot ≤ s'.slot → skip s = skip' s) :
    T.Reach skip' (T.start w) s' := by
  induction r with
  | refl => exact .refl
  | @step u r ih =>
    have l := T.later_next u (skip u)
    have : w ≤ u.slot / T.window := by
      have := Nat.div_le_div_right (c := T.window) r.le; rwa [T.start_window] at this
    have a : u.slot / T.window = w ∧ u.spent ≤ n := by unfold Later at l; omega
    rw [e u a.1 a.2 l.1.le]
    exact .step (ih a.1 a.2 fun s x y z => e s x y (z.trans l.1.le))
theorem candidate_congr {β' : Beacons} (h : T.candidate (M := Id) out a β t = some c)
    (e : ∀ s v, s.slot / T.window = t / T.window → s.spent ≤ c.spent → s.slot ≤ t → out (T.input a β v s) = out' (T.input a β' v s)) :
    T.candidate (M := Id) out' a β' t = some c := by
  obtain ⟨x, o, s, r, n, l⟩ := T.candidate_iff.1 h
  have k := T.lands_eq.1 l; have := T.ends_le s
  have w : s.slot / T.window = t / T.window := (T.window_eq (by omega) (by omega)).symm
  have e' (u : State) (x y z) : T.skipOf out a β u = T.skipOf out' a β' u := congrArg T.gap (e u false x y z)
  exact T.candidate_iff.2 ⟨x, o.trans (e _ _ rfl le_rfl le_rfl), s,
    r.congr T w n.le fun u x y z => e' u x y (by omega), n, e' s w n.le (by omega) ▸ l⟩
/-- The ticket first opens at the position n of the window w. -/
def Opens (pk : Node) (w n : ℕ) (π : Ticket) : Prop := let p := T.position w 0
  n < T.m ∧ top g p.1 π.2 ((hop g)^[p.2 + 1 + n] π.1) = pk ∧ ∀ i < n, top g p.1 π.2 ((hop g)^[p.2 + 1 + i] π.1) ≠ pk
theorem snd_add (w : ℕ) {n : ℕ} (h : n < T.m) : (T.position w n).2.val = (T.position w 0).2.val + n := by
  rw [T.position_snd w h, T.position_snd w T.places.1, Nat.add_zero]
theorem shown_input {w n : ℕ} (h : n < T.m) {π : Ticket} (hw : s.slot / T.window = w) (k : s.spent ≤ n) (v) :
    T.shown g pk (T.position w n) π (T.input a β v s) =
      ChainTree.output (M := Id) g T.shape pk (T.input a β v s).1 ((hop g)^[n - s.spent] π.1) (T.input a β v s).2 := by
  unfold shown; rw [ChainTree.down_eq]; congr 2
  show _ - (T.position _ _).2.val = _
  rw [hw, T.snd_add w h, T.snd_add w (k.trans_lt h)]; omega
theorem seek_opens {w n : ℕ} {π : Ticket} : seek (M := Id) g pk (T.position w 0).1 π.2 T.m 0
    (ChainTree.down (M := Id) g ((T.position w 0).2 + 1) π.1) = some n ↔ T.Opens g pk w n π := by
  simp only [seek_eq, ChainTree.down_eq, ← Function.iterate_add_apply, Nat.zero_add, Opens,
    fun i => Nat.add_comm i ((T.position w 0).2.val + 1)]
  exact ⟨fun ⟨i, a, e, b⟩ => e ▸ ⟨a, b⟩, fun ⟨a, b⟩ => ⟨n, a, rfl, b⟩⟩
/-- The point of the verifier's draw. -/
abbrev point (pk a : Node) (β : Beacons) (x : Node) (v : Bool) (s : State) : Point Node Node Draw :=
  .output pk (ix (T.input a β v s).1.1) (ix ((T.input a β v s).1.2 + 1)) x (T.input a β v s).2
theorem drawn_eq {w n : ℕ} {π : Ticket} (h : n < T.m) (s : State) (v) (hw : s.slot / T.window = w) (k : s.spent ≤ n) :
    g (T.point pk a β ((trailI g n π.1).getD s.spent π.1) v s) = T.shown g pk (T.position w n) π (T.input a β v s) := by
  rw [T.shown_input g h hw k, trail_getD g _ _ _ k]; rfl
/-- The states of a replay. -/
def Inside (t n : ℕ) (s : State) : Prop := (s.slot / T.window = t / T.window ∧ s.spent ≤ n) ∨ t < s.slot
theorem Inside.next {n k : ℕ} (hs : T.Inside t n s) (d : ¬ (s.spent = n ∧ T.lands s k ≠ none)) : T.Inside t n (T.next s k) := by
  have := T.lt_next s k
  refine hs.elim (fun hs => ?_) fun hs => .inr (by omega)
  have := T.lt_wends_of hs.1.symm; have := T.lt_ends s
  rcases T.next_cases s k with h | h | h <;> rw [h.1]
  · exact .inr (T.lt_wends_of hs.1.symm)
  · have := T.lands_eq.2 ⟨h.2.1, rfl⟩
    exact .inl ⟨(T.window_eq (by omega) h.2.2.1).trans hs.1, by simp_all; omega⟩
  · exact .inl ⟨(T.window_eq (by omega) h.2.2.1).trans hs.1, hs.2⟩
theorem inside_start (n : ℕ) : T.Inside t n (T.start (t / T.window)) := .inl ⟨T.start_window _, Nat.zero_le _⟩
theorem replay_drawn {n : ℕ} {π : Ticket} (h : n < T.m) :
    T.replay (M := Id) (fun s => T.gap (g (T.point pk a β ((trailI g n π.1).getD s.spent π.1) false s))) t n (T.start (t / T.window)) =
    T.replay (M := Id) (T.skipOf (T.shown g pk (T.position (t / T.window) n) π) a β) t n (T.start (t / T.window)) :=
  T.sim_replay Sim.equal _ _ (T.Inside t n) (fun _ _ hs d => hs.next T d) (fun s hs l => by
    have hs := hs.resolve_right (by omega)
    exact congrArg T.gap (T.drawn_eq g h s false hs.1 hs.2)) _ (T.inside_start n)
theorem verify_iff {t : Fin T.slots} {r π y} : T.verify (M := Id) g pk a β t r π = some y ↔
    T.allows r ∧ π.2.length = T.h ∧ T.admits r y ∧ ∃ n, T.Opens g pk (t / T.window) n π ∧
      T.candidate (M := Id) (T.shown g pk (T.position (t / T.window) n) π) a β t = some ⟨t, n, y⟩ := by
  have sk {n} := T.seek_opens g (pk := pk) (w := t / T.window) (n := n) (π := π)
  unfold verify; dsimp only
  split_ifs with c
  · show (match seek (M := Id) g pk _ π.2 T.m 0 (ChainTree.down (M := Id) g _ π.1) with | none => _ | some n => _) = _ ↔ _
    split
    · next e => exact ⟨nofun, fun ⟨_, _, _, n, h, _⟩ => by rw [sk.2 h] at e; cases e⟩
    · next n e =>
      have hn := sk.1 e
      show (if Id.run (T.replay (M := Id) _ t n _) = true then (if T.admits r (ChainTree.output (M := Id) g T.shape pk _ _ _) then some _ else none)
        else none) = _ ↔ _
      erw [show T.gapQuick = T.gap from funext T.gapQuick_eq, T.replay_drawn g hn.1,
        show ChainTree.output (M := Id) g T.shape pk _ _ _ = _ from T.drawn_eq g (pk := pk) (a := a) (β := β) (π := π) hn.1 ⟨t, n⟩ true rfl le_rfl]
      constructor
      · intro h
        split_ifs at h with d d'
        cases h
        exact ⟨c.1, c.2, d', n, hn, T.candidate_iff.2 ⟨rfl, rfl, (T.replay_iff (T.start_window _).ge).1 d⟩⟩
      · rintro ⟨-, -, d, n', hn', h⟩
        cases (sk.2 hn').symm.trans e
        obtain ⟨-, o, k⟩ := T.candidate_iff.1 h
        dsimp only at o k; subst o
        exact (if_pos ((T.replay_iff (T.start_window _).ge).2 k)).trans (if_pos d)
  · exact ⟨nofun, fun h => (c ⟨h.1, h.2.1⟩).elim⟩
theorem claim_iff {seed} {t : Fin T.slots} {r π y} : T.claim (M := Id) g seed pk a β t r = some (y, π) ↔
    T.allows r ∧ T.admits r y ∧ ∃ n, T.candidate (M := Id) (T.outputs (M := Id) g seed pk) a β t = some ⟨t, n, y⟩ ∧
      π = ChainTree.prove (M := Id) g T.shape seed (T.position (t / T.window) n) := by
  unfold claim
  show (match T.candidate (M := Id) (T.outputs (M := Id) g seed pk) a β t with | some c => _ | none => _) = _ ↔ _
  split
  · next c e =>
    have := (T.candidate_iff.1 e).1
    obtain ⟨u, n, z⟩ := c; cases this
    rw [e]
    split_ifs with d
    · exact ⟨fun h => by cases h; exact ⟨d.1, d.2, n, rfl, rfl⟩, fun ⟨_, _, _, h, k⟩ => by cases h; cases k; rfl⟩
    · exact ⟨nofun, fun ⟨x, y, _, h, _⟩ => by cases h; exact (d ⟨x, y⟩).elim⟩
  · next e => rw [e]; exact ⟨nofun, nofun⟩
end Terms
end Vrf.Hash.Lottery

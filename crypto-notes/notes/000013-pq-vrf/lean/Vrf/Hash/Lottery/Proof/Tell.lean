import Vrf.Hash.Bias.Proof.Trees
import Vrf.Hash.Lottery.Proof.Fixed
import Vrf.Hash.Lottery.Statement.Games
/-! # A verifier that tells the outputs it reads -/
noncomputable section
namespace Vrf.Hash.Lottery.Terms
open Common Quantum.Textbook Vrf.Hash.Bias
variable (T : Terms)
section Monads
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M']
/-- The states of a replay, with their draws. -/
def told (out : State → M Node) (t last : ℕ) (s : State) : M (List (State × Node)) :=
  if s.slot ≤ t then do
    let y ← out s
    if s.spent = last ∧ T.lands s (T.gap y) ≠ none then pure [(s, y)] else ((s, y) :: ·) <$> told out t last (T.next s (T.gap y))
  else pure []
termination_by t + 1 - s.slot
decreasing_by have := T.lt_next s (T.gap y); omega
def tell (H : Point Node Node Draw → M Node) (pk a : Node) (β : Beacons) (t : ℕ) (π : Ticket) :
    M (List ((T.shape.Pos × Draw) × Node)) :=
  if π.2.length = T.h then do
    match ← ChainTree.down H ((T.position (t / T.window) 0).2 + 1) π.1 >>= seek H pk (T.position (t / T.window) 0).1 π.2 T.m 0 with
    | none => pure []
    | some n => if n < T.m then do
        let xs ← trail H n π.1
        let l ← T.told (fun s => H (T.point pk a β (xs.getD s.spent π.1) false s)) t n (T.start (t / T.window))
        let y ← H (T.point pk a β (xs.getD n π.1) true ⟨t, n⟩)
        pure ((T.input a β true ⟨t, n⟩, y) :: l.map fun z => (T.input a β false z.1, z.2)) else pure []
  else pure []
variable [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
theorem sim_told {out out'} (h : ∀ s, S.rel (out s) (out' s)) (t last s) :
    S.rel (T.told (M := M) out t last s) (T.told (M := M') out' t last s) := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ n ih =>
  rw [told, told]
  split_ifs with c
  · exact S.bind (h s) fun y => S.ite (S.pure _) (S.map _ (ih _ (by have := T.lt_next s (T.gap y); omega) _ rfl))
  · exact S.pure _
theorem sim_tell {H H'} (h : ∀ x, S.rel (H x) (H' x)) (pk a β t π) :
    S.rel (T.tell (M := M) H pk a β t π) (T.tell (M := M') H' pk a β t π) := by
  refine S.ite (S.bind (S.bind (ChainTree.sim_down S h ..) fun _ => sim_seek S h ..) fun n => ?_) (S.pure _)
  cases n with
  | none => exact S.pure _
  | some n => exact S.ite (S.bind (sim_trail S h ..) fun _ => S.bind (T.sim_told S (fun _ => h _) ..) fun _ =>
      S.bind (h _) fun _ => S.pure _) (S.pure _)
end Monads

variable (g : Fn) {t n : ℕ} {s : State} {pk a : Node} {β : Beacons} {π : Ticket}
theorem told_spec {P : Type} (out : State → Log P Node) (hs : T.Inside t n s) :
    ∀ z ∈ (T.told out t n s).1, (out z.1).2 ⊆ (T.told out t n s).2 ∧ z.2 = (out z.1).1 ∧ z.1.slot ≤ t ∧ T.Inside t n z.1 := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ k ih =>
  rw [told]
  split_ifs with c
  · rw [Log.bind_fst, Log.bind_snd]
    split_ifs with d
    · intro z hz; cases List.mem_singleton.1 hz; exact ⟨List.subset_append_left .., rfl, c, hs⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨List.subset_append_left .., rfl, c, hs⟩
      · have := ih _ (by have := T.lt_next s (T.gap (out s).1); omega) (hs.next T d) rfl z hz
        exact ⟨by rw [Log.map_snd]; exact List.Subset.trans this.1 (List.subset_append_right ..), this.2⟩
  · exact fun _ h => nomatch h
abbrev toldI (out : State → Node) (t n : ℕ) (s : State) : List (State × Node) := T.told (M := Id) out t n s
theorem replay_told {out : State → Node} {skip : State → ℕ} (h : ∀ z ∈ T.toldI out t n s, skip z.1 = T.gap z.2) :
    T.replay (M := Id) skip t n s = T.replay (M := Id) (fun s => T.gap (out s)) t n s := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ k ih =>
  rw [replay, replay]
  rw [toldI, told] at h
  split_ifs at h ⊢ with c
  · replace h : ∀ z ∈ (if s.spent = n ∧ T.lands s (T.gap (out s)) ≠ none then [(s, out s)] else
        (s, out s) :: T.toldI out t n (T.next s (T.gap (out s)))), skip z.1 = T.gap z.2 := h
    have e : skip s = T.gap (out s) := h (s, out s) (by split_ifs <;> simp)
    show (if s.spent = n ∧ T.lands s (skip s) ≠ none then _ else T.replay (M := Id) _ _ _ (T.next s (skip s))) =
      if s.spent = n ∧ T.lands s (T.gap (out s)) ≠ none then _ else T.replay (M := Id) _ _ _ (T.next s (T.gap (out s)))
    rw [e]
    split_ifs at h ⊢ with d
    · rfl
    · exact ih _ (by have := T.lt_next s (T.gap (out s)); omega) (fun z hz => h z (List.mem_cons_of_mem _ hz)) rfl
  · rfl
abbrev tellI (pk a : Node) (β : Beacons) (t : ℕ) (π : Ticket) : List ((T.shape.Pos × Draw) × Node) := T.tell (M := Id) g pk a β t π
/-- Each function that fits the told outputs has the accepted output in its schedule. -/
theorem tell_fits {t : Fin T.slots} {r y} (h : T.verify (M := Id) g pk a β t r π = some y) (G : T.shape.Pos × Draw → Node)
    (hG : ∀ z ∈ T.tellI g pk a β t π, G z.1 = z.2) : ∃ n, T.candidate (M := Id) G a β t = some ⟨t, n, y⟩ := by
  obtain ⟨-, l, -, n, o, c⟩ := (T.verify_iff g).1 h
  have e : T.tellI g pk a β t π = (T.input a β true ⟨t, n⟩, g (T.point pk a β ((trailI g n π.1).getD n π.1) true ⟨t, n⟩)) ::
      (T.toldI (fun s => g (T.point pk a β ((trailI g n π.1).getD s.spent π.1) false s)) t n (T.start (t / T.window))).map
        fun z => (T.input a β false z.1, z.2) := by
    unfold tellI tell; rw [if_pos l]
    show (match seek (M := Id) g pk _ π.2 T.m 0 (ChainTree.down (M := Id) g _ π.1) with | none => _ | some n => _) = _
    rw [(T.seek_opens g).2 o]; exact if_pos o.1
  rw [e] at hG
  obtain ⟨-, v, k⟩ := T.candidate_iff.1 c
  refine ⟨n, T.candidate_iff.2 ⟨rfl, ?_, (T.replay_iff (T.start_window _).ge).1 ?_⟩⟩
  · exact v.trans ((T.drawn_eq g o.1 ⟨t, n⟩ true rfl le_rfl).symm.trans (hG _ List.mem_cons_self).symm)
  · rw [T.replay_told fun z hz => congrArg T.gap (hG _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hz))), T.replay_drawn g o.1]
    exact (T.replay_iff (T.start_window _).ge).2 k
theorem tell_spec (ht : t < T.slots) : let u := T.tell (noted g) pk a β t π
    ∀ z ∈ u.1, ∃ v s x, s.slot < T.slots ∧ z.1 = T.input a β v s ∧ T.point pk a β x v s ∈ u.2 ∧ g (T.point pk a β x v s) = z.2 ∧
      ChainTree.opens (M := Id) g T.shape pk z.1.1 (x, π.2) = true ∧ (ChainTree.root (noted g) T.shape z.1.1 (x, π.2)).2 ⊆ u.2 := by
  unfold tell; dsimp only
  split_ifs with l
  swap; · simp
  have sf : (ChainTree.down (noted g) ((T.position (t / T.window) 0).2 + 1) π.1 >>= seek (noted g) pk (T.position (t / T.window) 0).1 π.2 T.m 0).1 =
      seek (M := Id) g pk (T.position (t / T.window) 0).1 π.2 T.m 0 (ChainTree.down (M := Id) g ((T.position (t / T.window) 0).2 + 1) π.1) :=
    (Sim.value _).bind (ChainTree.sim_down (Sim.value _) (fun _ => rfl) ..) fun _ => sim_seek (Sim.value _) (fun _ => rfl) ..
  rw [Log.bind_fst, Log.bind_snd, sf]
  cases e : seek (M := Id) g pk (T.position (t / T.window) 0).1 π.2 T.m 0 (ChainTree.down (M := Id) g ((T.position (t / T.window) 0).2 + 1) π.1) with
  | none => simp
  | some n =>
    have o := (T.seek_opens g).1 e
    have tf : (trail (noted g) n π.1).1 = trailI g n π.1 := sim_trail (Sim.value _) (fun _ => rfl) ..
    have op (s : State) (v) (hw : s.slot / T.window = t / T.window) (k : s.spent ≤ n) :
        ChainTree.opens (M := Id) g T.shape pk (T.input a β v s).1 ((trailI g n π.1).getD s.spent π.1, π.2) = true ∧
        (ChainTree.root (noted g) T.shape (T.input a β v s).1 ((trailI g n π.1).getD s.spent π.1, π.2)).2 ⊆
          T.found g pk (t / T.window) π := by
      rw [trail_getD g _ _ _ k, show (T.input a β v s).1 = T.position (t / T.window) s.spent by rw [← hw]; rfl]
      exact ⟨T.opens_of g o l k, T.root_found g o k⟩
    dsimp only
    rw [if_pos o.1]
    simp only [Log.bind_fst, Log.bind_snd, tf, noted_fst, noted_snd, Log.pure_fst, Log.pure_snd]
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · have := op ⟨t, n⟩ true rfl le_rfl
      exact ⟨true, ⟨t, n⟩, _, ht, rfl, by simp, rfl, this.1, List.Subset.trans this.2 (List.subset_append_left ..)⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨x1, x2, x3, x4⟩ := T.told_spec _ (T.inside_start n) u hu
      have x4 := x4.resolve_right (by omega)
      have := op u.1 false x4.1 x4.2
      exact ⟨false, u.1, _, by omega, rfl, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (x1 List.mem_cons_self))), x2.symm, this.1, List.Subset.trans this.2 (List.subset_append_left ..)⟩

variable {X : Type} (e : Point Node Node Draw ↪ X)
theorem plain_map {α β : Type} {p : Program X Node α} {n} (h : Law.Plain (fun _ => true) p n) (f : α → β) :
    Law.Plain (fun _ => true) (f <$> p) n := h.bind (b := 0) fun _ => trivial
theorem plain_seek (pk c path k n x) : Law.Plain (fun _ => true) (seek (oracle e) pk c path k n x) (k * (path.length + 1)) := by
  induction k generalizing n x with
  | zero => trivial
  | succ k ih =>
    refine ((plain_climb (fun _ _ _ _ => plain_oracle e _) 0 c x path).bind (b := 1 + k * (path.length + 1)) fun y => ?_).mono
      (le_of_eq (by ring))
    split
    · trivial
    · exact (plain_oracle e _).bind fun _ => ih ..
theorem plain_trail (n x) : Law.Plain (fun _ => true) (trail (oracle e) n x) n := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => exact ((plain_oracle e _).bind fun _ => plain_map (ih _) _).mono (by omega)
theorem plain_told (pt : State → Point Node Node Draw) (t n s) :
    Law.Plain (fun _ => true) (T.told (fun s => oracle e (pt s)) t n s) (t + 1 - s.slot) := by
  induction hn : t + 1 - s.slot using Nat.strong_induction_on generalizing s with | _ k ih =>
  rw [told]
  split_ifs with c
  · refine ((plain_oracle e _).bind (b := k - 1) fun y => ?_).mono (by omega)
    have := T.lt_next s (T.gap y)
    split_ifs
    · trivial
    · exact (plain_map (ih _ (by omega) _ rfl) _).mono (by omega)
  · trivial
theorem plain_tell (pk a β t π) : Law.Plain (fun _ => true) (T.tell (oracle e) pk a β t π) T.checks := by
  unfold tell
  split_ifs with l
  swap; · trivial
  have := (T.position (t / T.window) 0).2.2
  refine (((plain_walk (fun _ _ => plain_oracle e _) ..).bind fun _ => plain_seek e ..).bind (b := T.m + (T.window + 1)) fun n => ?_).mono
    (by rw [l, checks]; nlinarith)
  cases n with
  | none => trivial
  | some n =>
    dsimp only
    split_ifs with k
    swap; · trivial
    have := T.lt_wends ⟨t, 0⟩
    refine ((plain_trail e ..).bind fun _ => (T.plain_told e ..).bind fun _ => plain_map (plain_oracle e _) _).mono ?_
    simp only [wends, add_mul, start_slot] at *; omega
theorem checks_tell {Lab : Type} {place : Lab → Option (Node × T.shape.Pos × Draw)} (f : T.shape.Pos × Draw → Lab) (ht : t < T.slots)
    (h : ∀ v (s : State), s.slot < T.slots → place (f (T.input a β v s)) = some (pk, T.input a β v s)) :
    (chainPaths e T.shape).Checks T.checks place (List.map (Prod.map f id) <$> T.tell (oracle e) pk a β t π) := by
  refine Paths.Checks.relabel (place := place ∘ f) ⟨_, fun _ => rfl, T.plain_tell e .., fun H L U r z hz => ?_⟩ f fun _ => rfl
  have := T.sim_tell (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) pk a β t π
  cases (show _ = _ from this).symm.trans r
  obtain ⟨v, s, x, k, e1, m, y, o, sub⟩ := T.tell_spec (H ∘ e) ht z hz
  have ro := ChainTree.sim_opens (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) T.shape pk z.1.1 (x, π.2)
  have rv : (ChainTree.opens (noted (H ∘ e)) T.shape pk z.1.1 (x, π.2)).1 = true :=
    (ChainTree.sim_opens (Sim.value _) (fun _ => rfl) ..).trans o
  refine ⟨(pk, z.1), by rw [e1]; exact h v s k, x, _, by rw [e1]; exact List.mem_map_of_mem m, by rw [← y, e1]; rfl,
    ⟨π.2, (show _ = _ from ro).trans (by rw [rv])⟩, fun p hp _ => List.map_subset _ (fun q hq => sub ?_) hp⟩
  unfold ChainTree.opens at hq
  split_ifs at hq
  · simpa using hq
  · cases hq
end Vrf.Hash.Lottery.Terms

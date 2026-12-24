import Vrf.Hash.Graph.Proof.Predict
/-! # The requests of the thief and of the follower's spy are due in turn -/
namespace Vrf.Hash.Graph
variable {N : ℕ} {clock : Fin N → ℕ} {js : List (Fin N)} {E ι : Type}

theorem mem_schedule {n a} : a ∈ schedule clock js n ↔ (∃ j ∈ js, clock j ≤ n ∧ a = .prove j) ∨ ∃ m < n, a = .tick m := by
  induction n with
  | zero => simp [schedule, eq_comm, and_assoc]
  | succ n ih =>
    simp only [schedule, List.mem_append, ih, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ((⟨j, m, l, e⟩ | ⟨m, l, e⟩) | e | ⟨j, ⟨m, l⟩, e⟩)
      exacts [.inl ⟨j, m, by omega, e⟩, .inr ⟨m, by omega, e⟩, .inr ⟨n, by omega, e⟩, .inl ⟨j, m, l.le, e.symm⟩]
    · rintro (⟨j, m, l, e⟩ | ⟨m, l, e⟩)
      · exact l.eq_or_lt.elim (fun q => .inr (.inr ⟨j, ⟨m, q⟩, e.symm⟩)) fun q => .inl (.inl ⟨j, m, by omega, e⟩)
      · exact (Nat.le_of_lt_succ l).eq_or_lt.elim (fun q => .inr (.inl (q ▸ e))) fun q => .inl (.inr ⟨m, q, e⟩)
theorem timely_proves {h} (l : List (Fin N)) (t : Timely (fun h a => ticks h = a.period clock) h) (c : ∀ j ∈ l, clock j = ticks h) :
    Timely (fun h a => ticks h = a.period clock) (l.map .prove ++ h) ∧ ticks (l.map .prove ++ h) = ticks h := by
  induction l with
  | nil => exact ⟨t, rfl⟩
  | cons j l ih =>
    obtain ⟨a, b⟩ := ih fun j m => c j (.tail _ m)
    exact ⟨⟨b.trans (c j (.head _)).symm, a⟩, b⟩
theorem timely_schedule (n) : Timely (fun h a => ticks h = a.period clock) (schedule clock js n).reverse ∧
    ticks (schedule clock js n).reverse = n := by
  induction n with
  | zero =>
    have := timely_proves (clock := clock) (h := []) (js.filter (clock · = 0)).reverse trivial (by simp [ticks])
    rwa [List.append_nil, List.map_reverse] at this
  | succ n ih =>
    have e : ticks (.tick n :: (schedule clock js n).reverse) = n + 1 :=
      (List.countP_cons_of_pos rfl).trans (congrArg (· + 1) ih.2)
    have := timely_proves (h := .tick n :: (schedule clock js n).reverse) (js.filter (clock · = n + 1)).reverse
      ⟨ih.2, ih.1⟩ (by simp [e])
    rw [e, List.map_reverse] at this
    simpa [schedule] using this
theorem schedule_length (n) : (schedule clock js n).length ≤ js.length + n := by
  have (n : ℕ) : (schedule clock js n).length = js.countP (clock · ≤ n) + n := by
    induction n with
    | zero => simp [schedule, List.countP_eq_length_filter]
    | succ n ih =>
      have : js.countP (clock · ≤ n + 1) = js.countP (clock · ≤ n) + js.countP (clock · = n + 1) := by
        clear ih
        induction js with
        | nil => rfl
        | cons j l ih => simp only [List.countP_cons, ih, decide_eq_true_eq]; split_ifs <;> omega
      simp only [schedule, List.length_append, List.length_cons, List.length_map, ih, this, ← List.countP_eq_length_filter]; omega
  rw [this]; exact Nat.add_le_add_right List.countP_le_length _

theorem timely_turns (earlier : List E) {ρ} (js : List ι) (l : js.length ≤ ρ) :
    Timely (inTurn earlier ρ) (earlier.map Sum.inl ++ js.map Sum.inr).reverse := by
  induction js using List.reverseRecOn with
  | nil =>
    have (p : List E) (h : p <+: earlier) : Timely (inTurn (ι := ι) earlier ρ) (p.map Sum.inl).reverse := by
      induction p using List.reverseRecOn with
      | nil => trivial
      | append_singleton p a ih =>
        rw [List.map_append, List.reverse_append]
        exact ⟨by simpa [inTurn] using h.map Sum.inl, ih ((List.prefix_append ..).trans h)⟩
    simpa using this earlier List.prefix_rfl
  | append_singleton js j ih =>
    rw [List.map_append, ← List.append_assoc, List.reverse_append]
    rw [List.length_append] at l
    exact ⟨⟨js, l, List.reverse_reverse _⟩, ih (by omega)⟩
end Vrf.Hash.Graph

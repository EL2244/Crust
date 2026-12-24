import PrunedLedger.Caches
import PrunedLedger.SupplyLists
/-! A nullifier is listed only under the key of a listed note. So the lists can be clean for a hash whose nullifier
φ(χ, f) is a last block, which under a chosen χ repeats other hashes. -/
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {dc : Nat} {D D' : List Call}
variable (H D) in
/-- each nullifier in D has the key mk of a note, and D lists the call that gives this key -/
def Keyed : Prop := ∀ a, (Tag.nf, a) ∈ D → ∃ (N : Full Nat) (f : Nat), a = [N.mk' H, f] ∧ (Tag.mk, [N.nk, N.ak, N.rcm, N.ψ]) ∈ D
theorem Keyed.of_none (h : ∀ a, (Tag.nf, a) ∉ D) : Keyed H D := fun a m => (h a m).elim
theorem Keyed.append (h : Keyed H D) (h' : Keyed H D') : Keyed H (D ++ D') := fun a m =>
  (List.mem_append.1 m).elim (fun m => let ⟨N, f, e, k⟩ := h a m; ⟨N, f, e, List.mem_append_left _ k⟩)
    fun m => let ⟨N, f, e, k⟩ := h' a m; ⟨N, f, e, List.mem_append_right _ k⟩
theorem Keyed.cons {t b} (n : t ≠ Tag.nf) (h : Keyed H D) : Keyed H ((t, b) :: D) :=
  (Keyed.of_none (D := [(t, b)]) fun _ m => n (Prod.mk.inj (List.mem_singleton.1 m)).1.symm).append h
theorem Keyed.flat {α} {l : List α} {g : α → List Call} (h : ∀ x ∈ l, Keyed H (g x)) : Keyed H (l.flatMap g) := fun a m =>
  let ⟨x, i, m⟩ := List.mem_flatMap.1 m; let ⟨N, f, e, k⟩ := h x i a m; ⟨N, f, e, List.mem_flatMap.2 ⟨x, i, k⟩⟩
theorem Keyed.tail {t b} (n : t ≠ Tag.mk) (h : Keyed H ((t, b) :: D)) : Keyed H D := fun a m =>
  let ⟨N, f, e, k⟩ := h a (.tail _ m); ⟨N, f, e, (List.mem_cons.1 k).resolve_left fun q => n (Prod.mk.inj q).1.symm⟩
theorem no_tree {t a} (n : t ≠ .nf) : ∀ {d l}, (Tag.nf, a) ∈ treeCalls H t d l ↔ False
  | 0, [] | _ + 1, [] | 0, _ :: _ => by simp [treeCalls]
  | _ + 1, _ :: _ => by rw [treeCalls]; simp only [List.mem_cons, List.mem_append, no_tree n, Prod.mk.injEq, n.symm]; simp
theorem no_climb {t a} (n : t ≠ .nf) : ∀ {π x}, (Tag.nf, a) ∈ climbCalls H t x π ↔ False
  | [], _ => by simp [climbCalls]
  | _ :: _, _ => by simp [climbCalls, no_climb n, n.symm]
theorem no_trail {a ω} : ∀ {l f}, (Tag.nf, a) ∈ trailCalls H ω f l ↔ False
  | [], _ => by simp [trailCalls]
  | _ :: _, _ => by simp [trailCalls, no_trail]
theorem no_fact {a} {x : Fact} : (Tag.nf, a) ∈ x.calls ↔ False := by cases x <;> simp [Fact.calls]
theorem no_child {a} {o : Child} : (Tag.nf, a) ∈ o.calls H ↔ False := by simp [Child.calls, no_fact, no_climb]
theorem no_lift {a} {l : Lift} : (Tag.nf, a) ∈ l.calls H ↔ False := by simp [Lift.calls, no_climb]
/-- **a step on caches lists no nullifier** -/
theorem CStep.no_nf (s : CStep) (a) : (Tag.nf, a) ∉ s.calls H dc := by
  have m : ∀ {x : Fact} {st l}, (Tag.nf, a) ∈ x.more H st l ↔ False := fun {x _ _} => by cases x <;> simp [Fact.more, no_trail]
  cases s with
  | bind o fs =>
    simp only [CStep.calls, Cache.calls, List.mem_append, List.mem_cons, List.mem_flatMap, no_fact, no_child, not_or]
    refine ⟨by simp [no_tree], not_false, fun ⟨x, _, q⟩ => ?_⟩
    obtain ⟨_ | _ | _, _⟩ := x <;> simp [no_trail] at q
  | _ => simp [CStep.calls, Cache.calls, PrunedLedger.Read.calls, no_tree, no_climb, no_fact, no_child, no_lift, m]
theorem keyed_full (N : Full Nat) (fs) : Keyed H (N.calls H fs) := fun a m => by
  simp [Full.calls, Note.calls, Tri.calls] at m
  obtain ⟨f, -, e⟩ := m
  exact ⟨N, f, e.symm, by simp [Full.calls]⟩
theorem keyed_wit (P x) (w : Wit) : Keyed H (w.calls P H x) := by
  have acts : Keyed H (w.acts.flatMap (·.calls H w.ρ [x.e, x.e + 1])) := .flat fun y _ => by
    cases y; exacts [.cons nofun (keyed_full _ _), .of_none (by simp [Act.calls, Tri.calls])]
  intro a m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨N, f, e, k⟩ := (Keyed.of_none fun a => by
      split <;> split <;> simp [Opening.calls, Tri.calls]).append acts a m
    exact ⟨N, f, e, List.mem_append_left _ k⟩
  · obtain ⟨s, i, m⟩ := List.mem_flatMap.1 m
    simp [Evid.calls, no_climb] at m
    obtain ⟨r, -, e⟩ := m
    obtain ⟨y, j, q⟩ := List.mem_filterMap.1 (List.of_mem_zip i).1
    cases y with
    | out => cases q
    | spend N θ =>
      obtain rfl := Option.some.inj q
      exact ⟨_, _, e, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, j, by simp [Act.calls, Full.calls]⟩))⟩
theorem keyed_an (ch) : Keyed H (anCalls T H ch) := .of_none fun a => by
  simp [anCalls, anchorCalls, forestCalls, no_tree]
theorem keyed_form (P ch) (Y : WForm) : Keyed H (formCalls T H P ch Y) :=
  ((((Keyed.of_none (by simp [Eff.calls])).append (.flat fun _ _ => keyed_wit _ _ _)).append (.of_none (by simp))).append
    (.flat fun _ _ => keyed_full _ _)).append (.of_none (by simp))
theorem keyed_calls (ch : WChain) : Keyed H (calls T H ch) := (keyed_an _).append (.flat fun _ _ => keyed_form _ _ _)
end PrunedLedger.M

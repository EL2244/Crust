import SpnFromLpn.Keyed.Circuit

/-!
# Reordering gates

Gates on different wires commute. So the gates of a circuit may be listed in any order that does not exchange two gates
with a common wire.
-/

noncomputable section
namespace SpnFromLpn.Belt
open Complexity

variable {V W ι : Type}

/-- `w` is one of the three wires of the gate. -/
def Uses (g : KeyedGate W) (w : W) : Prop := g.fst = w ∨ g.snd = w ∨ g.target = w

theorem uses_map {g : KeyedGate V} {f : V → W} {w : W} : Uses (g.map f) w ↔ ∃ v, Uses g v ∧ f v = w := by
  constructor
  · rintro (h | h | h)
    exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr (.inl rfl), h⟩, ⟨_, .inr (.inr rfl), h⟩]
  · rintro ⟨v, h, rfl⟩
    exact h.imp (congrArg f) (Or.imp (congrArg f) (congrArg f))

/-- The two gates have no wire in common. -/
def Apart (g g' : KeyedGate W) : Prop := ∀ w, Uses g w → ¬Uses g' w

theorem Apart.commute {g g' : KeyedGate W} (h : Apart g g') : Commute (law g.perm) (law g'.perm) := by
  classical
  refine commute_of_support fun a ha b hb => ?_
  obtain ⟨k, rfl⟩ := mem_support_law.1 ha
  obtain ⟨k', rfl⟩ := mem_support_law.1 hb
  have h₁ : g.fst ≠ g'.target := fun e => h _ (.inl e) (.inr (.inr rfl))
  have h₂ : g.snd ≠ g'.target := fun e => h _ (.inr (.inl e)) (.inr (.inr rfl))
  have h₃ : g'.fst ≠ g.target := fun e => h _ (.inr (.inr rfl)) (.inl e)
  have h₄ : g'.snd ≠ g.target := fun e => h _ (.inr (.inr rfl)) (.inr (.inl e))
  refine Equiv.ext fun x => funext fun w => ?_
  simp only [Equiv.Perm.mul_apply, KeyedGate.perm_apply, h₁, h₂, h₃, h₄, and_false, ite_false, add_zero]
  exact add_right_comm ..

/-- A gate may be moved to the front, past gates on other wires. -/
theorem run_append_cons {g : KeyedGate W} {c : KeyedCircuit W} (h : ∀ g' ∈ c, Apart g g') (d : KeyedCircuit W) :
    run (c ++ g :: d) = run (g :: (c ++ d)) := by
  induction c with
  | nil => rfl
  | cons g' c ih =>
    simp only [List.cons_append, run_cons, ih fun _ hg => h _ (List.mem_cons_of_mem _ hg), mul_assoc]
    rw [(h g' List.mem_cons_self).commute.eq]

/-- The same gates, sorted in two ways, compute the same, if the two orders disagree only about gates that are apart. -/
theorem run_eq_of_perm (gate : ι → KeyedGate W) {r r' : ι → ι → Prop}
    (apart : ∀ a b, r a b → r' b a → Apart (gate a) (gate b)) {l l' : List ι} (perm : l.Perm l') (hl : l.Pairwise r)
    (hl' : l'.Pairwise r') : run (l.map gate) = run (l'.map gate) := by
  induction hl generalizing l' with
  | nil => rw [perm.nil_eq]
  | @cons a l first _ ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (perm.subset List.mem_cons_self)
    have rest : l.Perm (s ++ t) := (perm.trans List.perm_middle).cons_inv
    have passed : ∀ g ∈ s.map gate, Apart (gate a) g := List.forall_mem_map.2 fun b hb =>
      apart a b (first b (rest.symm.subset (List.mem_append_left _ hb)))
        ((List.pairwise_append.1 hl').2.2 b hb a List.mem_cons_self)
    rw [List.map_append, List.map_cons, List.map_cons, run_append_cons passed, run_cons, run_cons, ← List.map_append,
      ih rest (hl'.sublist (by simp))]

end SpnFromLpn.Belt

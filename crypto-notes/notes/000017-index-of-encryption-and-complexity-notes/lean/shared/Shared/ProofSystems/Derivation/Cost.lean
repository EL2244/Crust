import Shared.ProofSystems.Derivation.Basic
/-!
# Building derivations of bounded size

Each line has a `weight`: 1 if lines are counted, or its number of symbols or monomials.
-/
namespace ProofSystems
variable {Line Line' : Type} {R : List Line → Line → Prop} {weight : Line → Nat} {given : List Line} {l p q : Line} {a b : Nat}

/-- Any derivation that contains the lines `given` can be continued to `l` by lines of total weight at most `cost`. -/
def DerivableAtCost (R : List Line → Line → Prop) (weight : Line → Nat) (given : List Line) (l : Line) (cost : Nat) : Prop :=
  ∀ old, Derivation R old → given ⊆ old →
    ∃ new, Derivation R new ∧ old ⊆ new ∧ l ∈ new ∧ (new.map weight).sum ≤ (old.map weight).sum + cost

namespace DerivableAtCost

theorem of_mem (h : l ∈ given) : DerivableAtCost R weight given l 0 :=
  fun old hd hs => ⟨old, hd, List.Subset.refl _, hs h, Nat.le_refl _⟩

theorem mono (h : DerivableAtCost R weight given l a) (hab : a ≤ b) : DerivableAtCost R weight given l b :=
  fun old hd hs => (h old hd hs).imp fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, by omega⟩

theorem infer {ps : List Line} (hr : R ps l) (hps : ps ⊆ given) : DerivableAtCost R weight given l (weight l) :=
  fun old hd hs => ⟨l :: old, hd.cons hr (hps.trans hs), by simp, .head _, by simp; omega⟩

/-- A derived line can be used any number of times, and is paid for once. -/
theorem cut (hp : DerivableAtCost R weight given p a) (hl : DerivableAtCost R weight (p :: given) l b) :
    DerivableAtCost R weight given l (a + b) := by
  intro old hd hs
  obtain ⟨mid, hmid, hsub, hmem, hw⟩ := hp old hd hs
  obtain ⟨new, hnew, hsub', hmem', hw'⟩ := hl mid hmid (List.cons_subset.2 ⟨hmem, hs.trans hsub⟩)
  exact ⟨new, hnew, hsub.trans hsub', hmem', by omega⟩

theorem weaken {more : List Line} (h : DerivableAtCost R weight given l a) (hs : given ⊆ more) :
    DerivableAtCost R weight more l a :=
  fun old hd hmore => h old hd (hs.trans hmore)

theorem infer₀ (hr : R [] l) : DerivableAtCost R weight given l (weight l) := infer hr (by simp)

theorem infer₁ (hr : R [p] l) (hp : DerivableAtCost R weight given p a) : DerivableAtCost R weight given l (a + weight l) :=
  hp.cut (infer hr (by simp))

theorem infer₂ (hr : R [p, q] l) (hp : DerivableAtCost R weight given p a) (hq : DerivableAtCost R weight given q b) :
    DerivableAtCost R weight given l (a + (b + weight l)) :=
  hp.cut ((hq.weaken (by simp)).cut (infer hr (by simp)))

end DerivableAtCost

/-- If each inference of one system can be imitated in another at cost `c`, then a derivation can be imitated at `c` times
its length. -/
theorem Derivation.simulate_cost {S : List Line' → Line' → Prop} {lines : List Line'} (h : Derivation S lines)
    (f : Line' → Line) {c : Nat} (step : ∀ ps l, S ps l → DerivableAtCost R weight (ps.map f) (f l) c) :
    ∃ new, Derivation R new ∧ lines.map f ⊆ new ∧ (new.map weight).sum ≤ c * lines.length := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | cons _ hr hs ih =>
    obtain ⟨old, hold, hmem, hw⟩ := ih
    obtain ⟨new, hnew, hsub, hl, hw'⟩ := step _ _ hr old hold ((List.map_subset f hs).trans hmem)
    refine ⟨new, hnew, List.cons_subset.2 ⟨hl, hmem.trans hsub⟩, ?_⟩
    rw [List.length_cons, Nat.mul_succ]; omega

theorem sum_map_one (lines : List Line) : (lines.map fun _ => 1).sum = lines.length := by
  induction lines with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

end ProofSystems

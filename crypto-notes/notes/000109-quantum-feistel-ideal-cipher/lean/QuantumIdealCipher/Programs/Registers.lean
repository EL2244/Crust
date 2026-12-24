import QuantumIdealCipher.Programs.Rules

/-! # Adding to a group of registers

Most instructions of the simulator add something to one group of registers, and read only the others. -/

noncomputable section
namespace QuantumIdealCipher
open Program Function
variable {σ : Shape} {C W V E ι κ : Type}

/-- The states `state a` differ only in the registers `reg`, which hold `a`. -/
structure Varies (state : (κ → V) → C × (W → V)) (reg : κ → W) : Prop where
  injective : Injective reg
  outside : ∀ w, (∀ k, reg k ≠ w) → ∀ a b, (state a).2 w = (state b).2 w
  control : ∀ a b, (state a).1 = (state b).1 := by intros; rfl
  inside : ∀ a k, (state a).2 (reg k) = a k := by intros; rfl

variable [DecidableEq W]

theorem Varies.update [DecidableEq κ] {state : (κ → V) → C × (W → V)} {reg : κ → W} (h : Varies state reg) (a : κ → V)
    (k : κ) (v : V) : state (update a k v) = ((state a).1, update (state a).2 (reg k) v) := by
  refine Prod.ext (h.control _ _) (funext fun w => ?_)
  by_cases hw : ∃ k', reg k' = w
  · obtain ⟨k', rfl⟩ := hw
    simp only [h.inside, update_apply, h.injective.eq_iff]
  · exact (h.outside w (not_exists.1 hw) _ a).trans (update_of_ne (fun e => hw ⟨k, e.symm⟩) _ _).symm

/-- One register of the group can be varied alone. -/
theorem Varies.single [DecidableEq κ] {state : (κ → V) → C × (W → V)} {reg : κ → W} (h : Varies state reg) (a : κ → V)
    (k : κ) : Varies (fun v : Unit → V => state (Function.update a k (v ()))) fun _ => reg k where
  injective _ _ _ := rfl
  outside w other _ _ := by simp only [h.update, update_of_ne (other ()).symm]
  control _ _ := h.control _ _
  inside _ _ := by simp [h.inside]

namespace Program

/-- Adds sums of words to the registers `reg`. -/
def xorInto [Fintype κ] (reg : κ → W) (forms : E → C → κ → Form W) : Program σ C W E :=
  let M (e : E) (c : C) (w : W) : Form W := .reg w + ∑ k, if reg k = w then forms e c k else 0
  .assign M M

/-- For each `i` in a list, adds to the registers `reg (i, ·)` the oracle's answer at `point i`, if there is one. -/
def askAll (l : List ι) (point : E → C → ι → Option (Point σ (Form W))) (reg : ι × Fin σ.width → W) : Program σ C W E :=
  each l fun i => .query (fun e c => point e c i) fun k => reg (i, k)

section Costs
variable {M : Type} [AddCommMonoid M] (a b : M) (c : TestKind → ℕ → M)

theorem price_xorInto [Fintype κ] (reg : κ → W) (forms : E → C → κ → Form W) :
    (xorInto reg forms : Program σ C W E).price a b c = 0 := rfl

omit [DecidableEq W] in
theorem price_askAll (l : List ι) (point : E → C → ι → Option (Point σ (Form W))) (reg : ι × Fin σ.width → W) :
    (askAll l point reg).price a b c = l.length • a := price_each_eq a b c l fun _ => rfl

end Costs

variable [Fintype W] [AddCommGroup V] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V} {e : E}

/-- The sums must have values `v` that do not depend on the registers to which they are added. -/
theorem xorInto_runs [Fintype κ] {state : (κ → V) → C × (W → V)} {reg : κ → W} (h : Varies state reg)
    {forms : E → C → κ → Form W} {a b : κ → V} (v : κ → V)
    (value : ∀ a k, combine (state a).2 (forms e (state a).1 k) = v k) (sum : ∀ k, b k = a k + v k) :
    (xorInto reg forms).Runs O K e (state a) (state b) := by
  classical
  have effect (a b : κ → V) (sum : ∀ k, b k = a k + v k) (w : W) :
      (state b).2 w = combine (state a).2 (.reg w + ∑ k, if reg k = w then forms e (state a).1 k else 0) := by
    by_cases inGroup : ∃ k, reg k = w
    · obtain ⟨k, rfl⟩ := inGroup
      simp [h.injective.eq_iff, h.inside, value, sum]
    · simp [not_exists.1 inGroup, h.outside w (not_exists.1 inGroup) a b]
  exact .assign (h.control _ _) (effect a b sum) (h.control b a ▸ effect b a fun k => by rw [sum, add_add_cancel_right])

section Queries
variable [DecidableEq ι] {state : (ι × Fin σ.width → V) → C × (W → V)} {reg : ι × Fin σ.width → W}

/-- One query, at a point `z` that does not depend on the registers of the group. -/
theorem query_runs (h : Varies state reg) (i : ι) {point : E → C → Option (Point σ (Form W))} {z : Option (Point σ V)}
    (value : ∀ a, (point e (state a).1).map (Point.map (combine (state a).2)) = z) (a : ι × Fin σ.width → V) :
    (query point fun l => reg (i, l)).Runs O K e (state a)
      (state fun k => a k + if k.1 = i then z.elim 0 (O.answer · k.2) else 0) := by
  set b := fun k : ι × Fin σ.width => a k + if k.1 = i then z.elim 0 (O.answer · k.2) else 0 with hb
  have before := value a
  have after := h.control b a ▸ value b
  refine ⟨h.control _ _, ?_⟩
  cases given : point e (state a).1 with
  | none => simp [hb, ← before, given]
  | some p =>
    rw [given, Option.map_some] at before after
    refine ⟨Option.some.inj (after.trans before.symm), fun w => ?_⟩
    by_cases inGroup : ∃ k, reg k = w
    · obtain ⟨⟨j, l⟩, rfl⟩ := inGroup
      obtain rfl | other := eq_or_ne i j
      · simp [h.injective.eq_iff, h.inside, hb, ← before]
      · simp [h.injective.eq_iff, h.inside, hb, other, other.symm]
    · simp [not_exists.1 inGroup, h.outside w (not_exists.1 inGroup) b a]

theorem askAll_runs (h : Varies state reg) {l : List ι} (nodup : l.Nodup)
    {point : E → C → ι → Option (Point σ (Form W))} (z : ι → Option (Point σ V))
    (value : ∀ a i, (point e (state a).1 i).map (Point.map (combine (state a).2)) = z i) {a b : ι × Fin σ.width → V}
    (sum : ∀ i k, b (i, k) = a (i, k) + if i ∈ l then (z i).elim 0 (O.answer · k) else 0) :
    (askAll l point reg).Runs O K e (state a) (state b) := by
  induction l generalizing a with
  | nil => exact congrArg state (funext fun k => by simpa using sum k.1 k.2)
  | cons i l ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    refine (query_runs (point := fun e c => point e c i) h i (value · i) a).seq (ih nodup fun j k => ?_)
    by_cases same : j = i <;> simp [sum, same, fresh]

end Queries
end Program
end QuantumIdealCipher

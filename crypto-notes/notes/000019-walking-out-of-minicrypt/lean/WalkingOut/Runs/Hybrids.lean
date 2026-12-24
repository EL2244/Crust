import WalkingOut.Definitions.KeyAgreement
import Shared.Cryptography.ExtraGates.Indist
import Shared.Probability.Part

/-!
# Three ways to plant a challenge

A reduction fixes all the coins of a run except a few, and puts its challenge in their place. `IsPart get set` says that
`get` reads some of the coins and `set` overwrites them. The fixed coins are wired into the circuit and cost nothing.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Function
open scoped Classical
variable {Ω Ω' Ξ A A' ι κ : Type}

/-! ## Parts of the coins -/

/-- A table with one entry overwritten. -/
def updateEntry (table : ι → κ → A) (i : ι) (u : κ) (a : A) : ι → κ → A :=
  fun j v => if j = i ∧ v = u then a else table j v

@[simp] theorem updateEntry_self (table : ι → κ → A) (i : ι) (u : κ) (a : A) : updateEntry table i u a i u = a :=
  ite_eq_left ⟨rfl, rfl⟩

/-- One entry of a table is a part of it. -/
theorem isPart_entry (i : ι) (u : κ) : IsPart (fun table : ι → κ → A => table i u) (updateEntry · i u) where
  get_set _ _ := updateEntry_self ..
  set_get table := funext fun j => funext fun v => by by_cases h : j = i ∧ v = u <;> simp [updateEntry, h]
  set_set table a b := funext fun j => funext fun v => by by_cases h : j = i ∧ v = u <;> simp [updateEntry, h]

/-- A part of a part. -/
theorem isPart_comp {get : Ω → A} {set : Ω → A → Ω} {get' : A → A'} {set' : A → A' → A} (h : IsPart get set)
    (h' : IsPart get' set') : IsPart (fun ω => get' (get ω)) fun ω a => set ω (set' (get ω) a) where
  get_set _ _ := by rw [h.get_set, h'.get_set]
  set_get _ := by rw [h'.set_get, h.set_get]
  set_set _ _ _ := by rw [h.get_set, h'.set_set, h.set_set]

/-- One part from each of two independent sets of coins. -/
theorem isPart_prod {get : Ω → A} {set : Ω → A → Ω} {get' : Ω' → A'} {set' : Ω' → A' → Ω'} (h : IsPart get set)
    (h' : IsPart get' set') :
    IsPart (fun ω : Ω × Ω' => (get ω.1, get' ω.2)) fun ω a => (set ω.1 a.1, set' ω.2 a.2) where
  get_set _ _ := Prod.ext (h.get_set ..) (h'.get_set ..)
  set_get _ := Prod.ext (h.set_get _) (h'.set_get _)
  set_set _ _ _ := Prod.ext (h.set_set ..) (h'.set_set ..)

/-- A part whose position depends on the other coins. -/
theorem isPart_at {get : ι → Ω → A} {set : ι → Ω → A → Ω} (h : ∀ u, IsPart (get u) (set u)) (position : Ω → ι)
    (stays : ∀ u ω a, position (set u ω a) = position ω) :
    IsPart (fun ω => get (position ω) ω) fun ω => set (position ω) ω where
  get_set _ _ := by rw [stays, (h _).get_set]
  set_get _ := (h _).set_get _
  set_set _ _ _ := by rw [stays, (h _).set_set]

/-! ## Hybrid arguments -/

variable [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] {X Y : Type} [Bits X] [Bits Y] {O : GateSet} {S t D : ℕ}
  {ε : ℝ}

theorem indist_congr {f g f' g' : Ω → X} (h : law f ≈[O; S, ε] law g) (left : ∀ ω, f' ω = f ω)
    (right : ∀ ω, g' ω = g ω) : law f' ≈[O; S, ε] law g' := by
  rwa [law_congr left, law_congr right]

/-- A circuit applied to both sides costs its size. -/
theorem indist_map {f g : Ω → X} {S' : ℕ} (h : law f ≈[O; S', ε] law g) {F : X → Y} (size : HasCircWith O F t)
    (room : S + t ≤ S') : (law fun ω => F (f ω)) ≈[O; S, ε] law fun ω => F (g ω) := by
  rw [← law_map f F, ← law_map g F]
  exact h.map_with size room

/-- Wires and constants cost nothing. -/
theorem indist_wire {f g : Ω → X} (h : law f ≈[O; S, ε] law g) {F : X → Y} (wiring : IsProj F) :
    (law fun ω => F (f ω)) ≈[O; S, ε] law fun ω => F (g ω) :=
  indist_map h (wiring.with (s := 0)) le_rfl

/-- **Fixing the other coins.** It is enough to compare two distributions when only one part of the coins is random. -/
theorem indist_of_part {get : Ω → Ξ} {set : Ω → Ξ → Ω} (part : IsPart get set) {f g : Ω → X}
    (h : ∀ ω, (law fun ξ => f (set ω ξ)) ≈[O; S, ε] law fun ξ => g (set ω ξ)) : law f ≈[O; S, ε] law g := by
  rw [part.law_eq f, part.law_eq g]
  exact .bind _ h

/-- The same, if a rare choice of the other coins has to be left out. -/
theorem indist_of_part_unless {get : Ω → Ξ} {set : Ω → Ξ → Ω} (part : IsPart get set) {f g : Ω → X} {bad : Ω → Prop}
    {δ : ℝ} (nonneg : 0 ≤ ε) (rare : (unif Ω).pr bad ≤ δ)
    (h : ∀ ω, ¬bad ω → (law fun ξ => f (set ω ξ)) ≈[O; S, ε] law fun ξ => g (set ω ξ)) :
    law f ≈[O; S, ε + δ] law g := by
  rw [part.law_eq f, part.law_eq g]
  exact (IndistWith.bind_bad _ nonneg h).mono le_rfl (by linarith)

/-- **Independent entries,** each with its own coins from both parties, can be replaced one at a time. -/
theorem indist_independent {f g : Fin D → Ω → Ξ → X}
    (h : ∀ u, (law fun c : Ω × Ξ => f u c.1 c.2) ≈[O; S, ε] law fun c : Ω × Ξ => g u c.1 c.2) :
    (law fun (c : (Fin D → Ω) × (Fin D → Ξ)) u => f u (c.1 u) (c.2 u)) ≈[O; S, D * ε]
      law fun (c : (Fin D → Ω) × (Fin D → Ξ)) u => g u (c.1 u) (c.2 u) := by
  have zip : (law fun (c : (Fin D → Ω) × (Fin D → Ξ)) u => (c.1 u, c.2 u)) = unif (Fin D → Ω × Ξ) :=
    law_bijective (Equiv.arrowProdEquivProdArrow (Fin D) (fun _ => Ω) fun _ => Ξ).symm.bijective
  have all := IndistWith.pi h
  rw [← law_pi_eq_pi, ← law_pi_eq_pi, ← law_comp zip, ← law_comp zip fun c u => g u (c u).1 (c u).2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  exact all

/-- **Entries that are computed from one public value `z`** can also be replaced one at a time. The reduction has to
compute the other entries, with `t` gates each. -/
theorem indist_given {z : Ω → X} {f g : Fin D → Ξ → X → Y} (size_f : ∀ u ξ, HasCircWith O (f u ξ) t)
    (size_g : ∀ u ξ, HasCircWith O (g u ξ) t)
    (h : ∀ u, (law fun c : Ω × Ξ => (z c.1, f u c.2 (z c.1))) ≈[O; S + D * t, ε]
      law fun c : Ω × Ξ => (z c.1, g u c.2 (z c.1))) :
    (law fun c : Ω × (Fin D → Ξ) => (z c.1, fun u => f u (c.2 u) (z c.1))) ≈[O; S, D * ε]
      law fun c : Ω × (Fin D → Ξ) => (z c.1, fun u => g u (c.2 u) (z c.1)) := by
  -- In hybrid `i`, the first `i` entries have been replaced.
  let entry (i : ℕ) (u : Fin D) (ξ : Ξ) (x : X) : Y := if u.val < i then g u ξ x else f u ξ x
  let hybrid (i : ℕ) (c : Ω × (Fin D → Ξ)) := (z c.1, fun u => entry i u (c.2 u) (z c.1))
  have step (u : Fin D) : law (hybrid u) ≈[O; S, ε] law (hybrid (u + 1)) := by
    have whole : IsPart (fun ω : Ω => ω) fun _ ω => ω := {}
    refine indist_of_part (isPart_prod whole (isPart_update (K := fun _ => Ξ) u)) fun (_, ξ) => ?_
    let plant (p : X × Y) : X × (Fin D → Y) := (p.1, fun v => if v = u then p.2 else entry u v (ξ v) p.1)
    have size : HasCircWith O plant (0 + Fintype.card (Fin D) * t) := IsProj.id.fst.with.prodMk <| .pi_const fun v => by
      simp only [entry]
      split_ifs
      · exact IsProj.id.snd.with
      · exact (size_g ..).comp_proj IsProj.id.fst
      · exact (size_f ..).comp_proj IsProj.id.fst
    have planted (i : ℕ) (near : i = u ∨ i = u + 1) (c : Ω × Ξ) :
        hybrid i (c.1, update ξ u c.2) = plant (z c.1, entry i u c.2 (z c.1)) := by
      refine congrArg (z c.1, ·) (funext fun v => ?_)
      by_cases same : v = u
      · simp [same]
      · have : v.val < i ↔ v.val < u.val := by have := Fin.val_ne_of_ne same; omega
        simp only [entry, ite_eq_right same, update_of_ne same, this]
    rw [law_congr (planted u (.inl rfl)), law_congr (planted (u + 1) (.inr rfl))]
    simp only [entry, Nat.lt_irrefl, Nat.lt_add_one, ite_true, ite_false]
    exact (h u).map_with size (by simp)
  have all := IndistWith.chain (H := fun i => law (hybrid i)) (n := D) fun i lt => step ⟨i, lt⟩
  simpa only [hybrid, entry, Nat.not_lt_zero, ite_false, Fin.is_lt, ite_true] using all

end WalkingOut

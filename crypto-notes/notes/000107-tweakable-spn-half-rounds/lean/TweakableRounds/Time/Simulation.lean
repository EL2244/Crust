import TweakableRounds.Time.Routines
import TweakableRounds.Time.Shuffle

/-!
# A circuit plays an S-box itself

It plays the block cipher by wiring in a key, and a uniform permutation by lazy sampling.
-/

noncomputable section
namespace TweakableRounds
open Complexity Cryptography Equiv Function Shuffle

variable {X Y : Type} [Bits X] [Bits Y] {r t e lookups c c' : ℕ} {m : Fin r → ℕ} {v : (Fin r → Perm X) → Y} {μ : Law (Perm X)}

/-- If an S-box is drawn from `μ` and looked up at most `lookups` times, then a random circuit with `c` more gates does without it, and
accepts with the same probability. -/
def Simulable (r lookups c : ℕ) (μ : Law (Perm X)) : Prop :=
  ∀ (k : Fin r) ⦃m t⦄ ⦃D : (Fin r → Perm X) → Bool⦄, Calls m t D → m k ≤ lookups →
    ∃ B : Law ((Fin r → Perm X) → Bool), (∀ D' ∈ B.support, Calls (update m k 0) (t + c) D') ∧
      ∀ S, (μ.pr fun π => D (update S k π) = true) = B.pr (· S = true)

theorem Simulable.mono (h : Simulable r lookups c μ) (le : c ≤ c') : Simulable r lookups c' μ := fun k _ _ _ hD few =>
  (h k hD few).imp fun _ hB => ⟨fun D' mem => (hB.1 D' mem).mono (fun _ => le_rfl) (by omega), hB.2⟩

/-! ## The block cipher -/

theorem Calls.wire_in (h : Calls m t v) (k : Fin r) {π : Perm X} (cheap : HasCirc (bothWays π) e) :
    Calls (update m k 0) (t + m k * e) fun S => v (update S k π) := by
  induction h with
  | start => exact .start
  | gates _ hf ih => exact (ih.gates hf).mono (fun _ => le_rfl) (by omega)
  | lookup j _ ih =>
    rcases eq_or_ne j k with rfl | other
    · simp only [update_self]
      exact (Routine.of_hasCirc cheap ih).mono (fun i => by by_cases i = j <;> simp [*]) (by simp [add_mul, add_assoc])
    · simp only [update_of_ne other]
      exact (ih.lookup j).mono (fun i => by by_cases same : i = k <;> simp [same, other.symm]) (by simp [other.symm])

theorem simulable_of_hasCirc (cheap : ∀ π ∈ μ.support, HasCirc (bothWays π) e) : Simulable r lookups (lookups * e) μ := by
  refine fun k m t D hD few => ⟨μ.map fun π S => D (update S k π), fun D' mem => ?_, fun _ => rfl⟩
  obtain ⟨π, key, rfl⟩ := Law.mem_support_map.1 mem
  exact (hD.wire_in k (cheap π key)).mono (fun _ => le_rfl) (by gcongr)

/-! ## A uniform permutation -/

variable [Faithful X] [Nonempty X]

/-- The new circuit keeps the memory of the shuffle beside the value `v`. Completing the permutation from that memory gives the two
their true joint law. -/
theorem Calls.exists_lazy [Fintype X] [DecidableEq X] (h : Calls m t v) (k : Fin r) :
    ∃ (σ : Type) (_ : Bits σ) (ν : σ → Law (Perm X)) (B : Law ((Fin r → Perm X) → σ × Y)),
      Memory (m k) ν ∧ (∀ u ∈ B.support, Calls (update m k 0) (t + 28 * len X * m k ^ 2) u) ∧ ∀ S (φ : Perm X → Y → ℝ),
        ((unif (Perm X)).ex fun π => φ π (v (update S k π))) = B.ex fun u => (ν (u S).1).ex fun π => φ π (u S).2 := by
  induction h with
  | start =>
    refine ⟨Unit, _, _, .pure fun _ => ((), ()), memory_empty _, fun u mem => ?_, fun _ _ => rfl⟩
    exact Calls.start.rewire fun _ => ((), ())
  | @gates m t s _ _ _ _ v f _ hf ih =>
    obtain ⟨σ, _, ν, B, memory, small, same⟩ := ih
    refine ⟨σ, _, ν, B.map fun u S => ((u S).1, f (u S).2), memory, fun _ mem => ?_, fun S φ => same S fun π y => φ π (f y)⟩
    obtain ⟨u, hu, rfl⟩ := Law.mem_support_map.1 mem
    exact (Routine.of_hasCirc hf (small u hu)).mono (fun _ => le_rfl) (by omega)
  | @lookup m t Y _ v j _ ih =>
    obtain ⟨σ, _, ν, B, memory, small, same⟩ := ih
    rcases eq_or_ne j k with rfl | other
    · -- A lookup in this S-box is a step of the shuffle.
      obtain ⟨ν', step, memory', cheap, right⟩ := memory.step
      let next (f : σ × Bool × X → (X × X) × X) (p : σ × Y × Bool × X) := ((p.1, (f (p.1, p.2.2)).1), p.2.1, (f (p.1, p.2.2)).2)
      simp only [Pi.add_apply, Pi.single_eq_same, update_self]
      refine ⟨_, _, ν', B.bind fun u => step.map fun f S => next f (u S), memory', fun _ mem => ?_, fun S φ =>
        (same S fun π y => φ π (y.1, bothWays π y.2)).trans (B.ex_congr fun u => right _ _ fun π x => φ π ((u S).2.1, x))⟩
      obtain ⟨u, hu, mem⟩ := Law.mem_support_bind.1 mem
      obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 mem
      have input : IsProj fun p : σ × Y × Bool × X => (p.1, p.2.2) := by fun_prop
      have output : IsProj fun p : (σ × Y × Bool × X) × (X × X) × X => ((p.1.1, p.2.1), p.1.2.1, p.2.2) := by fun_prop
      exact ((small u hu).gates (f := next f) (((cheap f hf).comp_proj input).share (output.hasCirc (s := 0)))).mono
        (fun i => by by_cases same : i = j <;> simp [same]) (by grind)
    · -- A lookup in another S-box is passed on.
      simp only [update_of_ne other]
      refine ⟨σ, _, ν, B.map fun u S => ((u S).1, (u S).2.1, bothWays (S j) (u S).2.2), by simpa [other.symm] using memory,
        fun _ mem => ?_, fun S φ => same S fun π y => φ π (y.1, bothWays (S j) y.2)⟩
      obtain ⟨u, hu, rfl⟩ := Law.mem_support_map.1 mem
      exact ((((small u hu).rewire fun p => ((p.1, p.2.1), p.2.2)).lookup j).rewire fun p => (p.1.1, p.1.2, p.2)).mono
        (fun i => by by_cases same : i = k <;> simp [same, other.symm]) (by simp [other.symm])

theorem simulable_unif [Finite X] : Simulable r lookups (28 * len X * lookups ^ 2) (unif (Perm X)) := fun k m t D hD few => by
  classical
  have := Fintype.ofFinite X
  obtain ⟨σ, _, ν, B, -, small, same⟩ := hD.exists_lazy k
  refine ⟨B.map fun u S => (u S).2, fun D' mem => ?_, fun S => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Law.mem_support_map.1 mem
    exact ((small u hu).rewire fun p => p.2).mono (fun _ => le_rfl) (by gcongr)
  · simpa only [Law.pr_eq, Law.ex_map, Law.ex_const] using same S fun _ accept => if accept = true then 1 else 0

end TweakableRounds

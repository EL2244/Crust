import CoinFlipping.Fibers

/-!
# Couplings (Section 8.3)

A random walk is summarized by its two ends, the players who may move forward and those who may move backward.
Lemma 8.6 says that such a walk gives a team, and that walks can be built one step at a time.
-/

noncomputable section

namespace CoinFlipping

variable {n : ℕ}

local notation "Ω" => Fin n → Bool
local notation "𝔼" => Law.ex (unif (Fin n → Bool))

/-- A walk from `x` to `x'`, in which the players in `L` may move forward and those in `L'` backward. -/
structure Walk (n : ℕ) where
  (x x' : Fin n → Bool)
  (L L' : Finset (Fin n))

/-- The point `x` is uniform and independent of the set `L`, which has at most `s` elements. -/
def UniformEnd {α : Type} (s : ℝ) (ρ : Law α) (L : α → Finset (Fin n)) (x : α → Ω) : Prop :=
  ∃ π : Law (Finset (Fin n)), (∀ S ∈ π.support, S.card ≤ s) ∧
    ∀ ψ : Finset (Fin n) → Ω → ℝ, (ρ.ex fun a => ψ (L a) (x a)) = π.ex fun S => 𝔼 (ψ S)

/-- **Definition 8.5.** An `s`-coupling. -/
structure Coupling (n : ℕ) (s : ℝ) where
  walk : Law (Walk n)
  start : UniformEnd s walk (·.L) (·.x)
  finish : UniformEnd s walk (·.L') (·.x')
  close : ∀ w ∈ walk.support, w.x' ∈ fiber (w.L ∪ w.L') w.x

/-- The density of the point mass at `a`, with respect to the uniform measure. -/
private def spike (a x : Ω) : ℝ := if x = a then Fintype.card Ω else 0

private theorem spike_comm (a x : Ω) : spike a x = spike x a := by simp only [spike, eq_comm]

private theorem ex_spike_mul (a : Ω) (h : Ω → ℝ) : (𝔼 fun x => spike a x * h x) = h a := by
  rw [ex_unif, Fintype.sum_eq_single a fun x hx => by simp [spike, hx], spike, ite_eq_left rfl,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

namespace UniformEnd

variable {α β : Type} {s t : ℝ} {ρ : Law α} {L : α → Finset (Fin n)} {x : α → Fin n → Bool}

theorem ex_eq (h : UniformEnd s ρ L x) (φ : Ω → ℝ) : (ρ.ex fun a => φ (x a)) = 𝔼 φ :=
  let ⟨π, _, h⟩ := h
  (h fun _ => φ).trans (π.ex_const _)

/-- By independence, some fixed set leaves `A` as often as `L` does. -/
theorem exists_fixed (h : UniformEnd s ρ L x) (A : Set Ω) :
    ∃ Q : Finset (Fin n), Q.card ≤ s ∧ (ρ.pr fun a => CanLeave (L a) A (x a)) ≤ (unif Ω).pr (CanLeave Q A) := by
  classical
  obtain ⟨π, small, h⟩ := h
  obtain ⟨Q, hQ, le⟩ := π.exists_mem_ex_le fun S => (unif Ω).pr (CanLeave S A)
  exact ⟨Q, small Q hQ, (h fun S y => if CanLeave S A y then 1 else 0).trans_le le⟩

/-- Gluing on a second walk at a uniform end of its own keeps this end uniform. -/
private theorem glue {ρ' : Law β} {L' : β → Finset (Fin n)} {x' : β → Ω} (h : UniformEnd s ρ L x)
    (h' : UniformEnd t ρ' L' x') (joint : α → Ω) :
    ∃ π : Law (Finset (Fin n)), (∀ S ∈ π.support, S.card ≤ s + t) ∧ ∀ ψ : Finset (Fin n) → Ω → ℝ,
      (ρ.ex fun a => ρ'.ex fun b => spike (joint a) (x' b) * ψ (L a ∪ L' b) (x a)) = π.ex fun S => 𝔼 (ψ S) := by
  obtain ⟨π, small, h⟩ := h
  obtain ⟨π', small', h'⟩ := h'
  refine ⟨π'.bind fun S' => π.map (· ∪ S'), fun U hU => ?_, fun ψ => ?_⟩
  · obtain ⟨S', hS', hU⟩ := Law.mem_support_bind.1 hU
    obtain ⟨S, hS, rfl⟩ := Law.mem_support_map.1 hU
    exact le_trans (by exact_mod_cast Finset.card_union_le S S') (add_le_add (small S hS) (small' S' hS'))
  · rw [ρ.ex_congr fun a => h' fun S' y => spike (joint a) y * ψ (L a ∪ S') (x a)]
    simp only [ex_spike_mul]
    exact (ρ.ex_comm _ _).trans (π'.ex_congr fun S' => h fun S => ψ (S ∪ S'))

end UniformEnd

namespace Coupling

variable {s t : ℝ} (c : Coupling n s)

/-- **Lemma 8.6(a).** A coupling that often leads from `A` to `B` gives a team that can often leave `A` or leave `B`. -/
theorem exists_team {A B : Set Ω} (hAB : Disjoint A B) : ∃ Q : Finset (Fin n), Q.card ≤ 2 * s ∧
    (c.walk.pr fun w => w.x ∈ A ∧ w.x' ∈ B) ≤ (unif Ω).pr (CanLeave Q A) + (unif Ω).pr (CanLeave Q B) := by
  -- Both ends can be moved to a corner `z`, which is outside `A` or outside `B`.
  have corner : ∀ w ∈ c.walk.support, w.x ∈ A ∧ w.x' ∈ B → CanLeave w.L A w.x ∨ CanLeave w.L' B w.x' := by
    rintro w hw ⟨hA, hB⟩
    obtain ⟨z, forward, backward⟩ := mem_fiber_union.1 (c.close w hw)
    by_cases hz : z ∈ A
    · exact .inr ⟨hB, z, fiber_symm backward, Set.disjoint_left.1 hAB hz⟩
    · exact .inl ⟨hA, z, forward, hz⟩
  obtain ⟨L, small, leaves⟩ := c.start.exists_fixed A
  obtain ⟨L', small', leaves'⟩ := c.finish.exists_fixed B
  have size : ((L ∪ L').card : ℝ) ≤ L.card + L'.card := by exact_mod_cast Finset.card_union_le L L'
  exact ⟨L ∪ L', by linarith, (c.walk.pr_mono_support corner).trans <| (c.walk.pr_or_le _ _).trans <| add_le_add
    (leaves.trans (Law.pr_mono _ fun _ h => h.mono Finset.subset_union_left))
    (leaves'.trans (Law.pr_mono _ fun _ h => h.mono Finset.subset_union_right))⟩

/-! ## The Markov operator -/

/-- The Markov operator, `P g x = E[g x' | x]`. -/
def markov (g : Ω → ℝ) (x : Ω) : ℝ := (c.walk.cond (·.x = x)).ex fun w => g w.x'

private theorem markov_eq (g : Ω → ℝ) (x : Ω) : c.markov g x = c.walk.ex fun w => spike x w.x * g w.x' := by
  have mass : c.walk.pr (·.x = x) = 1 / Fintype.card Ω := by
    rw [← pr_unif_eq x, Law.pr_eq, Law.pr_eq]
    exact c.start.ex_eq fun y => if y = x then 1 else 0
  rw [markov, Law.ex_cond (mass ▸ one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)), mass, ← Law.ex_div_const]
  exact Law.ex_congr _ fun w => by by_cases h : w.x = x <;> simp [spike, h, mul_comm]

theorem ex_mul_markov (h g : Ω → ℝ) : (𝔼 fun x => h x * c.markov g x) = c.walk.ex fun w => h w.x * g w.x' := by
  simp only [markov_eq, ← Law.ex_const_mul]
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun w => ?_)
  simp only [spike_comm _ w.x, mul_left_comm (h _), ex_spike_mul]

theorem ex_markov (g : Ω → ℝ) : 𝔼 (c.markov g) = 𝔼 g := by
  simpa only [one_mul, c.finish.ex_eq] using c.ex_mul_markov (fun _ => 1) g

/-- The operator lowers the squared norm by the mean conditional variance of `g x'`. -/
theorem ex_sq_markov (g : Ω → ℝ) : (𝔼 fun x => c.markov g x ^ 2) =
    (𝔼 fun x => g x ^ 2) - c.walk.ex fun w => (g w.x' - c.markov g w.x) ^ 2 := by
  have expand (a b : ℝ) : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (b * a) := by ring
  simp only [expand, Law.ex_sub, Law.ex_add, Law.ex_const_mul]
  rw [c.finish.ex_eq fun x => g x ^ 2, c.start.ex_eq fun x => c.markov g x ^ 2, ← ex_mul_markov]
  simp only [← sq]
  ring

/-! ## Building walks -/

/-- The walk that stays where it is. -/
def stay (n : ℕ) : Coupling n 0 where
  walk := (unif _).map fun x => ⟨x, x, ∅, ∅⟩
  start := ⟨.pure ∅, by simp, fun _ => rfl⟩
  finish := ⟨.pure ∅, by simp, fun _ => rfl⟩
  close w hw := by
    obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hw
    exact self_mem_fiber _ _

/-- **Lemma 8.6(b).** The product of two Markov operators is that of a coupling. -/
theorem exists_comp (d : Coupling n t) : ∃ e : Coupling n (s + t), ∀ g, e.markov g = c.markov (d.markov g) := by
  -- Two independent walks, conditioned on the second starting where the first ends.
  let pair := (c.walk.prod d.walk).tilt (fun p => spike p.1.x' p.2.x) (fun _ => by unfold spike; split_ifs <;> simp)
    (by simpa only [Law.ex_prod, d.start.ex_eq, mul_one, Law.ex_const] using
      c.walk.ex_congr fun w => ex_spike_mul w.x' fun _ => 1)
  let walk : Law (Walk n) := pair.map fun p => ⟨p.1.x, p.2.x', p.1.L ∪ p.2.L, p.2.L' ∪ p.1.L'⟩
  have ex_walk (φ : Walk n → ℝ) : walk.ex φ =
      c.walk.ex fun v => d.walk.ex fun w => spike v.x' w.x * φ ⟨v.x, w.x', v.L ∪ w.L, w.L' ∪ v.L'⟩ := by
    simp only [walk, pair, Law.ex_map, Law.ex_tilt, Law.ex_prod]
  refine ⟨⟨walk, ?_, ?_, fun u hu => ?_⟩, fun g => funext fun x => ?_⟩
  · simpa only [UniformEnd, ex_walk] using c.start.glue d.start (·.x')
  · simpa only [UniformEnd, ex_walk, Law.ex_comm d.walk, spike_comm (Walk.x _), add_comm t]
      using d.finish.glue c.finish (·.x)
  · obtain ⟨⟨v, w⟩, h, rfl⟩ := Law.mem_support_map.1 hu
    rw [Law.mem_support, Law.mass_tilt, mul_ne_zero_iff, ← Law.mem_support, Law.mem_support_prod] at h
    have meet : w.x = v.x' := not_not.1 fun ne => h.2 (ite_eq_right ne)
    exact fiber_trans (fiber_mono (by grind) (d.close w h.1.2)) (meet ▸ fiber_mono (by grind) (c.close v h.1.1))
  · simp only [markov_eq, ex_walk, ← Law.ex_const_mul, mul_left_comm (spike x _)]

end Coupling

end CoinFlipping

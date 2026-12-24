import NoAdvice.Tools.Masks

/-! # Reductions between hint problems, and between functions

For circuits, a reduction turns a solver for one hint problem into a solver for another. For algorithms it must also
turn a hard distribution into a hard distribution, hidden bits included. This is Lemma 17.1(a) and (b) of the paper. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree}

open Classical in
/-- The entries of x, moved to the places σ i, with zeros elsewhere. -/
def spread {I J M : Type} [Fintype I] [AddCommMonoid M] (σ : I → J) (x : I → M) (j : J) : M :=
  ∑ i, if σ i = j then x i else 0

theorem spread_apply {I J M : Type} [Fintype I] [AddCommMonoid M] {σ : I → J} (inj : Function.Injective σ) (x : I → M)
    (i : I) : spread σ x (σ i) = x i := by classical simp [spread, inj.eq_iff]

theorem spread_outside {I J M : Type} [Fintype I] [AddCommMonoid M] {σ : I → J} (x : I → M) {j : J} (h : ∀ i, σ i ≠ j) :
    spread σ x j = 0 := Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

open Classical in
theorem spread_eq {I J M : Type} [Fintype I] [AddCommMonoid M] {σ : I → J} {π : J → I} (inv : ∀ i, π (σ i) = i)
    (x : I → M) (j : J) : spread σ x j = if σ (π j) = j then x (π j) else 0 := by
  split_ifs with h
  · exact (congrArg _ h.symm).trans (spread_apply (Function.LeftInverse.injective inv) ..)
  · exact spread_outside x fun i eq => h (by rw [← eq, inv])

section Hint
variable {R R' I I' P P' Θ Ξ Z γ : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
  [∀ a, Coded (P a)] [∀ a, Finite (P a)] [∀ a, Nonempty (P a)] {φ : ∀ a, R a × (I a → F2) → I a → P a} {v₀ : ∀ a, I a}

theorem HardOnAverage.extend (h : HardOnAverage e φ v₀) {ψ : α' → α} (hψ : Extends e' e ψ) :
    HardOnAverage e' (fun a => φ (ψ a)) fun a => v₀ (ψ a) := by
  obtain ⟨Ω, _, _, _, draw, coins, time, hard⟩ := h
  exact ⟨fun a => Ω (ψ a), inferInstance, inferInstance, inferInstance, fun a => draw (ψ a), coins.pull ψ hψ.code,
    (time.pull _ (hψ.code.ext_map Ω) :), Secure.pull hard ψ hψ.code hψ.same⟩

/-- Suppose that, on every instance, what a reduction makes of the labels looks like a string Y drawn from the instance
and its hidden bits. Then an instance can be drawn whose hidden bit is unpredictable from Y. -/
theorem HardOnAverage.through [∀ a, Coded (Θ a)] [∀ a, Finite (Θ a)] [∀ a, Nonempty (Θ a)] [∀ a, Finite (Ξ a)]
    [∀ a, Nonempty (Ξ a)] [∀ a, Finite (Z a)] [∀ a, Nonempty (Z a)] [∀ a, Coded (γ a)] (h : HardOnAverage e φ v₀)
    (make : ∀ a, Θ a → R a × (I a → F2 → P a) → γ a) (Y : ∀ a, R a × (I a → F2) → Ξ a → Z a → γ a) (hv : PTime e v₀)
    (hΘ : Coins e Θ)
    (time : PTime (ext (ext e Θ) fun θ => R θ.1 × (I θ.1 → F2 → P θ.1)) fun q => make q.1.1 q.1.2 q.2)
    (near : Secure (ext e fun a => R a × (I a → F2))
      (fun s => law fun p : Θ s.1 × (I s.1 → F2 → P s.1) => make s.1 p.1 (s.2.1, plant₂ (φ s.1 s.2) s.2.2 p.2))
      fun s => law fun p : Ξ s.1 × Z s.1 => Y s.1 s.2 p.1 p.2) :
    ∃ (Ω : α → Type) (_ : ∀ a, Coded (Ω a)) (_ : ∀ a, Finite (Ω a)) (_ : ∀ a, Nonempty (Ω a))
      (draw : ∀ a, Ω a → R a × (I a → F2)), Coins e Ω ∧ PTime (ext e Ω) (fun p => draw p.1 p.2) ∧
      Unpredictable e (fun a (p : (Ω a × Ξ a) × Z a) => Y a (draw a p.1.1) p.1.2 p.2)
        fun a p => (draw a p.1.1).2 (v₀ a) := by
  obtain ⟨Ω, coded, _, _, draw, coins, hdraw, hard⟩ := h
  have beside (t : F2) : Secure e
      (fun a => law fun p : Θ a × Ω a × (I a → F2 → P a) =>
        (make a p.1 ((draw a p.2.1).1, plant₂ (φ a (draw a p.2.1)) (draw a p.2.1).2 p.2.2),
          (draw a p.2.1).2 (v₀ a) + t))
      fun a => law fun p : (Ω a × Ξ a) × Z a => (Y a (draw a p.1.1) p.1.2 p.2, (draw a p.1.1).2 (v₀ a) + t) := by
    refine Secure.congr (.law_prod ?_ coins) (fun _ => law_left_comm _)
      fun _ => (law_equiv (Equiv.prodAssoc ..).symm _).symm
    exact (near.pull (e' := ext e Ω) (fun p => ⟨p.1, draw p.1 p.2⟩) (ptree_ext.node hdraw)).map
      fun p y => (y, (draw p.1 p.2).2 (v₀ p.1) + t)
  have first := beside 0
  simp only [add_zero] at first
  exact ⟨Ω, coded, inferInstance, inferInstance, draw, coins, hdraw,
    (first.symm.trans (Secure.step hard (fun a θ x => (make a θ x.1, x.2)) hΘ)).trans (beside 1)⟩

/-- A hint problem stays hard if its public string is rewritten, its labels are cut, and hidden bits are added that are
0 and have the label 0. -/
theorem HardOnAverage.rename [∀ a, Coded (R' a)] [∀ a, Coded (I' a)] [∀ a, Fintype (I' a)] [∀ a, Coded (P' a)]
    [∀ a, Finite (P' a)] [∀ a, AddCommGroup (P' a)] (h : HardOnAverage e φ v₀)
    (φ' : ∀ a, R' a × (I' a → F2) → I' a → P' a) (r : ∀ a, R a → R' a) (σ : ∀ a, I a → I' a) (π : ∀ a, I' a → I a)
    (cut : ∀ a, P a → P' a) (inv : ∀ a i, π a (σ a i) = i) (uniform : ∀ a, law (cut a) = unif _)
    (eq : ∀ a ρ c, φ' a (r a ρ, spread (σ a) c) = spread (σ a) fun i => cut a (φ a (ρ, c) i))
    (hv : PTime e v₀) (hσ : PTime e σ) (hπ : PTime e π) (hr : PTime (ext e R) fun p => r p.1 p.2 := by ptime)
    (hcut : PTime (ext e P) fun p => cut p.1 p.2 := by ptime) (coins' : Coins e P' := by ptime)
    (zero : PTime e fun a => (0 : P' a) := by ptime) : HardOnAverage e φ' fun a => σ a (v₀ a) := by
  classical
  have := hσ.listed
  have := hπ.listed
  have inj (a) := Function.LeftInverse.injective (inv a)
  obtain ⟨Ω, _, _, _, draw, coins, hdraw, hard⟩ := h.through (Ξ := fun _ => Unit)
    (fun a (z : I' a → F2 → P' a) x =>
      (r a x.1, fun j b => if σ a (π a j) = j then cut a (x.2 (π a j) b) else if b = 0 then 0 else z j b))
    (fun a s _ (z : I' a → F2 → P' a) => (r a s.1, plant₂ (φ' a (r a s.1, spread (σ a) s.2)) (spread (σ a) s.2) z))
    hv (by ptime) (by ptime) <| .of_eq fun ⟨a, ρ, c⟩ => by
      let Y (z : I' a → F2 → P' a) := (r a ρ, plant₂ (φ' a (r a ρ, spread (σ a) c)) (spread (σ a) c) z)
      have cuts := law_comp_snd (fun _ => law_pi_unif fun _ : I a => law_pi_unif fun _ : F2 => uniform a)
        fun p : (I' a → F2 → P' a) × (I a → F2 → P' a) => Y (Function.extend (σ a) p.2 p.1)
      refine Eq.trans (law_congr fun p => ?_) (((cuts.trans (law_prod _)).trans
        ((isPart_extend (inj a)).law_eq Y).symm).trans (law_snd (Ξ := Unit) Y).symm)
      refine Prod.ext rfl (funext₂ fun j b => ?_)
      by_cases inside : ∃ i, σ a i = j
      · obtain ⟨i, rfl⟩ := inside
        simp only [Y, inv, ite_true, plant₂, eq, spread_apply (inj a), (inj a).extend_apply, apply_ite (cut a)]
      · simp only [Y, plant₂, eq, ite_eq_right (not_exists.1 inside _), spread_outside _ (not_exists.1 inside),
          Function.extend_apply' _ _ _ inside]
  exact ⟨fun a => Ω a × Unit, inferInstance, inferInstance, inferInstance,
    fun a ω => (r a (draw a ω.1).1, spread (σ a) (draw a ω.1).2), by ptime, by unfold spread; ptime,
    by simpa only [spread_apply (inj _)] using hard⟩

end Hint

section Function
variable {A A' : α → Type} [∀ a, Coded (A a)] [∀ a, Finite (A a)] [∀ a, Coded (A' a)] [∀ a, Finite (A' a)]
  {κ π κ' π' : α → ℕ} {f : ∀ a, V (κ a) → V (π a) → F2}

theorem SecureFunction.extend (h : SecureFunction e A f) {ψ : α' → α} (hψ : Extends e' e ψ) :
    SecureFunction e' (fun a => A (ψ a)) fun a => f (ψ a) := by
  obtain ⟨Ω, _, _, _, P, coins, time, shift, hides⟩ := h
  exact ⟨fun a => Ω (ψ a), inferInstance, inferInstance, inferInstance, fun a => P (ψ a), coins.pull ψ hψ.code,
    (time.pull _ ((hψ.code.ext_map Ω).ext_map fun p => V (κ p.1)) :), fun a => shift (ψ a),
    hides.pull ψ hψ.code hψ.same⟩

/-- Fewer evaluation points, with any names. -/
theorem SecureFunction.fewer (h : SecureFunction e A f) (hA : Unif.Listed e A) (hA' : Unif.Listed e A')
    (le : ∀ a, Nat.card (A' a) ≤ Nat.card (A a)) : SecureFunction e A' f := by
  obtain ⟨Ω, coded, _, _, P, coins, time, shift, hides⟩ := h
  obtain ⟨σ, hσ⟩ := hA'.exists_embedding hA le
  have := hσ.unlam
  exact ⟨Ω, coded, inferInstance, inferInstance, fun a ω k i => P a ω k (σ a i), coins, by ptime,
    fun a ω => .pi fun i => (IsShift.apply (σ a i)).comp (shift a ω),
    (hides.map fun a y => (fun i => y.1 (σ a i), fun i => y.2 (σ a i))).congr (fun _ => rfl)
      fun a => (law_comp_snd (fun _ => law_restrict (σ a).injective) _).symm⟩

/-- Longer keys and longer points, whose further bits are ignored. -/
theorem SecureFunction.longer (h : SecureFunction e A f) (hA : Unif.Listed e A) (hκ : PTime e κ) (hπ : PTime e π)
    (hπ' : PTime e π') (keys : ∀ a, κ a ≤ κ' a) (points : ∀ a, π a ≤ π' a) :
    SecureFunction e A fun a (k : V (κ' a)) (x : V (π' a)) =>
      f a (fun i => k (i.castLE (keys a))) fun i => x (i.castLE (points a)) := by
  classical
  obtain ⟨Ω, coded, _, _, P, coins, time, shift, hides⟩ := h
  let fill (a) (x : V (π a)) : V (π' a) := fun j => if h : j.1 < π a then x ⟨j, h⟩ else 0
  have back (a x) : (fun i : Fin (π a) => fill a x (i.castLE (points a))) = x := funext fun i => dite_eq_left i.2
  have proj (a) : IsProj (fill a) := .pi fun j => by
    by_cases h : j.1 < π a <;> simp only [fill, h, dite_true, dite_false] <;> fun_prop
  refine ⟨Ω, coded, inferInstance, inferInstance, fun a ω k i => fill a (P a ω (fun j => k (j.castLE (keys a))) i),
    coins, by unfold fill; ptime,
    fun a ω => .pi fun i => (proj a).isShift.comp ((IsShift.apply i).comp ((shift a ω).comp (by fun_prop))),
    (hides.map (fun a y => (fun i => fill a (y.1 i), y.2)) (by unfold fill; ptime)).congr (fun a => ?_) fun a => ?_⟩
  · simp only [back]
    exact law_comp_snd (fun _ => law_restrict (Fin.castLE_injective (keys a)))
      fun p : Ω a × V (κ a) => (fun i => fill a (P a p.1 p.2 i), fun i => f a p.2 (P a p.1 p.2 i))
  · exact law_comp_fst (fun _ => law_pair_unif law_id fun _ => law_restrict (Fin.castLE_injective (keys a)))
      fun p : (Ω a × V (κ a)) × (A a → F2) => (fun i => fill a (P a p.1.1 p.1.2 i), p.2)

end Function
end NoAdvice

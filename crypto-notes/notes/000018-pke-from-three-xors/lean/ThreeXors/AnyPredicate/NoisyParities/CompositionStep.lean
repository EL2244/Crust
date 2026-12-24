import ThreeXors.AnyPredicate.NoisyParities.CircuitForOneLevel

/-! # Adding a level to a composition

A composition of noisy local generators is extended by one level and stays pseudorandom (`stepSt`). Up to rare errors,
each output is still a function of lookups into the seed, at pointers that a small circuit computes.

This belongs to step 3 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- The pointers of a new output are those of the k old outputs that it reads, and a small circuit finds them. -/
theorem hasCirc_composed_pointers {W0 W1 Sl : Type} [Bits W0] [Bits W1] [Fintype Sl] {u m k b c K τ : ℕ}
    {ptr : W0 → V u → Sl → V b} {place : W1 → V m → Fin k → V u} (cQ : HasCirc ptr c) (cP : HasCirc place c)
    (hS : Fintype.card Sl ≤ K) (hk : k ≤ τ) (hm : m ≤ τ) (hu : u ≤ τ) (hb : b ≤ τ) (hK : K ≤ 2 ^ τ) :
    HasCirc (fun (w : W0 × W1) (x : V m) (q : Fin k × Sl) => ptr w.1 (place w.2 x q.1) q.2)
      (2 ^ (5 * τ + 2) + (c + c)) := by
  let T := (V u → Sl → V b) × (V m → Fin k → V u)
  have one (x : V m) (q : Fin k × Sl) : HasCirc (fun z : T => z.1 (z.2 x q.1) q.2) (2 ^ u * (u + 2 * b)) := by
    have := HasCirc.lookup (ν := V u) (T := fun (z : T) (v : V u) => z.1 v q.2) (a := fun z : T => z.2 x q.1)
      (s := 0) (t := 0) (IsProj.hasCirc (by unfold T; fun_prop)) (IsProj.hasCirc (by unfold T; fun_prop))
    exact this.mono (by simp)
  have top := HasCirc.pi_const (δ := fun _ : V m => Fin k × Sl → V b)
      (f := fun (z : T) (x : V m) (q : Fin k × Sl) => z.1 (z.2 x q.1) q.2) fun x =>
    HasCirc.pi_const (δ := fun _ : Fin k × Sl => V b) (f := fun (z : T) (q : Fin k × Sl) => z.1 (z.2 x q.1) q.2) (one x)
  refine (top.comp ((cQ.comp_proj (f := fun w : W0 × W1 => w.1) (by fun_prop)).prodMk
    (cP.comp_proj (f := fun w : W0 × W1 => w.2) (by fun_prop)))).mono
    (Nat.add_le_add_right ?_ _)
  have cm : Fintype.card (V m) = 2 ^ m := by simp
  rw [cm, Fintype.card_prod, Fintype.card_fin]
  have t := Nat.lt_two_pow_self (n := τ)
  have u1 := Nat.pow_le_pow_right two_pos hu
  have m1 := Nat.pow_le_pow_right two_pos hm
  rw [show 2 ^ (5 * τ + 2) = 2 ^ τ * ((2 ^ τ * 2 ^ τ) * (2 ^ τ * (2 ^ τ * 4))) by ring]
  generalize 2 ^ τ = X at *
  exact Nat.mul_le_mul m1 (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (hS.trans hK)) (Nat.mul_le_mul u1 (by omega)))

/-- Replace the old table by a uniform one, and then use the security of one level. A new entry is wrong only if one of
the k entries that it reads is wrong, or the sampler misses its usual value. -/
theorem stepSt : WordTableExtends := by
  intro k P a b u m lo K h h₁ h₂ z s s' τ γ δ ε ε₀ hm hu hlo hk hh₁ hh₂ hK hγ hs lev twr src
  obtain ⟨Θ, _, _, draw, D, err, lev⟩ := lev
  obtain ⟨W0, _, _, _, Sl, _, S0, _, _, ptr, G, Φ, cS, pG, cG, cQ, eG⟩ := twr
  obtain ⟨W1, _, _, _, place, cP, smp⟩ := src
  have cm : Fintype.card (V m) ≤ 2 ^ τ :=
    (show Fintype.card (V m) = 2 ^ m by simp).trans_le (Nat.pow_le_pow_right two_pos hm)
  have p4 := Nat.pow_le_pow_right two_pos (show 4 * τ + 4 ≤ γ by omega)
  have p5 := Nat.pow_le_pow_right two_pos (show 5 * τ + 2 ≤ γ by omega)
  have p8 := Nat.pow_le_pow_right two_pos hγ
  have p2 : 2 ^ (γ + 2) = 4 * 2 ^ γ := by ring
  -- The new table applies one level to the old one. Its function of the lookups has D in place of the sampler.
  let out (w : W1) (g : V u → V h₁) (σ : V h₁ × (V m → Θ)) : V m → V h₂ :=
    fun x => draw (mix P σ.1 fun j => g (place w x j)) (σ.2 x)
  refine ⟨W0 × W1, inferInstance, inferInstance, inferInstance, Fin k × Sl, inferInstance,
    S0 × V h₁ × (V m → Θ), inferInstance, inferInstance,
    fun w x q => ptr w.1 (place w.2 x q.1) q.2, fun w y σ => out w.2 (G w.1 y σ.1) σ.2,
    fun σ ws => D (mix P σ.2.1 fun j => Φ σ.1 fun q => ws (j, q)),
    ?_, ?_, fun y σ => ?_, (hasCirc_composed_pointers cQ cP cS hk hm hu hlo hK).mono (by omega), fun w x => ?_⟩
  -- There are k times as many lookups.
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ cS
  -- Security. The new level `Ψ` has a small circuit, so the old table can be replaced by a uniform one.
  · let Ψ (ξ : W1 × V h₁ × (V m → Θ)) (q : W0 × (V u → V h₁)) : (W0 × W1) × (V m → V h₂) :=
      ((q.1, ξ.1), out ξ.1 q.2 ξ.2)
    have cΨ (ξ) : HasCirc (Ψ ξ) (2 ^ γ) := by
      have l := hasCirc_composition_level (α := W0 × (V u → V h₁)) P ξ.2.1 (fun i v _ => draw v (ξ.2.2 i))
        (IsProj.hasCirc (f := fun q : W0 × (V u → V h₁) => q.2) (s := 0) (by fun_prop))
        ((IsProj.const (place ξ.1)).hasCirc (s := 0)) ((IsProj.const fun _ => 0).hasCirc (s := 0)) cm hu hk hh₁ hh₂
      exact ((IsProj.hasCirc (f := fun q : W0 × (V u → V h₁) => (q.1, ξ.1)) (s := 0) (by fun_prop)).prodMk l).mono
        (by omega)
    let X1 (p : (W1 × V h₁ × (V m → Θ)) × W0 × (V lo → V h) × S0) := Ψ p.1 (p.2.1, G p.2.1 p.2.2.1 p.2.2.2)
    let Y1 (p : (W1 × V h₁ × (V m → Θ)) × W0 × (V u → V h₁)) := Ψ p.1 p.2
    have st1 : law X1 ≈[s', ε] law Y1 := Indist.law_prod fun ξ => pG.coins_circ (X := Ψ ξ) (cΨ ξ) (by omega)
    -- With uniform key words, the new level is pseudorandom.
    have lv := lev k u P W1 (V m) place s s' (2 ^ γ) τ ε₀ cP cm hu hk hh₁ hh₂ (by omega) smp
    let X2 (p : W0 × W1 × (V u → V h₁) × V h₁ × (V m → Θ)) : (W0 × W1) × (V m → V h₂) :=
      ((p.1, p.2.1), out p.2.1 p.2.2.1 p.2.2.2)
    let Y2 (p : W0 × W1 × (V m → V h₂)) : (W0 × W1) × (V m → V h₂) := ((p.1, p.2.1), p.2.2)
    have st2 : law X2 ≈[s', h₁ * ε₀] law Y2 := Indist.law_prod fun w => lv.coins_circ
      (X := fun q : W1 × (V m → V h₂) => ((w, q.1), q.2)) (IsProj.hasCirc (s := 0) (by fun_prop)) le_rfl
    -- The hybrids match up after their coins are regrouped.
    have e0 : (law fun ω : (W0 × W1) × (V lo → V h) × S0 × V h₁ × (V m → Θ) =>
        (ω.1, out ω.1.2 (G ω.1.1 ω.2.1 ω.2.2.1) ω.2.2.2)) = law X1 :=
      law_equiv (⟨fun ω => ((ω.1.2, ω.2.2.2), ω.1.1, ω.2.1, ω.2.2.1),
        fun p => ((p.2.1, p.1.1), p.2.2.1, p.2.2.2, p.1.2), fun _ => rfl, fun _ => rfl⟩ :
        ((W0 × W1) × (V lo → V h) × S0 × V h₁ × (V m → Θ)) ≃ ((W1 × V h₁ × (V m → Θ)) × W0 × (V lo → V h) × S0)) X1
    have e1 : law Y1 = law X2 :=
      law_equiv (⟨fun p => (p.2.1, p.1.1, p.2.2, p.1.2), fun p => ((p.2.1, p.2.2.2), p.1, p.2.2.1),
        fun _ => rfl, fun _ => rfl⟩ :
        ((W1 × V h₁ × (V m → Θ)) × W0 × (V u → V h₁)) ≃ (W0 × W1 × (V u → V h₁) × V h₁ × (V m → Θ))) X2
    have e2 : law Y2 = unif _ :=
      law_equiv (⟨Y2, fun p => (p.1.1, p.1.2, p.2), fun _ => rfl, fun _ => rfl⟩ :
        (W0 × W1 × (V m → V h₂)) ≃ ((W0 × W1) × (V m → V h₂))) fun p => p
    rw [← e0, e1] at st1
    rw [e2] at st2
    exact st1.trans st2
  -- For fixed secrets, a small circuit computes the new table.
  · exact (hasCirc_composition_level (α := W0 × W1) P σ.2.1 (fun i v _ => draw v (σ.2.2 i))
      ((cG y σ.1).comp_proj (f := fun w : W0 × W1 => w.1) (by fun_prop))
      (cP.comp_proj (f := fun w : W0 × W1 => w.2) (by fun_prop))
      ((IsProj.const fun _ => 0).hasCirc (s := 0)) cm hu hk hh₁ hh₂).mono (by omega)
  -- Errors. `A j` says that the jth old entry is wrong, and `κ` is the input of the sampler, which is uniform.
  · let Ω := (V lo → V h) × S0 × V h₁ × (V m → Θ)
    let A (j : Fin k) (ω : (V lo → V h) × S0) : Prop :=
      G w.1 ω.1 ω.2 (place w.2 x j) ≠ Φ ω.2 fun q => ω.1 (ptr w.1 (place w.2 x j) q)
    let κ (ω : Ω) : V h₁ × Θ := (mix P ω.2.2.1 fun j => G w.1 ω.1 ω.2.1 (place w.2 x j), ω.2.2.2 x)
    have hκ : law κ = unif _ := law_prod_const fun y => law_prod_const (X := fun ω => κ (y, ω)) fun σ =>
      law_pair_unif (X := fun sh : V h₁ => sh + fun t => P fun j => G w.1 y σ (place w.2 x j) t)
        (Y := fun _ (θ : V m → Θ) => θ x) (law_add_right _) fun _ => law_apply x
    have hl : (law fun ω : Ω => (ω.1, ω.2.1)) = unif _ :=
      law_pair_unif (X := fun y : V lo → V h => y) (Y := fun _ (p : S0 × V h₁ × (V m → Θ)) => p.1) law_id
        fun _ => law_fst fun a => a
    -- Take a union bound over the k old entries and the sampler.
    have b1 : ((unif Ω).pr fun ω => ∃ j, A j (ω.1, ω.2.1)) ≤ k * δ := by
      have := (unif Ω).pr_exists_le_card_mul_const (E := fun j ω => A j (ω.1, ω.2.1)) (p := δ) fun j =>
        (congrArg (·.pr (A j)) hl).trans_le (eG w.1 (place w.2 x j))
      rwa [Fintype.card_fin] at this
    have b2 : ((unif Ω).pr fun ω => draw (κ ω).1 (κ ω).2 ≠ D (κ ω).1) ≤ 1 / 2 ^ z :=
      (congrArg (·.pr fun q => draw q.1 q.2 ≠ D q.1) hκ).trans_le err
    refine le_trans (Law.pr_mono _ fun ω hω => ?_) (((unif Ω).pr_or_le _ _).trans (add_le_add b1 b2))
    by_cases hA : ∃ j, A j (ω.1, ω.2.1)
    · exact Or.inl hA
    · refine Or.inr fun e => hω (e.trans (congrArg (fun ws => D (mix P ω.2.2.1 ws)) (funext fun j => ?_)))
      exact Classical.not_not.1 fun ne => hA ⟨j, ne⟩

end NoisyParity

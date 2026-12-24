import PlainMinRank.Garbling.Coefficients

/-!
# The reduction from the hinting circuit

The reduction publishes the coefficients of all wires but the constant one, whose coefficient becomes the noisy codeword. It
never uses the key. Its output is indistinguishable from an ideal instance to which `τ` times a uniform element has been added.
-/

noncomputable section
namespace PlainMinRank.Garbling
open Complexity Cryptography

variable {Ω₀ Ωi Ωg A K K' V V₁ V₂ : Type} [AddCommGroup A] [Fintype K] [Fintype K'] [AddCommGroup V] [Module F2 V]
  {M G k : ℕ} {τ : F2}

/-- The public elements, and `y` plus a uniform combination of them. -/
def publish (a : A) (P : K → V) (O : Fin M ⊕ Fin G → V) (Ξ : Fin G → K' → V) (y : V) :=
  law fun s => ((a, O, Ξ), codeword (Sum.elim P (Sum.elim O (Function.uncurry Ξ))) s + y)

omit [AddCommGroup A] in
/-- A uniform secret absorbs any codeword. -/
theorem publish_congr (a : A) {P : K → V} {O : Fin M ⊕ Fin G → V} {Ξ : Fin G → K' → V} {y y' : V}
    (h : y + y' ∈ code (Sum.elim P (Sum.elim O (Function.uncurry Ξ)))) : publish a P O Ξ y = publish a P O Ξ y' := by
  obtain ⟨s₀, h⟩ := h
  unfold publish
  conv_rhs => rw [← law_comp (law_add_right s₀)]
  refine law_congr fun s => congrArg _ ?_
  rw [codeword_add, h]
  cancel_pairs

variable [Finite V] [AddCommGroup V₁] [AddCommGroup V₂] [Finite V₁] [Finite V₂]
  (D : Samples Ω₀ Ωi Ωg K' V V₁ V₂ k) (μ₀ : Law Ω₀) (μi : Law Ωi) (μg : Law Ωg) (σ : Ω₀ → A) (P : Ω₀ → K → V)

/-- **Step 1.** The instance that is made from a circuit and its labels. -/
def reduction (view : Wiring M G k × (Fin M × F2 → Str k)) :=
  (unif ((Fin G → V₁ × V₂) × V)).bind fun c => (μ₀.prod ((μi.iid (Fin M × F2)).prod (μg.iid (Fin G)))).bind fun p =>
    let Θ := D.coefficient view.1 view.2 p.1 p.2.1 p.2.2 c.1 c.2
    publish (σ p.1) (P p.1) (fun w => Θ (some w)) (fun v => D.Ξ (p.2.2 v)) (Θ none)

/-- The reduction is affine in the circuit and its labels. -/
theorem near_reduction {𝒟 : Tests} {ε : ℝ} {Q Q' : Law (Wiring M G k × (Fin M × F2 → Str k))} (h : 𝒟.Near ε Q Q') :
    𝒟.Near ε (Q.bind (reduction D μ₀ μi μg σ P)) (Q'.bind (reduction D μ₀ μi μg σ P)) := by
  unfold reduction
  simp only [Law.bind_comm Q, Law.bind_comm Q']
  refine .bind _ fun c _ => .bind _ fun p _ => h.process' _ _ fun s => ?_
  simp only [Samples.coefficient, Samples.inputTerm, Samples.gateTerm]
  affine

/-- The instance that the lemma is about, with `τ` times a uniform element added. -/
def ideal (M G : ℕ) (τ : F2) :=
  (unif V).bind fun z => μ₀.bind fun x => (unif (Fin M ⊕ Fin G → V)).bind fun O => ((μg.map D.Ξ).iid (Fin G)).bind fun Ξ =>
    (garbledNoise M G (μi.map (D.E x)) D.B).bind fun E => publish (σ x) (P x) O Ξ (E + τ • z)

omit [Fintype K'] [Module F2 V] [Finite V] in
/-- The law of the noise does not depend on which input samples are active. -/
theorem garbledNoise_eq (C : Evaluated M G k τ) (x : Ω₀) :
    garbledNoise M G (μi.map (D.E x)) D.B = (μi.iid (Fin M × F2)).bind fun I => law fun g => D.noise C g x I := by
  have active := Law.pi_map_comp (fun _ : Fin M × F2 => μi) (e := fun i => (i, C.input i)) fun _ _ h => congrArg Prod.fst h
  rw [garbledNoise, sumOf, sumOf, Law.iid, Law.iid, ← law_pi_eq_pi, Law.pi_map, ← active]
  rfl

variable [Module F2 V₁] [Module F2 V₂]

/-- **Steps 2 to 4.** For each circuit and key, the output of the reduction is indistinguishable from the ideal one. -/
theorem near_ideal {𝒟 : Tests} {ε : ℝ} (C : Evaluated M G k τ) (hP : AffineIn σ P)
    (input : ∀ x ω, D.Z₀ x ω + codeword (D.Z x ω) (D.ψ ω) + D.E x ω ∈ code (P x))
    (gate : ∀ x ω, ∃ s, D.Y x ω + codeword (D.Ξ ω) s + D.B (D.α x ω) (D.β x ω) ∈ code (P x))
    (spreads : ∀ ψ' g z, 𝒟.Pseudorandom ε (μ₀.prod ((μi.iid (Fin M × F2)).prod (μg.iid (Fin G))))
      (fun p => (σ p.1, fun v => D.Ξ (p.2.2 v), D.noise C g p.1 p.2.1))
      fun p w => D.derived C ψ' g z p.1 p.2.1 p.2.2 (some w)) :
    𝒟.Near ε (C.view.bind (reduction D μ₀ μi μg σ P)) (ideal D μ₀ μi μg σ P M G τ) := by
  have hybrid := Tests.Near.bind (unif ((Fin M × F2 → Str k) × (Fin G → V₁ × V₂) × V)) fun c _ =>
    ((spreads c.1 c.2.1 c.2.2).replace fun p O => (σ p.1, P p.1, O, fun v => D.Ξ (p.2.2 v), D.noise C c.2.1 p.1 p.2.1)).process'
      (unif _) fun y s => ((y.1, y.2.2.1, y.2.2.2.1),
        codeword (Sum.elim y.2.1 (Sum.elim y.2.2.1 (Function.uncurry y.2.2.2.1))) s + (y.2.2.2.2 + τ • c.2.2))
  let samples := μ₀.prod ((μi.iid (Fin M × F2)).prod (μg.iid (Fin G)))
  refine hybrid.congr ?_ ?_
  · -- Given the samples, the change of coins is a translation.
    let real (p : Ω₀ × (Fin M × F2 → Ωi) × (Fin G → Ωg)) (c : (Fin M × F2 → Str k) × (Fin G → V₁ × V₂) × V) :=
      let Θ := D.coefficient C.wiring (C.labels c.1) p.1 p.2.1 p.2.2 c.2.1 c.2.2
      publish (σ p.1) (P p.1) (fun w => Θ (some w)) (fun v => D.Ξ (p.2.2 v)) (Θ none)
    refine Eq.trans ?_ (congrArg (·.bind fun c => samples.bind fun p => real p c) unif_prod)
    simp only [Law.map_bind]
    rw [Law.bind_comm (unif _) samples, Law.bind_comm (unif _) samples]
    refine samples.bind_congr fun ⟨x, I, J⟩ => ?_
    conv_rhs => rw [← law_add_right (fun p => D.ψ (I p),
      fun v => ((C.left v ⬝ᵥ C.value) • D.α x (J v), (C.right v ⬝ᵥ C.value) • D.β x (J v)), (0 : V)), law_bind]
    refine Law.bind_congr _ fun c => ?_
    let Θ := D.derived C c.1 c.2.1 c.2.2 x I J
    let list := Sum.elim (P x) (Sum.elim (fun w => Θ (some w)) (Function.uncurry fun v => D.Ξ (J v)))
    have common : code (P x) ≤ code list := code_le fun j => self_mem_code list (.inl j)
    have sum := D.weighted_sum C (code list) c.1 c.2.1 c.2.2 x I J (fun ω => common (input x ω)) fun v => by
      obtain ⟨s, hs⟩ := gate x (J v)
      have own := code_le (fun j => self_mem_code list (.inr (.inr (v, j)))) (codeword_mem (D.Ξ (J v)) s)
      convert add_mem (common hs) own using 1
      cancel_pairs
    have wires := code_le (fun w => self_mem_code list (.inr (.inl w)))
      (codeword_mem (fun w => Θ (some w)) fun w => C.value (some w))
    have : D.noise C c.2.1 x I + τ • c.2.2 + Θ none ∈ code list := by
      convert add_mem sum wires using 1
      simp only [codeword, Fintype.sum_option, C.one, one_smul, Θ]
      cancel_pairs
    refine (publish_congr (σ x) this).trans ?_
    simp only [real, Prod.snd_add, add_zero]
    rfl
  · change ((unif ((Fin M × F2 → Str k) × (Fin G → V₁ × V₂) × V)).bind fun c => μ₀.bind fun x =>
      (μi.iid (Fin M × F2)).bind fun I => (μg.iid (Fin G)).bind fun J => (unif (Fin M ⊕ Fin G → V)).bind fun O =>
        publish (σ x) (P x) O (fun v => D.Ξ (J v)) (D.noise C c.2.1 x I + τ • c.2.2)) = _
    simp only [ideal, garbledNoise_eq D μi C, Law.iid, Law.pi_map, ← unif_prod_unif, Law.prod_bind, Law.bind_const,
      Law.map_bind, Law.bind_bind, law_bind]
    simp only [Law.bind_comm (Law.pi fun _ : Fin G => μg)]
    simp only [Law.bind_comm (Law.pi fun _ : Fin M × F2 => μi)]
    simp only [Law.bind_comm (unif (Fin G → V₁ × V₂))]

end PlainMinRank.Garbling

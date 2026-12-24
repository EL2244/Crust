import Foundations.Prob.Uniform

/-! Events whose probability is at most `2 ^ (-T)`, tracked through the exponent `T`. -/

noncomputable section

namespace Pke

/-- Under the uniform law, the probability of the event `P` is at most `2 ^ (-T)`. -/
def Rare {Ω : Type} [Finite Ω] [Nonempty Ω] (T : ℕ) (P : Ω → Prop) : Prop := (unif Ω).pr P ≤ 1 / 2 ^ T

variable {Ω X : Type} [Finite Ω] [Nonempty Ω] [Finite X] [Nonempty X] {T T' : ℕ} {P P' : Ω → Prop}

theorem rare_iff_card_filter {Ω : Type} [Fintype Ω] [Nonempty Ω] {P : Ω → Prop} [DecidablePred P] :
    Rare T P ↔ (Finset.univ.filter P).card * 2 ^ T ≤ Fintype.card Ω := by
  rw [Rare, pr_unif, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), one_mul]
  norm_cast

theorem Rare.mono (h : Rare T P) (hP : ∀ ω, P' ω → P ω) : Rare T P' := (Law.pr_mono _ hP).trans h

theorem Rare.of_le (h : Rare T P) (hT : T' ≤ T) : Rare T' P :=
  h.trans (one_div_pow_le_one_div_pow_of_le one_le_two hT)

theorem rare_of_forall_not (T : ℕ) (h : ∀ ω, ¬P ω) : Rare T P := by simp [Rare, Law.pr, h]

theorem Rare.or (h : Rare (T + 1) P) (h' : Rare (T + 1) P') : Rare T fun ω => P ω ∨ P' ω :=
  (Law.pr_or_le _ _ _).trans ((add_le_add h h').trans_eq (by field_simp; ring))

/-- Union bound for a family of at most `2 ^ k` events. -/
theorem Rare.exists_mem {σ : Type} {k : ℕ} (s : Finset σ) (hs : s.card ≤ 2 ^ k) {Q : σ → Ω → Prop}
    (h : ∀ j ∈ s, Rare (T + k) (Q j)) : Rare T fun ω => ∃ j ∈ s, Q j ω :=
  calc ((unif Ω).pr fun ω => ∃ j ∈ s, Q j ω) ≤ (unif Ω).pr fun ω => ∃ j : s, Q j ω :=
        Law.pr_mono _ fun _ ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩
    _ ≤ Fintype.card s * (1 / 2 ^ (T + k)) := Law.pr_exists_le_card_mul_const _ fun j => h j j.2
    _ ≤ 2 ^ k * (1 / 2 ^ (T + k)) := by
        gcongr
        exact_mod_cast (Fintype.card_coe s).trans_le hs
    _ = 1 / 2 ^ T := by field_simp; ring

/-- Union bound for events indexed by all strings of one length. -/
theorem Rare.exists {σ : Type} [Bits σ] [Faithful σ] [Finite σ] {Q : σ → Ω → Prop}
    (h : ∀ j, Rare (T + len σ) (Q j)) : Rare T fun ω => ∃ j, Q j ω :=
  have := Fintype.ofFinite σ
  (Rare.exists_mem .univ card_le_two_pow_len fun j _ => h j).mono fun _ ⟨j, e⟩ => ⟨j, Finset.mem_univ j, e⟩

/-- Rarity is preserved when the sample space is changed by a bijection. -/
theorem Rare.comp_equiv (e : X ≃ Ω) (h : Rare T P) : Rare T fun ω => P (e ω) := by
  rwa [Rare, ← pr_law, law_bijective e.bijective]

/-- If an event on a product is rare in each fiber over the first factor, then it is rare. -/
theorem Rare.prod {Q : X → Ω → Prop} (h : ∀ x, Rare T (Q x)) : Rare T fun p : X × Ω => Q p.1 p.2 :=
  (pr_unif_prod _).trans_le ((unif X).ex_le_const h)

/-- A rare event, read on the first coordinate of a tuple alone, stays rare. -/
theorem Rare.head {d : ℕ} (h : Rare T P) : Rare T fun ω : Fin (d + 1) → Ω => P (ω 0) :=
  (Rare.prod (X := Fin d → Ω) fun _ => h).comp_equiv
    ((Fin.consEquiv fun _ => Ω).symm.trans (Equiv.prodComm _ _))

/-- If an event is rare for each fixed value of the first coordinate, then it is rare. -/
theorem Rare.tail {d : ℕ} {Q : Ω → (Fin d → Ω) → Prop} (h : ∀ ω₀, Rare T (Q ω₀)) :
    Rare T fun ω : Fin (d + 1) → Ω => Q (ω 0) (Fin.tail ω) :=
  (Rare.prod h).comp_equiv (Fin.consEquiv fun _ => Ω).symm

/-- Averaging argument: when the event is rare at each point, there is a coin string for which few points
are bad. -/
theorem exists_rare_of_forall_rare {Q : X → Ω → Prop} (h : ∀ x, Rare T (Q x)) : ∃ ω, Rare T fun x => Q x ω :=
  ((unif Ω).exists_le_ex fun ω => (unif X).pr fun x => Q x ω).imp fun _ hω =>
    hω.trans ((pr_unif_prod _).ge.trans ((Rare.prod h).comp_equiv (Equiv.prodComm _ _)))

/-- If an event has probability at most one half, there is an outcome at which it does not hold. -/
theorem exists_not_of_rare (h : Rare 1 P) : ∃ ω, ¬P ω := by
  by_contra! all
  norm_num [Rare, Law.pr, all] at h

/-- For a map defined on short strings, a uniform string rarely equals the sum of two of its values. -/
theorem rare_eq_add {V W : Type} [Bits V] [Faithful V] [Finite V] [Bits W] [AddCommGroup W] [LinearBits W] [Finite W]
    {Z : Ω → W} (hZ : law Z = unif W) (g : V → W) (h : T + 2 * len V ≤ len W) :
    Rare T fun ω => ∃ v v', Z ω = g v + g v' := by
  have few : (2 : ℝ) ^ len (V × V) ≤ 1 / 2 ^ T * 2 ^ len W := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add, len_prod]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have := pr_mem_range_le few fun p => g p.1 + g p.2
  rw [← hZ] at this
  exact (Law.pr_mono _ fun _ ⟨v, v', e⟩ => ⟨(v, v'), e⟩).trans this

end Pke

import RandomizedEncodings.Garbling.Formulas

/-! # All the steps at once (Lemma 7.8)

After each step, every label gets a fresh random pair, and two public bits correct for the change. The next step then
works on coins, and does not wait for the one before. The public bits are formulas of the depth of one step, so they
have local encodings. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

variable {ℓ J u D : ℕ} {σ : Type} {S S' : Set (Str ℓ → F2)}

/-- The pairs have depth `d` in the coins. -/
def PairsInDepth (pairs : (σ → F2) → Fin J → F2 × F2) (d : ℕ) : Prop :=
  HasMapDepth (fun x i => (pairs x i).1) d ∧ HasMapDepth (fun x i => (pairs x i).2) d

/-- Any `J` labels of members of `S`, with pairs of depth `d`, have a local encoding of size `N J` and decoder
depth `D`. -/
def LocalLabels (S : Set (Str ℓ → F2)) (d : ℕ) (N : ℕ → ℕ) (D : ℕ) : Prop :=
  ∀ (σ : Type) (J : ℕ) (ψ : Fin J → Str ℓ → F2) (pairs : (σ → F2) → Fin J → F2 × F2), (∀ i, ψ i ∈ S) →
    PairsInDepth pairs d → HasLocalEncoding (fun z x => labels ψ (pairs x) z) (N J) D

theorem LocalLabels.mono {d D' : ℕ} {N N' : ℕ → ℕ} (h : LocalLabels S d N D) (hS : S' ⊆ S) (hN : ∀ J, N J ≤ N' J)
    (hD : D ≤ D') : LocalLabels S' d N' D' :=
  fun σ J ψ pairs hψ hpairs => (h σ J ψ pairs (fun i => hS (hψ i)) hpairs).mono (hN J) hD

/-- A linear form is a formula of depth `u` in the input. -/
theorem localLabels_linearForms (hℓ : ℓ ≤ 2 ^ u) :
    LocalLabels (linearForms ℓ) 0 (fun J => J * 8 ^ (11 * u)) (2 * (11 * u)) := by
  intro σ J ψ pairs hψ hpairs
  have formula (i) : HasDepth (Set.range (outputBit (id : Str ℓ → Str ℓ))) u (ψ i) :=
    (HasDepth.of_mem_span (d := 0) (k := u) (hψ i) (by simpa using hℓ) fun j =>
      .input (Set.mem_range_self j)).mono (by omega)
  simpa using HasLocalEncoding.each (f := fun z x => labels ψ (pairs x) z) fun i =>
    Labelable.of_hasDepth (formula i) (fun z (_ : σ → F2) => z) (Set.forall_mem_range.2 Labelable.input)
      σ _ _ isWiring_id (hpairs.1 i) σ _ _ isWiring_id (hpairs.2 i)

/-- **Lemma 7.8.** With three coins `μ, α', β'`, the label `α ψ + β` is encoded by the labels `ψ + μ` and `α' ψ + β'`
and the public bits `γ = α + α'` and `γ μ + β + β'`. -/
theorem LocalLabels.fresh {N : ℕ → ℕ} (h : LocalLabels S 0 N D) (hD : 2 * (11 * (u + 3)) ≤ D) :
    LocalLabels S u (fun J => N (J * 2) + J * 2 * 8 ^ (11 * (u + 3)) + J * 3) (D + 2) := by
  intro σ J ψ pairs hψ hpairs
  let X := σ ⊕ Fin J × Option Bool → F2
  let μ (x : X) i := x (.inr (i, none))
  let α' (x : X) i := x (.inr (i, some true))
  let β' (x : X) i := x (.inr (i, some false))
  let newPair (x : X) (j : Fin J × Bool) : F2 × F2 := bif j.2 then (1, μ x j.1) else (α' x j.1, β' x j.1)
  let newLabel (z : Str ℓ) (x : X) (j : Fin J × Bool) := (newPair x j).1 * ψ j.1 z + (newPair x j).2
  let γ (x : X) i := (pairs (old x) i).1 + α' x i
  let correction (_ : Str ℓ) (x : X) (j : Fin J × Bool) :=
    bif j.2 then γ x j.1 else γ x j.1 * μ x j.1 + ((pairs (old x) j.1).2 + β' x j.1)
  let decode (w : Bool × Fin J × Bool → F2) i :=
    w (false, i, true) * w (true, i, true) + (w (true, i, false) + w (false, i, false))
  have perfect : Randomizes (fun z x => labels ψ (pairs x) z)
      (fun z x (j : Bool × Fin J × Bool) => (bif j.1 then newLabel else correction) z x j.2) decode := by
    refine .of_masked
      (fun p r c => c.2.elim (1 * ψ c.1 p.1) (fun b => bif b then (pairs p.2 c.1).1 else r (c.1, some true) * ψ c.1 p.1)
        + r c)
      (fun value m j => bif j.1 then m (j.2.1, bif j.2.2 then none else some false) else
        bif j.2.2 then m (j.2.1, some true) else
          value j.2.1 + m (j.2.1, some true) * m (j.2.1, none) + m (j.2.1, some false)) ?_ ?_ ?_
    · intro p r r' e
      have slopes (i) : r (i, some true) = r' (i, some true) := add_left_cancel (congrFun e (i, some true))
      exact funext fun c => by simpa [slopes] using congrFun e c
    · intro p r
      funext j
      rcases j with ⟨_ | _, i, _ | _⟩
      exacts [(by decide : ∀ α β ψ μ α' β' : F2, (α + α') * μ + (β + β') =
        α * ψ + β + (α + α') * (1 * ψ + μ) + (α' * ψ + β')) _ _ (ψ i p.1) _ _ _, rfl, rfl, rfl]
    · exact fun _ _ => funext fun _ => (by decide : ∀ v a w : F2, a + (w + (v + a + w)) = v) _ _ _
  have shallow : HasMapDepth decode 2 := fun i =>
    ((HasDepth.coord (d := 0) (false, i, true)).mul (.coord (true, i, true))).add
      ((HasDepth.coord (true, i, false)).add (.coord (false, i, false)))
  have labels_local : HasLocalEncoding newLabel (N (J * 2)) D := by
    obtain ⟨e⟩ : Nonempty (Fin (J * 2) ≃ Fin J × Bool) := Finite.card_eq.1 (by simp)
    have wires : ∀ j, IsWire (fun x => (newPair x j).1) ∧ IsWire fun x => (newPair x j).2
      | (i, true) => ⟨.const 1, isWire_coin (i, none)⟩
      | (i, false) => ⟨isWire_coin (i, some true), isWire_coin (i, some false)⟩
    exact ((h _ _ (fun j => ψ (e j).1) (fun x j => newPair x (e j)) (fun _ => hψ _)
      ⟨fun j => (wires (e j)).1, fun j => (wires (e j)).2⟩).reindex e.symm e.symm.surjective).congr
        fun z x j => by simp [labels, newLabel]
  have corrections_local : HasLocalEncoding correction (J * 2 * 8 ^ (11 * (u + 3))) D := by
    have hα := (hpairs.1.comp (isWiring_old (ρ := Fin J × Option Bool))).mono (zero_add u).le
    have hβ := (hpairs.2.comp (isWiring_old (ρ := Fin J × Option Bool))).mono (zero_add u).le
    have hγ (i) := (hα i).add (.coord (Sum.inr (i, some true)))
    refine (HasLocalEncoding.each (N := 8 ^ (11 * (u + 3))) ?_).mono (by simp) hD
    rintro ⟨i, _ | _⟩
    · exact (((hγ i).mul (.coord (Sum.inr (i, none)))).add
        (((hβ i).add (.coord (Sum.inr (i, some false)))).mono (by omega))).hasLocalEncoding
    · exact ((hγ i).mono (by omega)).hasLocalEncoding
  have both := HasLocalEncoding.concat (f := fun b => bif b then newLabel else correction) (D := D)
    (N := fun b => bif b then N (J * 2) else J * 2 * 8 ^ (11 * (u + 3))) (Bool.rec corrections_local labels_local)
  exact (HasLocalEncoding.of_randomizes perfect (by simp) shallow.hasCircuit both).mono (by simp) le_rfl

/-- A step turns labels whose pairs are coins into labels whose pairs have the depth of the step. -/
theorem LocalLabels.step {ρ K : ℕ} {N : ℕ → ℕ} (h : LocalLabels S' u N D) (hN : Monotone N)
    (step : HasStep ρ K u S S') : LocalLabels S 0 (fun J => N (ρ * (J + K)) + ρ * (J + K) * 2 ^ u) (D + u) := by
  intro σ J ψ pairs hψ hpairs
  obtain ⟨m, hm, φ, E, decode, hφ, hdecode, encoder_depth, decoder_depth⟩ := step J ψ hψ
  let argument (x : σ ⊕ Fin (m - J) → F2) := (pairs (old x), fun c => x (.inr c))
  have perfect : Randomizes (fun z x => labels ψ (pairs x) z) (fun z x => labels φ (E.encoder (argument x)) z) decode :=
    ⟨fun p r => hdecode p.1 ▸ E.correct p.1 (pairs p.2) r,
      fun p p' e => .of_law_eq (E.hides (pairs := pairs p.2) (pairs' := pairs p'.2) (by rw [hdecode, hdecode]) e)⟩
  have new_pairs (j) : HasDepth (Set.range fun i (x : σ ⊕ Fin (m - J) → F2) => x i) u
      fun x => bit j (E.encoder (argument x)) := by
    refine ((encoder_depth j).subst (e := 0) argument (Set.forall_mem_range.2 ?_)).mono (by omega)
    rintro (⟨i, _ | _⟩ | ⟨c, _⟩)
    exacts [IsWire.comp (hpairs.1 i) isWiring_old, IsWire.comp (hpairs.2 i) isWiring_old, isWire_coin c]
  have shallow : HasMapDepth decode u := fun i =>
    (decoder_depth ⟨i, ()⟩).of_subset (Set.range_subset_iff.2 fun j => ⟨j.1, rfl⟩)
  have pos : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  refine (HasLocalEncoding.of_randomizes (s := m * 2 ^ u) perfect ?_ (shallow.hasCircuit.mono ?_ le_rfl)
    (h _ m φ _ hφ ⟨fun j => new_pairs ⟨j, .inl ()⟩, fun j => new_pairs ⟨j, .inr ()⟩⟩)).mono
      (Nat.add_le_add (hN hm) (Nat.mul_le_mul_right _ hm)) le_rfl
  · exact (Nat.card_fin _).trans_le ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ pos))
  · exact Nat.mul_le_mul (by simpa using E.le) (Nat.sub_le _ _)

/-- So each step multiplies the size by four times its rate, and adds `u + 2` to the depth of the decoder. -/
theorem localLabels_of_steps {r K : ℕ} {S : ℕ → Set (Str ℓ → F2)} {ρ : ℕ → ℕ} (hℓ : ℓ ≤ 2 ^ u)
    (bottom : S 0 ⊆ linearForms ℓ) (steps : ∀ i < r, 1 ≤ ρ i ∧ HasStep (ρ i) K u (S (i + 1)) (S i)) :
    LocalLabels (S r) 0 (fun J => (∏ i ∈ range r, 4 * ρ i) * (6 * 8 ^ (11 * (u + 3))) * (J + K))
      (2 * (11 * (u + 3)) + r * (u + 2)) := by
  have formulas : 8 ^ (11 * u) ≤ 8 ^ (11 * (u + 3)) := Nat.pow_le_pow_right (by omega) (by omega)
  have decoders : 2 ^ u ≤ 8 ^ (11 * (u + 3)) :=
    (Nat.pow_le_pow_left (by omega) u).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have pos : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  induction r with
  | zero =>
    refine (localLabels_linearForms hℓ).mono bottom (fun J => ?_) (by omega)
    rw [range_zero, prod_empty, one_mul, mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  | succ r ih =>
    obtain ⟨hρ, step⟩ := steps r r.lt_succ_self
    have rates : 1 ≤ ∏ i ∈ range r, 4 * ρ i :=
      prod_pos fun i hi => Nat.mul_pos (by omega) (steps i (by have := mem_range.1 hi; omega)).1
    refine (((ih fun i hi => steps i (by omega)).fresh (Nat.le_add_right _ _)).step
      (fun J J' _ => by gcongr) step).mono subset_rfl (fun J => ?_) (by rw [Nat.succ_mul r]; omega)
    rw [prod_range_succ]
    generalize 8 ^ (11 * (u + 3)) = U at *
    generalize ∏ i ∈ range r, 4 * ρ i = R at *
    have padding : K ≤ ρ r * (J + K) := (Nat.le_add_left K J).trans (Nat.le_mul_of_pos_left _ hρ)
    have overhead : 2 * U + 3 + 2 ^ u ≤ R * (6 * U) := le_trans (by omega) (Nat.le_mul_of_pos_left _ rates)
    calc _ = R * (6 * U) * (ρ r * (J + K) * 2 + K) + (2 * U + 3 + 2 ^ u) * (ρ r * (J + K)) := by ring
      _ ≤ R * (6 * U) * (ρ r * (J + K) * 2 + ρ r * (J + K)) + R * (6 * U) * (ρ r * (J + K)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ overhead)
      _ = _ := by ring

end RandomizedEncodings

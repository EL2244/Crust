import PolynomialFactoring.Rank.Sorts

/-!
# Counting extensions

If two objects have the same type, their extensions by an object of any sort can be matched type by type
(`Same.matching`). This is the source of all the operations of Section 8.1. It holds for points by assumption, for
tuples by induction, and for objects because they can be counted through their codes.
-/

noncomputable section

namespace PolynomialFactoring

open Classical Finset

/-- Two maps that hit each block equally often differ, up to blocks, by a permutation. -/
theorem exists_perm_of_card_eq {C Z : Type} [Fintype C] {r : Z → Z → Prop} (hr : Equivalence r) {f g : C → Z}
    (h : ∀ z, #{c | r (f c) z} = #{c | r (g c) z}) : ∃ σ : C ≃ C, ∀ c, r (f c) (g (σ c)) := by
  let s : Setoid Z := ⟨r, hr⟩
  have e (q : Quotient s) : {c // Quotient.mk s (f c) = q} ≃ {c // Quotient.mk s (g c) = q} := by
    refine Fintype.equivOfCardEq ?_
    obtain ⟨z, rfl⟩ := q.exists_rep
    have count (f : C → Z) : Fintype.card {c // Quotient.mk s (f c) = Quotient.mk s z} = #{c | r (f c) z} := by
      rw [Fintype.card_subtype]
      exact congrArg _ (filter_congr fun _ _ => Quotient.eq)
    rw [count, count, h]
  exact ⟨.ofFiberEquiv e, fun c => Quotient.exact (Equiv.ofFiberEquiv_map e c).symm⟩

variable {Ω A C ι κ : Type} [Fintype Ω] [Coding Ω A] [Coding Ω C]

/-- Objects are counted by counting their codes, each with the weight one over the number of codes of its object. -/
theorem card_eq_sum_codes [Fintype C] (P : C → Prop) :
    (#{c | P c} : ℚ) = ∑ v : Fin (len Ω C) → Ω,
      if ∃ c, Codes v c ∧ P c then (#{x : Fin (len Ω C) → Ω | ∃ c : C, Codes v c ∧ Codes x c} : ℚ)⁻¹ else 0 := by
  have one (c : C) : ∑ v : Fin (len Ω C) → Ω with Codes v c, (#{x : Fin (len Ω C) → Ω | Codes x c} : ℚ)⁻¹ = 1 := by
    obtain ⟨v, hv⟩ := exists_code (Ω := Ω) c
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (card_pos.2 ⟨v, by simpa using hv⟩).ne'
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← sum_congr rfl fun c _ => one c]
  simp only [sum_filter (fun v : Fin (len Ω C) → Ω => Codes v _)]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with h
  · obtain ⟨c, hc, p⟩ := h
    have only (c' : C) : Codes v c' ↔ c' = c := ⟨(Coding.unique · hc), (· ▸ hc)⟩
    simp [only, p]
  · exact sum_eq_zero fun c hc => ite_eq_right fun k => h ⟨c, k, by simpa using hc⟩

omit [Fintype Ω] in
theorem Likeness.of_entries {R : Likeness Ω} {u v : ι → Ω} {u' v' : κ → Ω} (parts : ∀ π : κ → ι, R (u ∘ π) (v ∘ π))
    (h : ∀ j, ∃ i, u i = u' j ∧ v i = v' j) : R u' v' := by
  choose π hu hv using h
  rw [← funext hu, ← funext hv]
  exact parts π

omit [Fintype Ω] in
theorem Likeness.IsCoherent.of_entries {R : Likeness Ω} (hR : R.IsCoherent) {u v : ι → Ω} {u' v' : κ → Ω} (r : R u v)
    (h : ∀ j, ∃ i, u i = u' j ∧ v i = v' j) : R u' v' := Likeness.of_entries (hR.parts r) h

/-- If extensions by a point can be matched, so can extensions by a tuple. -/
theorem Likeness.matching_of_counts {R : Likeness Ω} {w : ℕ}
    (parts : ∀ {ι κ : Type} {u v : ι → Ω}, R u v → ∀ π : κ → ι, R (u ∘ π) (v ∘ π))
    (counts : ∀ {ι : Type} [Fintype ι] {u v : ι → Ω}, Fintype.card ι < w → R u v →
      ∃ σ : Ω ≃ Ω, ∀ a, R (Sum.elim u ![a]) (Sum.elim v ![σ a]))
    [Fintype ι] {u v : ι → Ω} (r : R u v) (l : ℕ) (le : Fintype.card ι + l ≤ w) :
    ∃ σ : (Fin l → Ω) ≃ (Fin l → Ω), ∀ x, R (Sum.elim u x) (Sum.elim v (σ x)) := by
  induction l with
  | zero => exact ⟨.refl _, fun x => of_entries (parts r) (Sum.rec (fun i => ⟨i, rfl, rfl⟩) (·.elim0))⟩
  | succ l ih =>
    obtain ⟨σ, hσ⟩ := ih (by omega)
    choose τ hτ using fun x => counts (by simp; omega) (hσ x)
    refine ⟨((Equiv.prodComm ..).trans (Fin.consEquiv fun _ => Ω)).permCongr (σ.prodShear τ), fun z =>
      of_entries (parts (hτ (Fin.tail z) (z 0))) ?_⟩
    rintro (i | j)
    · exact ⟨.inl (.inl i), rfl, rfl⟩
    · cases j using Fin.cases with
      | zero => exact ⟨.inr 0, rfl, rfl⟩
      | succ j => exact ⟨.inl (.inr j), rfl, rfl⟩

theorem Likeness.IsCoherent.matching {R : Likeness Ω} (hR : R.IsCoherent) [Fintype ι] {u v : ι → Ω} (r : R u v) (l : ℕ)
    (le : Fintype.card ι + l ≤ shortLength) :
    ∃ σ : (Fin l → Ω) ≃ (Fin l → Ω), ∀ x, R (Sum.elim u x) (Sum.elim v (σ x)) :=
  matching_of_counts hR.parts (fun h => hR.counts h.le) r l le

namespace Coloring

variable {M : Coloring Ω} {a a' a'' : A}

theorem rel_of_entries {u v : ι → Ω} {u' v' : κ → Ω} (r : M.Rel u v) (h : ∀ j, ∃ i, u i = u' j ∧ v i = v' j) :
    M.Rel u' v' := M.regular.of_entries r h

private theorem fits (M : Coloring Ω) (A C : Type) [Coding Ω A] [Coding Ω C] [M.Short 1 A] [M.Short 1 C] :
    Fintype.card (Fin (len Ω A)) + len Ω C ≤ shortLength := by
  rw [Fintype.card_fin]
  exact M.len_le (A × C)

theorem Same.trans [short : M.Short 1 A] (h : M.Same a a') (k : M.Same a' a'') : M.Same a a'' := by
  obtain ⟨u', u, r, hu', hu⟩ := h.symm.exists_codes
  obtain ⟨v', v'', r', hv', hv''⟩ := k.exists_codes
  obtain ⟨σ, hσ⟩ := M.regular.matching r _ (fits M A A)
  obtain ⟨z, hz, kz⟩ := short.invariant (π := .inl) (π' := .inr) (hσ v') hu' hv'
  obtain rfl : z = a := Coding.unique hz hu
  have E := M.regular.equivalence (Fin (len Ω A))
  exact .of_codes (E.trans (E.symm (M.regular.parts (hσ v') .inr)) r') kz hv''

theorem same_equivalence [M.Short 1 A] : Equivalence (M.Same (A := A)) := ⟨.refl, .symm, .trans⟩

variable (C) in
theorem Same.matching_codes [M.Short 1 A] [M.Short 1 C] (h : M.Same a a') :
    ∃ σ : (Fin (len Ω C) → Ω) ≃ (Fin (len Ω C) → Ω), ∀ v, M.Same (a, v) (a', σ v) :=
  let ⟨_, _, r, hu, hu'⟩ := h.exists_codes
  let ⟨σ, hσ⟩ := M.regular.matching r _ (fits M A C)
  ⟨σ, fun v => ⟨_, _, _, hσ v, within_pair.2 ⟨⟨.inl, hu, hu'⟩, .inr, rfl, rfl⟩⟩⟩

/-- A tuple that is matched with a code is a code, and the two objects can be added. -/
theorem Same.decode [short : M.Short 0 C] {v v' : Fin (len Ω C) → Ω} {c : C} (h : M.Same (a, v) (a', v'))
    (hc : Codes v c) : ∃ c' : C, Codes v' c' ∧ M.Same ((a, v), c) ((a', v'), c') := by
  obtain ⟨_, x, y, r, within⟩ := h
  obtain ⟨π, (rfl : x ∘ π = v), (rfl : y ∘ π = v')⟩ := (within_pair.1 within).2
  obtain ⟨c', hc', -⟩ := short.invariant r hc hc
  exact ⟨c', hc', _, x, y, r, within_pair.2 ⟨within, π, hc, hc'⟩⟩

/-- An object can be carried along. -/
theorem Same.extend [M.Short 1 A] [M.Short 1 C] (h : M.Same a a') (c : C) : ∃ c', M.Same (a, c) (a', c') := by
  obtain ⟨σ, hσ⟩ := h.matching_codes C
  obtain ⟨v, hv⟩ := exists_code (Ω := Ω) c
  obtain ⟨c', -, k⟩ := (hσ v).decode hv
  exact ⟨c', by rearrange k⟩

theorem Same.codes_alike [short : M.Short 0 C] {v x v' x' : Fin (len Ω C) → Ω} (h : M.Same (v, x) (v', x')) :
    (∃ c : C, Codes v c ∧ Codes x c) → ∃ c : C, Codes v' c ∧ Codes x' c := by
  obtain ⟨_, y, z, r, within⟩ := h
  obtain ⟨⟨π, (rfl : y ∘ π = v), (rfl : z ∘ π = v')⟩, ρ, (rfl : y ∘ ρ = x), (rfl : z ∘ ρ = x')⟩ := within_pair.1 within
  exact fun ⟨c, hv, hx⟩ => short.invariant r hv hx

variable (C) in
/-- The extensions of two objects of one type can be matched type by type. -/
theorem Same.matching [Fintype C] [M.Short 2 A] [M.Short 2 C] (h : M.Same a a') :
    ∃ σ : C ≃ C, ∀ c, M.Same (a, c) (a', σ c) := by
  refine exists_perm_of_card_eq (M.same_equivalence (A := A × C)) (f := (a, ·)) (g := (a', ·)) fun z => ?_
  obtain ⟨σ, hσ⟩ := h.matching_codes C
  rw [← Nat.cast_inj (R := ℚ), card_eq_sum_codes (Ω := Ω), card_eq_sum_codes (Ω := Ω) fun c => M.Same (a', c) z]
  refine Fintype.sum_equiv σ _ _ fun v => ?_
  have carry {a a' : A} {v v' : Fin (len Ω C) → Ω} (k : M.Same (a, v) (a', v')) :
      (∃ c, Codes v c ∧ M.Same (a, c) z) → ∃ c, Codes v' c ∧ M.Same (a', c) z := fun ⟨c, hc, hz⟩ =>
    let ⟨c', hc', k⟩ := k.decode hc
    ⟨c', hc', Same.trans (Same.symm (by rearrange k)) hz⟩
  obtain ⟨τ, hτ⟩ := Same.matching_codes C (show M.Same v (σ v) by rearrange hσ v)
  refine if_congr ⟨carry (hσ v), carry (hσ v).symm⟩ ?_ rfl
  congr 2
  exact card_equiv τ fun x => by
    simpa only [mem_filter, mem_univ, true_and] using ⟨(hτ x).codes_alike, (hτ x).symm.codes_alike⟩

end Coloring

end PolynomialFactoring

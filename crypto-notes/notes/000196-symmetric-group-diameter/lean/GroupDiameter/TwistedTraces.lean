import GroupDiameter.Halves
import GroupDiameter.Tuples

/-! # Twisted traces (Section 5)

The twisted trace `T_ℓ(ν, π)` counts the tuples that a sample from `ν` rearranges according to `π`. As a trace, it
controls the doubled walk (Corollary 5.2). As a count, it is small when `π` has long cycles, since one entry on a cycle
determines all the others (Lemma 5.3). -/

noncomputable section

open Equiv Finset Matrix UnitaryRep
open Equiv.Perm (viaEmbeddingHom)

namespace GroupDiameter

variable {n h j ℓ t : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ν : Law (Perm (Fin n))}

/-- The tuples whose entries `σ` rearranges according to `π`. The coordinates may be any finite set. -/
def rearranged (σ : Perm (Fin n)) (π : Perm ι) : Finset (ι ↪ Fin n) := {x | ∀ i, σ (x i) = x (π i)}

@[simp] theorem mem_rearranged {σ : Perm (Fin n)} {π : Perm ι} {x : ι ↪ Fin n} :
    x ∈ rearranged σ π ↔ ∀ i, σ (x i) = x (π i) := by simp [rearranged]

/-- The twisted trace `T_ℓ(ν, π)`. -/
def twistedTrace (ν : Law (Perm (Fin n))) (π : Perm ι) : ℝ := ν.ex fun σ => #(rearranged σ π)

theorem twistedTrace_nonneg (π : Perm ι) : 0 ≤ twistedTrace ν π := ν.ex_nonneg _ fun _ => Nat.cast_nonneg _

/-- The names of the coordinates do not matter. -/
theorem twistedTrace_permCongr (e : ι ≃ κ) (π : Perm ι) : twistedTrace ν (e.permCongr π) = twistedTrace ν π := by
  refine ν.ex_congr fun σ => congrArg _ (card_equiv (e.embeddingCongr (.refl _)) fun x => ?_).symm
  simp [e.surjective.forall, Equiv.embeddingCongr]

/-! ## As a trace -/

/-- The representation `R` of `Sym(ℓ)` that reorders the coordinates of a tuple. -/
def reorder (n ℓ : ℕ) : UnitaryRep (Perm (Fin ℓ)) (Tuple n ℓ) :=
  letI : MulAction (Perm (Fin ℓ)) (Tuple n ℓ) :=
    { smul π x := π.symm.toEmbedding.trans x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  ofMulAction _ _

theorem reorder_apply (π : Perm (Fin ℓ)) (y x : Tuple n ℓ) :
    reorder n ℓ π y x = if y = π.symm.toEmbedding.trans x then 1 else 0 := rfl

/-- The walk does the same thing to every coordinate, so it commutes with reordering them. -/
theorem transform_mul_reorder (π : Perm (Fin ℓ)) :
    transform (tuples n ℓ) ν * reorder n ℓ π = reorder n ℓ π * transform (tuples n ℓ) ν := by
  refine fourier_mul_of_mem_intertwiners (fun g => (ν.mass g : ℂ)) fun σ => ?_
  ext y x
  simp only [Matrix.mul_apply, reorder_apply, ofMulAction_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  rfl

/-- Equation (5). -/
theorem twistedTrace_eq_trace (π : Perm (Fin ℓ)) :
    twistedTrace ν π = (transform (tuples n ℓ) ν * reorder n ℓ π).trace.re := by
  rw [re_trace_transform_mul]
  refine ν.ex_congr fun σ => ?_
  have (x : Tuple n ℓ) : x = σ • π.symm.toEmbedding.trans x ↔ ∀ i, σ (x i) = x (π i) := by
    rw [eq_comm, DFunLike.ext_iff, π.surjective.forall]
    simp
  simp [trace, Matrix.mul_apply, reorder_apply, ofMulAction_apply, this, rearranged]
  congr

/-- Inequality (6): twisting cannot raise the trace. -/
theorem twistedTrace_le (hν : PositiveDefinite ν) (π : Perm ι) : twistedTrace ν π ≤ fixedTuples (Fintype.card ι) ν := by
  rw [← twistedTrace_permCongr (Fintype.equivFin ι), twistedTrace_eq_trace, fixedTuples_eq_tr]
  exact re_trace_mul_unitary_le (hν _) (mem_unitaryGroup _ _)

/-- **Corollary 5.2.** The trace of the doubled walk is at most the mean square of the twisted traces, over the
permutations of half the coordinates. -/
theorem fixedTuples_sq_le_ex_twistedTrace_sq (hν : PositiveDefinite ν) (e : Fin h ↪ Fin ℓ) (half : 2 * h ≤ ℓ) :
    fixedTuples ℓ (ν ^ 2) ≤ (unif (Perm (Fin h))).ex fun π => twistedTrace ν (viaEmbeddingHom e π) ^ 2 := by
  simp only [fixedTuples_eq_tr, tr, map_pow, twistedTrace_eq_trace]
  exact trace_sq_le_ex_twisted_sq (reorder n ℓ) (hν _) transform_mul_reorder e half

/-! ## As a count -/

open Classical in
/-- Each cycle of `π` through a coordinate in `R` costs a single factor `n`, however long it is. -/
theorem twistedTrace_le_of_cycles (hν : PositiveDefinite ν) (π : Perm ι) (R : Finset ι) (ht : t ≤ n)
    (cover : Fintype.card ι ≤ t + #{i | ∃ r ∈ R, π.SameCycle r i}) : twistedTrace ν π ≤ n ^ #R * fixedTuples t ν := by
  let Rest := {i // ¬∃ r ∈ R, π.SameCycle r i}
  let π' : Perm Rest := π.subtypePerm (by simp)
  -- A rearranged tuple is determined by its entries in `R` and its entries outside these cycles.
  have count (σ : Perm (Fin n)) : #(rearranged σ π) ≤ n ^ #R * #(rearranged σ π') := by
    have along {x} (hx : x ∈ rearranged σ π) (k : ℕ) (r : ι) : x ((π ^ k) r) = (σ ^ k) (x r) :=
      Function.Semiconj.iterate_right (fun i => (mem_rearranged.1 hx i).symm) k r
    refine (card_le_card_of_injOn (t := (univ : Finset (R → Fin n)) ×ˢ rearranged σ π')
      (fun x : ι ↪ Fin n => (fun r => x r, (Function.Embedding.subtype _).trans x)) ?_ ?_).trans (by simp)
    · exact fun x hx => mem_product.2 ⟨mem_univ _, mem_rearranged.2 fun i => mem_rearranged.1 hx i⟩
    · refine fun x hx y hy same => Function.Embedding.ext fun i => ?_
      by_cases hi : ∃ r ∈ R, π.SameCycle r i
      · obtain ⟨r, hr, cycle⟩ := hi
        obtain ⟨k, rfl⟩ := cycle.exists_nat_pow_eq
        rw [along hx, along hy]
        exact congrArg (fun p => (σ ^ k) (p.1 ⟨r, hr⟩)) same
      · exact congrArg (fun p => p.2 ⟨i, hi⟩) same
  have short : Fintype.card Rest ≤ t := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype]
    omega
  calc twistedTrace ν π ≤ n ^ #R * twistedTrace ν π' := by
        rw [twistedTrace, twistedTrace, ← Law.ex_const_mul]
        exact ν.ex_mono fun σ => by exact_mod_cast count σ
    _ ≤ n ^ #R * fixedTuples t ν := by grw [twistedTrace_le hν π', hν.fixedTuples_mono short ht]

/-- **Lemma 5.3.** The `⌈cyc(π) j / h⌉` longest cycles of `π` take care of the `j` new entries. -/
theorem twistedTrace_le_numCycles (hν : PositiveDefinite ν) (hn : t + j ≤ n) (hj : 1 ≤ j) (hjh : j ≤ h)
    (e : Fin h ↪ Fin (t + j)) (π : Perm (Fin h)) :
    twistedTrace ν (viaEmbeddingHom e π) ≤ (n : ℝ) ^ (1 + π.numCycles * j / h : ℝ) * fixedTuples t ν := by
  have h_pos : (0 : ℝ) < h := by exact_mod_cast hj.trans hjh
  have : Nonempty (Quotient (Perm.SameCycle.setoid π)) := ⟨Quotient.mk _ ⟨0, by omega⟩⟩
  have cyc_pos : 0 < π.numCycles := π.numCycles_eq_card_quotient ▸ Nat.card_pos
  let m := ⌈(π.numCycles * j / h : ℝ)⌉₊
  have enough : π.numCycles * j ≤ m * h := by
    exact_mod_cast (show (π.numCycles * j : ℝ) ≤ m * h from (div_le_iff₀ h_pos).1 (Nat.le_ceil _))
  obtain ⟨R, few, long⟩ := exists_long_cycles π (m := m)
    (Nat.ceil_le.2 ((div_le_iff₀ h_pos).2 (by exact_mod_cast Nat.mul_le_mul_left _ hjh)))
  rw [Fintype.card_fin] at long
  refine (twistedTrace_le_of_cycles hν _ (R.map e) (t := t) (by omega) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ fixedTuples_nonneg)
  · rw [Fintype.card_fin, Nat.add_le_add_iff_left]
    refine (Nat.le_of_mul_le_mul_left (enough.trans long) cyc_pos).trans
      (card_le_card_of_injOn e (fun a ha => ?_) e.injective.injOn)
    obtain ⟨r, hr, cycle⟩ : ∃ r ∈ R, π.SameCycle r a := by simpa using ha
    simpa using ⟨r, hr, sameCycle_viaEmbeddingHom cycle⟩
  · rw [card_map, ← Real.rpow_natCast, add_comm]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
    exact (Nat.cast_le.2 few).trans (Nat.ceil_lt_add_one (by positivity)).le

end GroupDiameter

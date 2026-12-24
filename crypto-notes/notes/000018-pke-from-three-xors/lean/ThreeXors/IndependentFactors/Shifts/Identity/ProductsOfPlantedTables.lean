import ThreeXors.IndependentFactors.Shifts.Identity.FiberSumsAndExpansions
import ThreeXors.IndependentFactors.Shifts.Reduction.AggregatesCoinsAndTables

/-! # The product of the planted tables (Lemma 27.3)

The tables planted in the two factors of a noise product are multiplied out. Summed over the noise products of a batch,
this gives the cross terms and each bin's own products, multiplied by the values of their unknowns, plus a known term at
the inputs (`sum_planted_mul`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- An unknown is a junta at the inputs, and a pair of wires on every other track. -/
theorem Ledger.IsPay.cases {S : Ledger} {h e i π} (p : S.IsPay h e i π) :
    (h ≠ .inp ∧ ∃ g, π = .pair g) ∨ h = .inp ∧ ∃ s, π = .sel s := by
  cases π with
  | pair g => exact .inl ⟨by rintro rfl; exact (p false).1, g, rfl⟩
  | sel s => exact .inr ⟨p.1, s, rfl⟩

namespace Engine
variable (S : Engine)

/-- The unknown of a cross term between two bins: the left wire of one with the right wire of the other, or the test
that their juntas have the given values. -/
private noncomputable def mixedUnknown : Payee S.toSetting → Payee S.toSetting → F2 → F2 → Payee S.toSetting
  | .pair g, .pair g', _, _ => .pair fun a => bif a then g' true else g false
  | .sel s, .sel s', e, e' => .sel (s.both e s' e')
  | π, _, _, _ => π

/-- The unknowns of all cross terms. -/
private noncomputable def mixedUnknowns : Finset (Payee S.toSetting) :=
  univ.image fun x : Σ u : S.Us, S.Tgs u × S.Tgs u × F2 × F2 => S.mixedUnknown x.2.1.1.2 x.2.2.1.1.2 x.2.2.2.1 x.2.2.2.2

private theorem mem_mixedUnknowns {u : S.Us} (y y' : S.Tgs u) (e e') :
    S.mixedUnknown y.1.2 y'.1.2 e e' ∈ S.mixedUnknowns :=
  mem_image.2 ⟨⟨u, y, y', e, e'⟩, mem_univ _, rfl⟩

private theorem cross_eq_zero (u : S.Us) {π} (h : π ∉ S.mixedUnknowns) : S.cross u π = 0 := by
  refine sum_eq_zero fun ty _ => sum_eq_zero fun y _ => sum_eq_zero fun y' _ => ?_
  have ne (e e') : π ≠ S.mixedUnknown y.1.2 y'.1.2 e e' := fun eq => h (eq ▸ S.mem_mixedUnknowns y y' e e')
  unfold crossAt
  split
  · next hy hy' => exact ite_eq_right (by simpa only [hy, hy', mixedUnknown] using ne 0 0)
  · next hy hy' =>
    exact sum_eq_zero fun e _ => sum_eq_zero fun e' _ => ite_eq_right (by simpa only [hy, hy', mixedUnknown] using ne e e')
  · rfl

/-- Only finitely many unknowns have cross terms. -/
theorem exists_cross_support : ∃ T' : Finset (Payee S.toSetting), ∀ u, ∀ π ∉ T', S.cross u π = 0 :=
  ⟨_, fun u _ => S.cross_eq_zero u⟩

end Engine

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) (y : S.Open) (c : S.Vec)

/-- The sum of the tables planted for a bin on one side of a noise product. -/
noncomputable def planted (u : S.Us) (ty : S.Ty) (a : Bool) (t : S.Tgs u) : S.Tb :=
  ∑ K : S.Cores (S.plane u.1 ty) a, μ.hat ω y c ⟨u, ty, t, a, K⟩

variable {u : S.Us} (ty : S.Ty) {t t' : S.Tgs u}

/-- Away from the inputs, a bin plants the value of a wire times its roots. -/
theorem planted_pair (h : u.1.chain ≠ .inp) {g} (hg : t.1.2 = .pair g) (a) :
    μ.planted ω y c u ty a t = (g a).elim 1 (μ.wval ω y c) * S.ev ω.1 (S.keys u ty 0 a t) := by
  rw [planted, Engine.keys, map_sum, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  simp only [hat, Engine.Pl.wire, Engine.Pl.factor, hg, h, ite_false]
  rw [S.ev_ex _ _ (.inr (by simp only [List.length_nil, Setting.depth]; omega))]

/-- At the inputs, a bin plants the roots that its junta selects. -/
theorem planted_junta (h : u.1.chain = .inp) {σ} (hσ : t.1.2 = .sel σ) (a) :
    μ.planted ω y c u ty a t = S.ev ω.1 (S.keys u ty (σ.f c) a t) := by
  rw [planted, Engine.keys, map_sum]
  refine sum_congr rfl fun K _ => ?_
  simp only [hat, Engine.Pl.wire, Engine.Pl.factor, hσ, h, ite_true, map_one, mul_one, Option.elim_some, treeWire]
  split_ifs <;> rfl

/-- The two sides of one bin multiply to the value of its unknown times the products of its roots. At the inputs, the
known product for the bit 0 is added. -/
private theorem planted_mul_self (t : S.Tgs u) :
    μ.planted ω y c u ty false t * μ.planted ω y c u ty true t =
      μ.unknownVal ω y c t.1.2 * ∑ e, S.ev ω.1 (S.keys u ty e false t * S.keys u ty e true t) +
      if u.1.chain = .inp then S.ev ω.1 (S.keys u ty 0 false t * S.keys u ty 0 true t) else 0 := by
  have sum (f : F2 → S.Tb) : ∑ e, f e = f 0 + f 1 := Fin.sum_univ_two f
  obtain ⟨h, g, hg⟩ | ⟨h, σ, hσ⟩ := t.2.pay.cases
  · simp only [μ.planted_pair ω y c ty h hg, hg, unknownVal, sum, S.keys_one h, h, ite_false, map_mul, map_zero]
    ring
  · simp only [μ.planted_junta ω y c ty h hσ, hσ, unknownVal, sum, h, ite_true, ← map_mul]
    obtain e | e := F2.eq_zero_or_one (σ.f c) <;> rw [e]
    · exact (zero_add _).symm.trans (congrArg (· + _) (zero_mul _).symm)
    · rw [show (fun _ => (1 : F2)) = (1 : S.Tb) from rfl, one_mul, add_right_comm, Table.add_self, zero_add]

/-- The left side of one bin times the right side of another gives their cross terms, times the values of the mixed
unknowns. -/
private theorem planted_mul_planted (t t' : S.Tgs u) {U : Finset (Payee S.toSetting)} (hU : S.mixedUnknowns ⊆ U) :
    μ.planted ω y c u ty false t * μ.planted ω y c u ty true t' =
      ∑ π ∈ U, μ.unknownVal ω y c π * S.ev ω.1 (S.crossAt u ty t t' π) := by
  have mem (e e') := hU (S.mem_mixedUnknowns t t' e e')
  have both : (u.1.chain ≠ .inp ∧ ∃ g g', t.1.2 = .pair g ∧ t'.1.2 = .pair g') ∨
      u.1.chain = .inp ∧ ∃ σ σ', t.1.2 = .sel σ ∧ t'.1.2 = .sel σ' := by
    have := t.2.pay.cases
    have := t'.2.pay.cases
    grind
  have single {π₀} (h : π₀ ∈ U) (f : S.P) :
      ∑ π ∈ U, μ.unknownVal ω y c π * S.ev ω.1 (if π = π₀ then f else 0) = μ.unknownVal ω y c π₀ * S.ev ω.1 f := by
    rw [sum_eq_single_of_mem π₀ h fun π _ ne => by rw [ite_eq_right ne, map_zero, mul_zero], ite_eq_left rfl]
  obtain ⟨h, g, g', hg, hg'⟩ | ⟨h, σ, σ', hσ, hσ'⟩ := both
  -- For pairs of wires there is one cross term, whose unknown has one wire from each bin.
  · simp only [hg, hg', Engine.mixedUnknown] at mem
    simp only [μ.planted_pair ω y c ty h hg, μ.planted_pair ω y c ty h hg', Engine.crossAt, hg, hg']
    rw [single (mem 0 0), map_mul]
    exact mul_mul_mul_comm ..
  -- For juntas there are four, and only the one for their actual values has a nonzero unknown.
  · simp only [hσ, hσ', Engine.mixedUnknown] at mem
    simp only [μ.planted_junta ω y c ty h hσ, μ.planted_junta ω y c ty h hσ', Engine.crossAt, hσ, hσ', map_sum, mul_sum,
      sum_comm (s := U)]
    rw [← map_mul, sum_eq_single (σ.f c) (fun e _ ne => sum_eq_zero fun e' _ => ?_) (by simp),
      sum_eq_single (σ'.f c) (fun e' _ ne => ?_) (by simp)] <;> rw [single (mem _ _)] <;> funext x
    · simp [unknownVal, Sel.both]
    · simp [unknownVal, Sel.both, ne.symm]
    · simp [unknownVal, Sel.both, ne.symm]

/-- Lemma 27.3: the product of the planted tables, summed over the noise products of a batch. The set `T'` contains
every unknown with a cross term. -/
theorem sum_planted_mul (u : S.Us) {T' : Finset (Payee S.toSetting)} (hT' : ∀ π ∉ T', S.cross u π = 0) :
    ∑ ty, (∑ t, μ.planted ω y c u ty false t) * ∑ t, μ.planted ω y c u ty true t =
      (∑ π ∈ T', μ.unknownVal ω y c π * S.ev ω.1 (S.cross u π) +
        ∑ t : S.Tgs u,
          μ.unknownVal ω y c t.1.2 * ∑ ty, ∑ e, S.ev ω.1 (S.keys u ty e false t * S.keys u ty e true t)) +
      if u.1.chain = .inp then ∑ ty, ∑ t, S.ev ω.1 (S.keys u ty 0 false t * S.keys u ty 0 true t) else 0 := by
  -- Two different bins give the cross terms.
  have cross : ∑ π ∈ T', μ.unknownVal ω y c π * S.ev ω.1 (S.cross u π) =
      ∑ ty, ∑ t, ∑ t' with t' ≠ t, μ.planted ω y c u ty false t * μ.planted ω y c u ty true t' := by
    rw [sum_subset (subset_union_left (s₂ := S.mixedUnknowns)) fun π _ hπ => by rw [hT' π hπ, map_zero, mul_zero]]
    simp only [Engine.cross, map_sum, mul_sum, sum_comm (s := T' ∪ S.mixedUnknowns),
      μ.planted_mul_planted ω y c _ _ _ (subset_union_right (s₁ := T'))]
  -- Split off the diagonal, where `planted_mul_self` applies.
  have split (ty t) : ∑ t', μ.planted ω y c u ty false t * μ.planted ω y c u ty true t' =
      μ.planted ω y c u ty false t * μ.planted ω y c u ty true t +
        ∑ t' with t' ≠ t, μ.planted ω y c u ty false t * μ.planted ω y c u ty true t' := by
    rw [filter_ne']
    exact (add_sum_erase _ _ (mem_univ t)).symm
  have diag :
      ∑ t : S.Tgs u, μ.unknownVal ω y c t.1.2 * ∑ ty, ∑ e, S.ev ω.1 (S.keys u ty e false t * S.keys u ty e true t) =
      ∑ ty, ∑ t : S.Tgs u, μ.unknownVal ω y c t.1.2 * ∑ e, S.ev ω.1 (S.keys u ty e false t * S.keys u ty e true t) := by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => mul_sum ..
  simp only [sum_mul_sum, split, planted_mul_self, sum_add_distrib, cross, diag]
  split_ifs
  · ring
  · simp only [sum_const_zero]
    ring

end Maps

end Pke.IndependentFactors.Shift

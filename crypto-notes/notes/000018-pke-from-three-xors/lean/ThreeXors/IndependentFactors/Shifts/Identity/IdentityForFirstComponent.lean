import ThreeXors.IndependentFactors.Shifts.Identity.CancellingOneBatch
import ThreeXors.IndependentFactors.Shifts.Identity.ExpandingNoiseProducts
import ThreeXors.IndependentFactors.Shifts.Identity.InitialAndFinalTerms
import ThreeXors.IndependentFactors.Shifts.Windows.InducedAndInitialTerms
import ThreeXors.IndependentFactors.Shifts.Windows.MovingTermsToInputs
import ThreeXors.IndependentFactors.Shifts.Windows.RemaindersAreCancellable

/-! # The identity for the first component (Theorem 27.6)

At the common zeros of the aggregates, what the reduction writes down equals the first component of the noise vector
plus the hidden bit times the shift (`Maps.first_component_identity`). The proof adds up the identities for the noise
products, the batches, the remainders and the terminals, in which every other term that depends on the hidden bits
occurs twice. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable (S : Engine)

/-- The categories that have a record. -/
private noncomputable def usedCategories : Finset (Bin S.toSetting) := univ.image S.bin

variable {S} in
/-- In a category without records, only 0 is cancellable. -/
private theorem eq_zero_of_no_records {b} (hb : b ∉ S.usedCategories) {f} (hf : f ∈ S.cancellable b) : f = 0 := by
  have : S.ents b = ∅ := filter_eq_empty_iff.2 fun x _ e => hb (e ▸ mem_image_of_mem _ (mem_univ x))
  simpa [cancellable, this] using hf

/-- A sum over all unknown terms, grouped by batch. -/
private theorem sum_by_batch {M : Type} [AddCommMonoid M] (f : S.Db → M) :
    ∑ d, f d = ∑ u : S.Us, ∑ d : S.Dbt u, f ⟨d.1, d.2.1⟩ := by
  rw [← Fintype.sum_sigma']
  refine (Fintype.sum_bijective (fun x : Σ u : S.Us, S.Dbt u => (⟨x.2.1, x.2.2.1⟩ : S.Db)) ⟨?_, fun d => ?_⟩ _ _
    fun _ => rfl).symm
  · rintro ⟨u, d, hd, e⟩ ⟨u', d', hd', e'⟩ h
    obtain rfl : d = d' := congrArg Subtype.val h
    obtain rfl : u = u' := Subtype.ext (e.symm.trans e')
    rfl
  · exact ⟨⟨⟨_, d.2.head.use⟩, d.1, d.2, rfl⟩, rfl⟩

/-- Some finite set contains the unknowns of all unknown terms, bins and cross terms. -/
private theorem exists_finset_unknowns : ∃ T : Finset (Payee S.toSetting), (∀ d : S.Db, d.1.1.pay ∈ T) ∧
    (∀ u (t : S.Tgs u), t.1.2 ∈ T) ∧ ∀ u, ∀ π ∉ T, S.cross u π = 0 := by
  obtain ⟨T, h⟩ := S.exists_cross_support
  refine ⟨T ∪ (univ.image (fun d : S.Db => d.1.1.pay) ∪ univ.image fun t : Σ u, S.Tgs u => t.2.1.2), fun d => ?_,
    fun u t => ?_, fun u π hπ => h u π fun e => hπ (mem_union_left _ e)⟩
  · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ d)))
  · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ (Sigma.mk u t))))

end Engine

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) {y : S.Open} {c : S.Vec}

/-- Corollary 26.69, summed with any weights `W`: everything that arrives at a category is cancellable there, and so
equals the sum over its records. -/
private theorem sum_toCancel (h : S.Active c y) (W : Bin S.toSetting → S.Tb) :
    ∑ b ∈ S.usedCategories, W b * S.ev ω.1 (μ.toCancel S.Γ S.owes ω.1 ω.2.1 (μ.data₁ ω y) (μ.dat ω y) b) =
      ∑ x, W (S.bin x) * S.ev ω.1 (S.emb x (μ.dat ω y x)) := by
  refine .trans (sum_congr rfl fun b _ => ?_) (sum_mul_sum_fiber univ S.bin W _ fun b hb => sum_eq_zero fun x hx =>
    (hb ((mem_filter.1 hx).2 ▸ mem_image_of_mem _ (mem_univ x))).elim)
  -- Each of the four summands is cancellable.
  have mem : μ.toCancel S.Γ S.owes ω.1 ω.2.1 (μ.data₁ ω y) (μ.dat ω y) b ∈ S.cancellable b :=
    add_mem (add_mem (add_mem (S.induced_terms_cancellable _ (μ.data₁_mem ω h) b) (S.initial_terms_cancellable _ b))
      (sum_mem fun u hu => (mem_filter.1 hu).2 ▸ μ.remainder_cancellable _ u (μ.datum_mem _ _ _ _ _) _))
      (sum_mem fun φ _ => S.transfers_cancellable φ (μ.final_mem _ _ _ _ _ φ) b)
  -- So nothing is lost in spreading the sum over the records, and what they receive is their data.
  have e := congrArg (S.ev ω.1) (sum_route mem)
  rw [map_sum] at e
  refine congrArg (W b * ·) (e.symm.trans (sum_congr rfl fun x hx => ?_))
  obtain rfl := (mem_filter.1 hx).2
  have st := congrFun (μ.step_datum S.Γ S.owes ω.1 ω.2.1 (μ.data₁ ω y)) x
  exact congrArg (fun z => S.ev ω.1 (S.emb x z)) st

variable (y c) (m₀ : S.Tb)

/-- Lemma 27.5(c): the final tables of the trees cancel against their transfers, and the sinks leave the increments and
the masks Ψ. -/
private theorem sum_terminals :
    ∑ φ, μ.multiplier ω y c m₀ (S.bin (.inr φ)) * μ.fin ω y φ +
      ∑ b ∈ S.usedCategories, μ.multiplier ω y c m₀ b * S.ev ω.1 (∑ φ : S.Fn, C (μ.fin ω y φ) * S.rideAt φ.1 b) =
    ∑ g, (μ.frames ω m₀).m g * μ.frameIncrement ω y c g +
      ∑ φ : S.Fn with φ.1.chain = .inp, (μ.frames ω m₀).m φ.1.g * ω.2.2.2 φ := by
  -- On both sides, split the terminals into the sinks and those of the trees.
  simp only [map_sum, mul_sum]
  rw [sum_comm, ← sum_add_distrib, ← Fintype.sum_subtype_add_sum_subtype fun φ : S.Fn => ∀ j p, φ.1.chain ≠ .tree j p,
    sum_eq_zero (s := univ (α := {_φ : S.Fn // ¬_})), add_zero, sum_filter,
    ← Fintype.sum_subtype_add_sum_subtype fun φ : S.Fn => ∀ j p, φ.1.chain ≠ .tree j p,
    sum_eq_zero (s := univ (α := {_φ : S.Fn // ¬_})), add_zero]
  -- A sink has no transfers, and contributes its value and its mask.
  · simp only [frameIncrement]
    rw [sum_mul_sum_fiber univ (fun φ : S.Sink => φ.1.1.g) _ _ (by simp), ← sum_add_distrib]
    refine sum_congr rfl fun φ _ => ?_
    simp only [rideAt_sink φ, mul_zero, map_zero, sum_const_zero, add_zero, μ.multiplier_mul_sink ω y c m₀ φ,
      mul_add, mul_ite]
  · exact fun φ _ => ite_eq_right fun e => φ.2 fun j p => by simp [e]
  -- A terminal of a tree occurs twice: once itself, and once through its transfers.
  · intro φ _
    obtain ⟨j, p, e⟩ : ∃ j p, φ.1.1.chain = .tree j p := by simpa only [not_forall, not_not] using φ.2
    rw [μ.sum_transfers ω y c m₀ φ e _ fun b hb =>
      Engine.eq_zero_of_no_records hb (S.transfers_cancellable φ (μ.final_mem _ _ _ _ _ φ) b), Table.add_self]

variable {T : Finset (Payee S.toSetting)} {x : S.X → F2}

/-- Lemma 27.5(b): at a common zero, the remainders that arrive at all categories are those that leave all batches. -/
private theorem sum_arriving_remainders (debt : ∀ d : S.Db, d.1.1.pay ∈ T) (tg : ∀ u (t : S.Tgs u), t.1.2 ∈ T)
    (cross : ∀ u, ∀ π ∉ T, S.cross u π = 0) (hx : ∀ l, μ.seed ω y l x = 0) :
    (∑ b ∈ S.usedCategories, μ.multiplier ω y c m₀ b * S.ev ω.1
      (∑ u with S.nextBin u b.pay = b, μ.rest ω.2.1 u (S.dataOf (μ.dat ω y) u) b.pay * S.descent u)) x =
    (∑ u : S.Us, μ.slotM ω m₀ u.1.slot *
      ∑ π ∈ T, μ.unknownVal ω y c π * S.ev ω.1 (μ.rest ω.2.1 u (S.dataOf (μ.dat ω y) u) π)) x := by
  -- Sum over the pairs of a batch and an unknown instead of over the categories.
  let a (p : S.Us × Payee S.toSetting) := μ.rest ω.2.1 p.1 (S.dataOf (μ.dat ω y) p.1) p.2 * S.descent p.1
  have fiber (b : Bin S.toSetting) : ∑ u with S.nextBin u b.pay = b, a (u, b.pay) =
      ∑ p ∈ univ ×ˢ T with S.nextBin p.1 p.2 = b, a p := by
    rw [sum_filter, sum_filter, sum_product]
    refine sum_congr rfl fun u _ => .symm ?_
    refine sum_eq_single b.pay (fun π _ ne => ite_eq_right fun e => ne (congrArg Bin.pay e)) fun hb => ?_
    unfold a Print.rest
    rw [cross u _ hb, filter_false_of_mem fun (d : S.Dbt u) _ (e : d.1.1.pay = b.pay) => hb (e ▸ debt ⟨d.1, d.2.1⟩),
      filter_false_of_mem fun (t : S.Tgs u) _ (e : t.1.2 = b.pay) => hb (e ▸ tg u t)]
    simp
  refine (congrFun ((sum_congr rfl fun b _ => congrArg _ ((congrArg _ (fiber b)).trans (map_sum ..))).trans
    (sum_mul_sum_fiber (univ ×ˢ T) (fun p => S.nextBin p.1 p.2) _ _ fun b hb => sum_eq_zero fun p hp => ?_)) x).trans ?_
  -- Nothing arrives at a category without records, because remainders are cancellable.
  · exact (congrArg _ (Engine.eq_zero_of_no_records ((mem_filter.1 hp).2 ▸ hb)
      (μ.remainder_cancellable _ p.1 (μ.datum_mem _ _ _ _ _) p.2))).trans (map_zero _)
  -- The kept frame and the copy of the dropped one give back the frame pair of the batch.
  · simp only [sum_product, mul_sum, Finset.sum_apply]
    refine sum_congr rfl fun u _ => sum_congr rfl fun π _ => ?_
    have := μ.descent_eq ω y m₀ hx u
    simp only [a, map_mul, multiplier, Engine.nextBin, Pi.mul_apply] at this ⊢
    rw [← this]
    ring

/-- `batch_identity`, with multipliers, summed over all batches and unknowns. -/
private theorem sum_batch_identities (debt : ∀ d : S.Db, d.1.1.pay ∈ T) (tg : ∀ u (t : S.Tgs u), t.1.2 ∈ T)
    (hx : ∀ l, μ.seed ω y l x = 0) :
    (∑ d, μ.multiplier ω y c m₀ (S.bin (.inl d)) * S.ev ω.1 (S.emb (.inl d) (μ.dat ω y (.inl d)))) x =
    (∑ u : S.Us, μ.slotM ω m₀ u.1.slot * (∑ π ∈ T, μ.unknownVal ω y c π * S.ev ω.1 (S.cross u π) +
        ∑ t : S.Tgs u,
          μ.unknownVal ω y c t.1.2 * ∑ ty, ∑ e, S.ev ω.1 (S.keys u ty e false t * S.keys u ty e true t)) +
      ∑ u : S.Us, μ.slotM ω m₀ u.1.slot *
        ∑ π ∈ T, μ.unknownVal ω y c π * S.ev ω.1 (μ.rest ω.2.1 u (S.dataOf (μ.dat ω y) u) π)) x := by
  rw [S.sum_by_batch, ← sum_add_distrib, Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun u _ => ?_
  -- Within a batch, group the unknown terms and the bins by their unknowns.
  have debts := sum_mul_sum_fiber (T := T) univ (fun d : S.Dbt u => d.1.1.pay) (μ.unknownVal ω y c)
    (fun d => S.ev ω.1 (S.emb (.inl ⟨d.1, d.2.1⟩) (S.dataOf (μ.dat ω y) u d)))
    fun π hπ => sum_eq_zero fun d hd => (hπ ((mem_filter.1 hd).2 ▸ debt ⟨d.1, d.2.1⟩)).elim
  have targets := sum_mul_sum_fiber (T := T) univ (fun t : S.Tgs u => t.1.2) (μ.unknownVal ω y c)
    (fun t => ∑ ty, ∑ e, S.ev ω.1 (S.keys u ty e false t * S.keys u ty e true t))
    fun π hπ => sum_eq_zero fun t ht => (hπ ((mem_filter.1 ht).2 ▸ tg u t)).elim
  have slot (d : S.Dbt u) : μ.multiplier ω y c m₀ (S.bin (.inl ⟨d.1, d.2.1⟩)) =
      μ.slotM ω m₀ u.1.slot * μ.unknownVal ω y c d.1.1.pay := congrArg (μ.slotM ω m₀ ·.slot * _) d.2.2
  simp only [slot, mul_assoc, Engine.dataOf] at debts ⊢
  rw [← mul_sum, ← debts, ← targets, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, Pi.mul_apply, Pi.mul_apply,
    Finset.sum_apply, Finset.sum_apply]
  refine congrArg _ (sum_congr rfl fun π _ => ?_)
  -- Apply the identity for this batch and unknown. The cross terms occur twice.
  have use := μ.batch_identity ω hx u π
  simp only [map_add, map_sum, Pi.add_apply, Engine.dataOf] at use
  simp only [← mul_add, Pi.mul_apply, Pi.add_apply, add_assoc, ← use]
  rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

variable {y c}

/-- **Theorem 27.6.** At the common zeros of the aggregates, the known table equals Σ m_g f_g plus the sum of the noise
products plus the hidden bit at `v₀` times the shift. Here f_g is the sum of the free part `ϱ g`, the increment and the
table H'_g. -/
theorem first_component_identity (h : S.Active c y) (m₀ : S.Tb) (ϱ : Frame → S.Tb) :
    BiasedNoise.zeros (μ.seed ω y) * μ.known ω m₀ ϱ = BiasedNoise.zeros (μ.seed ω y) *
      (∑ g, (μ.frames ω m₀).m g * (ϱ g + μ.frameIncrement ω y c g + μ.lane.H (μ.laneKey ω) c g) +
        BiasedNoise.Chart.pairs ((μ.frames ω m₀).lane (μ.leg ω y c)) + c S.v₀ • (m₀ * μ.shift ω none)) := by
  -- Fix a common zero x, and a finite set T that contains every unknown that occurs.
  refine zeros_mul_congr fun x hx => ?_
  obtain ⟨T, debt, tg, cross⟩ := S.exists_finset_unknowns
  -- The noise products give known terms, induced terms, cross terms and the products of each bin.
  have products := congrFun (μ.noise_products_identity ω h m₀ S.usedCategories
    (fun b hb => Engine.eq_zero_of_no_records hb (S.induced_terms_cancellable _ (μ.data₁_mem ω h) b)) T cross) x
  -- The induced terms, initial terms, remainders and transfers add up to the unknown terms and final tables.
  have arrivals := μ.sum_toCancel ω h (μ.multiplier ω y c m₀)
  -- The initial terms are the hidden bit times the shift, and the links that depend on a hidden bit.
  have initial :=
    μ.sum_initial ω y c m₀ S.owes fun b hb => Engine.eq_zero_of_no_records hb (S.initial_terms_cancellable _ b)
  -- The final tables and the transfers leave the increments and the masks Ψ.
  have terminals := congrFun (μ.sum_terminals ω y c m₀) x
  -- The unknown terms give the cross terms, the products of each bin and the remainders a second time.
  have remainders := μ.sum_arriving_remainders ω y c m₀ debt tg cross hx
  have batches := μ.sum_batch_identities ω y c m₀ debt tg hx
  -- The links occur a second time in the tables H'_g.
  have links : ∑ g, (μ.frames ω m₀).m g * μ.lane.H (μ.laneKey ω) c g =
      ∑ g, (μ.frames ω m₀).m g * μ.lane.maskH (μ.laneKey ω) g +
      ∑ g, (μ.frames ω m₀).m g *
        ∑ r with S.owes.frame r = g ∧ S.owes.sel r = none, S.ev ω.1 (S.sym (S.owes.root r, [])) +
      ∑ r, (μ.frames ω m₀).m (S.owes.frame r) *
        (S.owes.sel r).elim 0 (·.f c) • S.ev ω.1 (S.sym (S.owes.root r, [])) := by
    rw [← sum_mul_sum_fiber (T := univ) univ S.owes.frame _ _ (by simp), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [μ.H_eq, ← mul_add, ← mul_add, add_assoc, ← filter_filter, sum_filter (fun r => S.owes.sel r = none),
      ← sum_add_distrib]
    refine congrArg _ (congrArg _ (sum_congr rfl fun r _ => ?_))
    obtain e | ⟨t, e⟩ := (S.owes.sel r).eq_none_or_eq_some <;> rw [e] <;> simp
  -- Add up these equations in characteristic 2.
  rw [Fintype.sum_sum_type] at arrivals
  simp only [Print.toCancel, map_add, mul_add, sum_add_distrib, initial] at arrivals
  replace arrivals := congrFun arrivals x
  have fin (φ) : S.ev ω.1 (S.emb (.inr φ) (μ.dat ω y (.inr φ))) = μ.fin ω y φ := congrArg _ (mul_one _)
  have birth (b f) : μ.slotM ω m₀ b.slot * (μ.unknownVal ω y c b.pay * f) = μ.multiplier ω y c m₀ b * f :=
    (mul_assoc ..).symm
  simp only [known, mul_add, sum_add_distrib, links, Pi.add_apply, products, fin, birth, Print.final]
    at arrivals terminals batches ⊢
  have two : (2 : F2) = 0 := rfl
  linear_combination (norm := (ring_nf; simp only [two, mul_zero, sub_zero, neg_zero, add_zero]))
    remainders - arrivals - batches - terminals

end Maps

end Pke.IndependentFactors.Shift

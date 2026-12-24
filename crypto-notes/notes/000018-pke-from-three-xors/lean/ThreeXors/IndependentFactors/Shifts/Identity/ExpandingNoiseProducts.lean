import ThreeXors.IndependentFactors.Shifts.Identity.ProductsOfPlantedTables
import ThreeXors.IndependentFactors.Shifts.Reduction.CorrectnessOfWireValues

/-! # Expanding the noise products (Lemma 27.4)

Each noise factor is a known table plus m_g times its planted tables. Multiplied out, the sum of all noise products
consists of known terms, the induced terms, the cross terms, and the products of the planted roots of each bin
(`noise_products_identity`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

/-- The gate identity, summed over all noise products: adding tables `q` to the main cofactors adds induced terms and
the products of these tables. -/
private theorem pairs_add_planted {X G : Type} {A B : BiasedNoise.Chart X G} (T : BiasedNoise.Chart.Tables A B)
    (p q : A.Lane → Table X) :
    BiasedNoise.Chart.pairs (T.lane fun l => p l + q l) = BiasedNoise.Chart.pairs (T.lane p) +
      ∑ l, T.m (A.frame l) * T.lane p (l.1, !l.2) * q l +
      ∑ π, T.m (A.frame (π, false)) * T.m (A.frame (π, true)) * q (π, true) * q (π, false) := by
  simp only [BiasedNoise.Chart.pairs, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib,
    BiasedNoise.Chart.Tables.lane, Bool.not_true, Bool.not_false]
  exact sum_congr rfl fun π _ => by ring

namespace Engine
variable (S : Engine)

/-- The noise product of a batch and a type, as a member of the noise design. -/
private def noiseProductOf (i : S.Us × S.Ty) : S.A.Planes :=
  ⟨S.plane i.1.1 i.2, by
    have := i.1.2.stage
    rw [S.good.graded.L₀_eq]
    change i.1.1.level ≤ S.E + 1 + S.d₀
    cases h : i.1.1.chain <;> simp only [h, IsStage, Setting.L₀] at this <;> omega,
    i.1.2.pass, S.good.named.kind_lt .., i.1.2.id⟩

private theorem noiseProductOf_injective : S.noiseProductOf.Injective := by
  rintro ⟨⟨⟨h, e, i, σ, id, k⟩, hu⟩, ty⟩ ⟨⟨⟨h', e', i', σ', id', k'⟩, hu'⟩, ty'⟩ eq
  simp only [noiseProductOf, Ledger.plane, Subtype.mk.injEq, Plane.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, kind, rfl⟩ := eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj
    (S.good.named.kind h i hu.pass (x₁ := (k, ty)) (x₂ := (k', ty')) hu.kind hu'.kind kind)
  rfl

/-- The noise factor in which a planting lies. -/
private def noiseFactorOf (x : S.Pl) : S.A.chart.Lane := (S.noiseProductOf (x.1, x.2.1), x.2.2.2.1)

private theorem noiseFactorOf_eq_iff (x : S.Pl) (l : S.A.chart.Lane) :
    x.leg.lane = (l.1.1, l.2) ↔ S.noiseFactorOf x = l := by
  rw [Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff]
  rfl

/-- Only finitely many unknowns occur in the value of a wire. -/
private theorem finite_support_spread (Γ : S.Circ) (δ : S.Data) (g) : (Function.support (S.spread Γ δ g)).Finite := by
  have edges : (Function.support fun π => ∑ e with π = Payee.pair (g.kid e), S.coef Γ δ g e).Finite :=
    (Set.finite_range fun e => Payee.pair (g.kid e)).subset fun π hπ =>
      let ⟨e, he, _⟩ := exists_ne_zero_of_sum_ne_zero hπ
      ⟨e, (mem_filter.1 he).2.symm⟩
  unfold spread
  split
  · exact (Set.finite_singleton _).subset fun π hπ => by_contra fun ne => hπ (ite_eq_right ne)
  · exact edges

/-- Only finitely many unknowns occur in the values of all planted wires. -/
private theorem exists_spread_support (Γ : S.Circ) (δ : S.Data) :
    ∃ U : Finset (Payee S.toSetting), ∀ (x : S.Pl) g, x.wire = some g → ∀ π ∉ U, S.spread Γ δ g π = 0 := by
  have (x : S.Pl) : {π | ∃ g, x.wire = some g ∧ S.spread Γ δ g π ≠ 0}.Finite := by
    cases x.wire with
    | none => simp
    | some g => simpa [Function.support] using S.finite_support_spread Γ δ g
  refine ⟨(Set.finite_iUnion this).toFinset, fun x g hg π hπ => by_contra fun ne => hπ ?_⟩
  exact (Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨x, g, hg, ne⟩)

end Engine

namespace Maps
variable {S : Whole} {s : ℕ} {ε : ℝ} (μ : Maps S s ε) (ω : μ.Coins) {y : S.Open} {c : S.Vec}

/-- Equation (24.2): the table m_g of a noise factor, times the other factor with nothing planted, is a sum of four
known tables, each times the tables of a frame pair. -/
private theorem frame_mul_other_factor (m₀ : S.Tb) (l : S.A.chart.Lane) :
    (μ.frames ω m₀).m (S.A.chart.frame l) * (μ.frames ω m₀).lane (μ.mask ω) (l.1, !l.2) =
      ∑ V : Noise.Sym, μ.slotM ω m₀ (V.slot S.me (l.1.1, !l.2)) * S.ev ω.1 (S.cells (l.1.1, !l.2) V) := by
  have slot (V : Noise.Sym) : μ.slotM ω m₀ (V.slot S.me (l.1.1, !l.2)) =
      (μ.frames ω m₀).m (S.A.chart.frame l) * (μ.frames ω m₀).m (V.frame S.me (l.1.1, !l.2)) := by
    obtain ⟨π, _ | _⟩ := l
    · rfl
    · exact mul_comm ..
  have table (j) (h : j ≠ .inl none) : μ.frames ω m₀ j = μ.given ω j := by
    rw [frames, BiasedNoise.Chart.Tables.withFrame]
    exact @Function.update_of_ne _ _ (_) _ _ h _ _
  have four (f : Noise.Sym → S.Tb) : ∑ V, f V = f .B + (f (.Q false) + (f (.Q true) + f .L)) := by
    simp [show (univ : Finset Noise.Sym) = {.B, .Q false, .Q true, .L} from
      Finset.ext fun a => ⟨fun _ => by rcases a with _ | (_ | _) | _ <;> simp, fun _ => mem_univ _⟩]
  simp only [four, slot, Sym.frame, Bool.not_not, BiasedNoise.Chart.Tables.lane, BiasedNoise.Chart.Tables.offset,
    Fintype.sum_bool, BiasedNoise.Chart.Tables.t, BiasedNoise.Chart.Tables.q, table (.inr _) Sum.inr_ne_inl,
    given, mask]
  rw [show l.1.1.slot l.2 = Noise.Lane.frame (l.1.1, l.2) from rfl, Table.mul_self]
  ring

/-- The induced terms of all categories, with their multipliers, add up to the planted tables that have a wire times the
known tables of the other noise factor. -/
private theorem sum_induced (h : S.Active c y) (m₀ : S.Tb) {T : Finset (Bin S.toSetting)}
    (hT : ∀ b ∉ T, S.birth S.Γ (μ.data₁ ω y) b = 0) :
    ∑ b ∈ T, μ.slotM ω m₀ b.slot * (μ.unknownVal ω y c b.pay * S.ev ω.1 (S.birth S.Γ (μ.data₁ ω y) b)) =
      ∑ x : S.Pl, ∑ V, μ.slotM ω m₀ (V.slot S.me x.other) *
        (x.wire.elim 0 (μ.wval ω y c) * S.ev ω.1 (x.factor * S.cells x.other V)) := by
  -- An induced term is indexed by a planting, a table of the other factor and an unknown. Let a be its value and β its
  -- category.
  obtain ⟨U, hU⟩ := S.exists_spread_support S.Γ (μ.data₁ ω y)
  let a (i : (S.Pl × Noise.Sym) × Payee S.toSetting) : S.Tb :=
    i.1.1.wire.elim 0 (S.spread S.Γ (μ.data₁ ω y) · i.2) * S.ev ω.1 (i.1.1.factor * S.cells i.1.1.other i.1.2)
  let β (i : (S.Pl × Noise.Sym) × Payee S.toSetting) := S.birthBin i.1.1.other i.1.2 i.2
  have birth (b) : S.ev ω.1 (S.birth S.Γ (μ.data₁ ω y) b) = ∑ i ∈ univ ×ˢ U with β i = b, a i := by
    rw [sum_filter, sum_product, Fintype.sum_prod_type, Engine.birth, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum, sum_filter]
    refine sum_congr rfl fun V _ => ?_
    rw [sum_eq_single b.pay (fun π _ ne => ite_eq_right fun e => ne (congrArg Bin.pay e)) fun hb => ?_]
    · refine if_congr Iff.rfl ?_ rfl
      cases hx : x.wire <;> simp only [a, hx, Option.elim, map_zero, zero_mul, map_mul, Ledger.ev_C]
    · cases hx : x.wire with
      | none => simp only [a, hx, Option.elim, zero_mul, ite_self]
      | some g => simp only [a, hx, Option.elim, hU x g hx _ hb, zero_mul, ite_self]
  -- Sum over these indices instead of over the categories.
  simp only [← mul_assoc, birth]
  rw [sum_mul_sum_fiber _ β _ a fun b hb => by rw [← birth, hT b hb, map_zero], sum_product, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun V _ => ?_
  cases hx : x.wire with
  | none => simp only [a, hx, Option.elim, zero_mul, mul_zero, sum_const_zero]
  | some g =>
    -- The sum over the unknowns puts the value of the wire together again.
    rw [Option.elim_some, μ.wval_eq_spread ω h x hx U (hU x g hx), mul_sum, sum_mul]
    refine sum_congr rfl fun π _ => ?_
    simp only [a, β, hx, Option.elim_some, Engine.birthBin]
    ring

/-- The tables planted in a noise factor, grouped by batch, type and bin. -/
private theorem sum_planted_in_factor (π : S.A.Planes) (a : Bool) :
    ∑ x : S.Pl with S.noiseFactorOf x = (π, a), μ.hat ω y c x =
      ∑ i with S.noiseProductOf i = π, ∑ t, μ.planted ω y c i.1 i.2 a t := by
  simp only [sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type, Engine.noiseFactorOf, Prod.mk.injEq, planted]
  refine sum_congr rfl fun u _ => sum_congr rfl fun ty _ => ?_
  split_ifs with e
  · refine sum_congr rfl fun t _ => ?_
    rw [sum_eq_single a (fun a' _ ne => by simp [ne]) (by simp)]
    simp [e]
  · simp [e]

/-- Lemma 27.4. The five summands are the noise products with nothing planted, the terms induced by plantings without a
wire, the other induced terms, the cross terms and own products of the bins, and the known products at the inputs. `T`
and `T'` contain all categories and unknowns that contribute. -/
theorem noise_products_identity (h : S.Active c y) (m₀ : S.Tb) (T : Finset (Bin S.toSetting))
    (hT : ∀ b ∉ T, S.birth S.Γ (μ.data₁ ω y) b = 0) (T' : Finset (Payee S.toSetting))
    (hT' : ∀ u, ∀ π ∉ T', S.cross u π = 0) :
    BiasedNoise.Chart.pairs ((μ.frames ω m₀).lane (μ.leg ω y c)) =
      BiasedNoise.Chart.pairs ((μ.frames ω m₀).lane (μ.mask ω)) +
      ∑ x : S.Pl with x.wire = none, ∑ V,
        μ.slotM ω m₀ (V.slot S.me x.other) * S.ev ω.1 (x.factor * S.cells x.other V) +
      ∑ b ∈ T, μ.slotM ω m₀ b.slot * (μ.unknownVal ω y c b.pay * S.ev ω.1 (S.birth S.Γ (μ.data₁ ω y) b)) +
      ∑ u : S.Us, μ.slotM ω m₀ u.1.slot * (∑ π ∈ T', μ.unknownVal ω y c π * S.ev ω.1 (S.cross u π) +
        ∑ t : S.Tgs u,
          μ.unknownVal ω y c t.1.2 * ∑ ty, ∑ e, S.ev ω.1 (S.keys u ty e false t * S.keys u ty e true t)) +
      ∑ u : S.In, μ.slotM ω m₀ u.1.1.slot * ∑ ty, ∑ t, S.ev ω.1 (S.keys u.1 ty 0 false t * S.keys u.1 ty 0 true t) := by
  -- Each main cofactor is its mask plus the sum q of its planted tables.
  let q (l : S.A.chart.Lane) : S.Tb := ∑ x : S.Pl with S.noiseFactorOf x = l, μ.hat ω y c x
  have leg : μ.leg ω y c = fun l => μ.mask ω l + q l := _root_.funext fun l => by
    simp only [leg, S.noiseFactorOf_eq_iff, q]
  -- The summands with one planted factor are the induced terms. Those without a wire are known.
  have mixed : ∑ l, (μ.frames ω m₀).m (S.A.chart.frame l) * (μ.frames ω m₀).lane (μ.mask ω) (l.1, !l.2) * q l =
      ∑ x : S.Pl with x.wire = none, ∑ V,
        μ.slotM ω m₀ (V.slot S.me x.other) * S.ev ω.1 (x.factor * S.cells x.other V) +
      ∑ b ∈ T, μ.slotM ω m₀ b.slot * (μ.unknownVal ω y c b.pay * S.ev ω.1 (S.birth S.Γ (μ.data₁ ω y) b)) := by
    rw [sum_mul_sum_fiber _ S.noiseFactorOf _ _ (by simp), μ.sum_induced ω h m₀ hT, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [frame_mul_other_factor, sum_mul, show ((S.noiseFactorOf x).1.1, !(S.noiseFactorOf x).2) = x.other from rfl, hat]
    cases x.wire with
    | none =>
      simp only [Option.elim, ite_true, zero_mul, mul_zero, sum_const_zero, add_zero, map_mul]
      exact sum_congr rfl fun V _ => by ring
    | some g =>
      simp only [Option.elim, reduceCtorEq, ite_false, zero_add, map_mul]
      exact sum_congr rfl fun V _ => by ring
  -- The summands with two planted factors split by batches, because each batch has its own noise products.
  have both : ∑ π, (μ.frames ω m₀).m (S.A.chart.frame (π, false)) * (μ.frames ω m₀).m (S.A.chart.frame (π, true)) *
      q (π, true) * q (π, false) = ∑ u : S.Us, μ.slotM ω m₀ u.1.slot *
        ∑ ty, (∑ t, μ.planted ω y c u ty false t) * ∑ t, μ.planted ω y c u ty true t := by
    simp only [q, sum_planted_in_factor]
    rw [sum_mul_sum_fiber _ S.noiseProductOf _ _ (by simp), Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ty _ => ?_
    rw [show ({i | S.noiseProductOf i = S.noiseProductOf (u, ty)} : Finset _) = {(u, ty)} by
      ext; simp [S.noiseProductOf_injective.eq_iff], sum_singleton, mul_assoc, mul_comm (∑ t, _)]
    rfl
  -- Apply the gate identity, and Lemma 27.3 for each batch.
  rw [leg, pairs_add_planted, mixed, both]
  simp only [μ.sum_planted_mul ω y c _ (hT' _), mul_add (μ.slotM ω m₀ _) (_ + _), sum_add_distrib, mul_ite, mul_zero,
    ← sum_filter]
  rw [sum_subtype (F := inferInstance) (p := fun u : S.Us => u.1.chain = .inp) {u | u.1.chain = .inp} (by simp)]
  simp only [add_assoc]

end Maps

end Pke.IndependentFactors.Shift

import ThresholdCircuits.Linear.Near
import ThresholdCircuits.Explicit.System
import ThresholdCircuits.Networks.Heights

/-!
# Reductions with linear precision

The precision is `K N` for a constant `K`, and the nodes are arbitrary tables. Every explicit reduction is such a
reduction, so the elementary moves are known already. We check that these reductions, too, can be composed and moved.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared

variable {V V' ι : Type} {S S' : Finset V} {σ τ : Load V} {B : Finset (Load V)} {K c c' N : ℕ}

/-- A scale of quasi-polynomial bounds. -/
def quasi (c N : ℕ) : ℕ := 2 ^ (Nat.log 2 N + 2) ^ c

@[fun_prop] theorem quasi_bounded (c : ℕ) : QuasiPolyBounded (quasi c) := by unfold quasi; fun_prop

theorem quasi_mono {N' : ℕ} (hc : c ≤ c') (hN : N ≤ N') : quasi c N ≤ quasi c' N' :=
  Nat.pow_le_pow_right two_pos <|
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hN) 2) c).trans (Nat.pow_le_pow_right (by omega) hc)

theorem exists_quasi {f : ℕ → ℕ} (hf : QuasiPolyBounded f) (c₀ : ℕ) : ∃ c ≥ c₀, ∀ N, f N ≤ quasi c N := by
  obtain ⟨e, he, le⟩ := quasiPolyBounded_iff.1 hf
  obtain ⟨c, hc⟩ := polylogBounded_iff_le_pow.1 he
  exact ⟨c + c₀, le_add_self, fun N =>
    (le N).trans ((Nat.pow_le_pow_right two_pos (hc N)).trans (quasi_mono le_self_add le_rfl))⟩

theorem eventually_le_pow_self {f : ℕ → ℕ} (hf : QuasiPolyBounded f) : ∀ᶠ N in atTop, f N ≤ 2 ^ N := by growth

/-- A bundle of width `N` is near the span of few networks with loads in `B`, at precision `K N`. -/
def IsApproximation (S : Finset V) (σ : Load V) (B : Finset (Load V)) (K c N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (ends : W → V × V), loadOf ends = N • σ →
    Near (2 ^ (K * N))⁻¹ (wireTensor W) (quasi c N) fun G => ∃ β ∈ B, Drawing S (endLoc ends) (N • β) (c * N) G

/-- This is possible for every `K`, with the same loads. -/
def Approximates (σ : Load V) (B : Set (Load V)) : Prop :=
  ∃ (S : Finset V) (B₀ : Finset (Load V)), (∀ β ∈ B₀, β ∈ B) ∧ ∀ K, ∃ c, ∀ᶠ N in atTop, IsApproximation S σ B₀ K c N

theorem IsApproximation.mono (h : IsApproximation S σ B K c N) (hS : S ⊆ S') : IsApproximation S' σ B K c N :=
  fun W _ ends e => (h W ends e).mono le_rfl le_rfl fun _ ⟨β, hβ, h⟩ => ⟨β, hβ, h.mono hS le_rfl le_rfl⟩

/-- It is enough to treat one family of wires, which may have some to spare. -/
theorem IsApproximation.of_wires {W : Type} [Fintype W] (ends : W → V × V) (hσ : N • σ ≤ loadOf ends)
    (h : Near (2 ^ (K * N))⁻¹ (wireTensor W) (quasi c N) fun G => ∃ β ∈ B, Drawing S (endLoc ends) (N • β) (c * N) G) :
    IsApproximation S σ B K c N := by
  intro W' _ ends' e
  obtain ⟨φ, hφ, eq⟩ := exists_restriction (e.trans_le hσ)
  exact eq ▸ h.comp φ fun _ ⟨β, hβ, h⟩ => ⟨β, hβ, h.comp φ hφ⟩

/-- **Substitution** for a bundle of wires inside a network. The rest of the network uses up some of the precision. -/
theorem IsApproximation.substitute {H P : ℕ} (h : IsApproximation S σ B K c N) {loc : ι → V} {T}
    (net : Drawing S loc (N • (σ + τ)) (H * N) T) (hS : Within (σ + τ) S) (hK : 2 * σ.card + τ.card + #S * H + P ≤ K) :
    Near (2 ^ (P * N))⁻¹ T (quasi c N) fun G => ∃ β ∈ B, Drawing S loc (N • (β + τ)) ((H + c + 2 * σ.card) * N) G := by
  classical
  obtain ⟨cost, net, height⟩ := net
  obtain ⟨W, _, ends, e⟩ := exists_loadOf (N • σ)
  have card : Fintype.card (W ⊕ W) = 2 * σ.card * N := by
    rw [Fintype.card_sum, ← card_loadOf ends, e, Multiset.card_nsmul]; ring
  replace hS := hS.nsmul N
  rw [nsmul_add, ← e] at net hS
  obtain ⟨F, hF, eT⟩ := net.cut hS
  replace hF : Drawing _ _ _ (H * N) F := ⟨_, hF, by simpa using height⟩
  rw [funext eT]
  refine (h W ends e).linear (fun x z => F (Sum.elim x z)) (fun x => ?_) fun G ⟨β, hβ, hG⟩ => ⟨β, hβ, ?_⟩
  · have magnifies : ∑ z, |F (Sum.elim x z)| ≤ 2 ^ (Fintype.card (W ⊕ W) + ((N • τ).card + #S * (H * N))) :=
      (sum_le_sum fun z _ => hF.abs_le (Sum.elim x z)).trans (by simp [pow_add])
    rw [← sum_mul]
    refine mul_inv_pow_le (a := Fintype.card (W ⊕ W) + ((N • τ).card + #S * (H * N))) (mod_cast magnifies) ?_
    rw [card, Multiset.card_nsmul]
    linarith only [Nat.mul_le_mul_right N hK]
  · exact (hF.contract hG (hS.of_le (Multiset.le_add_right ..)).endLoc_mem).mono subset_rfl
      (by rw [nsmul_add, add_comm]) (le_of_eq (by rw [card]; ring))

/-- **An explicit reduction has linear precision.** At low prices, every failing term is heavy in some round. -/
theorem Achieves.approximates {B : Set (Load V)} (h : Achieves σ {o | o.2 = 0 → o.1 ∈ B}) : Approximates σ B := by
  classical
  obtain ⟨S, B₀, sub, h⟩ := h
  refine ⟨S, (B₀.image Prod.fst).filter (· ∈ B), fun _ h => (mem_filter.1 h).2, fun K => ?_⟩
  obtain ⟨_, _, h⟩ := h (1 / 3) (by norm_num)
  obtain ⟨R, b, price, h⟩ := exists_low_price h (δ := 1 / 3 / (K + 1)) (by positivity)
  rw [le_div_iff₀ (by positivity)] at price
  obtain ⟨w, -, h⟩ := eventually_wide.1 h
  obtain ⟨c, hc, few⟩ := exists_quasi b.size_le b.height
  refine ⟨c, ?_⟩
  filter_upwards [eventually_gt_atTop (w 1 + R.count)] with N hN W _ ends e
  refine ((h 1 le_rfl N (by omega) W ends e).near ((K + 1) * N)).mono
    (mul_inv_pow_le (a := N) (mod_cast le_trans (by omega) N.lt_two_pow_self.le) (le_of_eq (by ring))) (few N) ?_
  rintro G ⟨κ, ⟨-, o, ho, net, excess⟩, light⟩
  refine ⟨o.1, mem_filter.2 ⟨mem_image_of_mem _ ho, sub o ho (by_contra fun failed => ?_)⟩, _, net,
    by simpa using Nat.mul_le_mul_right N hc⟩
  have cheap : R.excess κ ≤ R.total * ((K + 1) * N) := by
    rw [Rounds.total, sum_mul]
    exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (mod_cast light r (mem_range.1 hr)) (R.3 r)
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  push_cast at excess
  linarith only [excess, cheap, N0, mul_le_mul_of_nonneg_right price N0.le,
    le_mul_of_one_le_left N0.le (Nat.one_le_cast.2 (Nat.pos_of_ne_zero failed))]

namespace Approximates

variable {B B' : Set (Load V)}

/-- Other wires can stand by. -/
theorem add (h : Approximates σ B) (τ : Load V) : Approximates (σ + τ) ((· + τ) '' B) := by
  classical
  obtain ⟨S, B₀, sub, h⟩ := h
  obtain ⟨S', hS, within⟩ := exists_within S (σ + τ)
  refine ⟨S', B₀.image (· + τ), fun _ h => (mem_image.1 h).imp fun _ h => ⟨sub _ h.1, h.2⟩, fun K => ?_⟩
  obtain ⟨c, h⟩ := h (2 * σ.card + τ.card + #S' * 0 + K)
  refine ⟨0 + c + 2 * σ.card, h.mono fun N h W _ ends e => ?_⟩
  have legs := (e ▸ within.nsmul N).endLoc_mem
  have bare : Drawing S' (endLoc ends) (N • (σ + τ)) (0 * N) (wireTensor W) :=
    ⟨_, (Net.wires (loc := endLoc ends) .inl .inr (legs <| .inl ·) (legs <| .inr ·)).mono subset_rfl e.le le_rfl,
      by simp⟩
  exact ((h.mono hS).substitute bare within le_rfl).mono le_rfl (quasi_mono (by omega) le_rfl)
    fun _ ⟨β, hβ, h⟩ => ⟨_, mem_image_of_mem _ hβ, h⟩

/-- **Composition.** The second reduction gets enough precision for the heights of the first. -/
theorem trans (h : Approximates σ B) (h' : ∀ β ∈ B, Approximates β B') : Approximates σ B' := by
  classical
  obtain ⟨S₀, B₀, sub, h⟩ := h
  choose S₁ B₁ sub' h' using fun β : B₀ => h' β (sub β β.2)
  obtain ⟨S, points, within⟩ := exists_within (S₀ ∪ univ.biUnion S₁) (∑ β ∈ B₀, β)
  simp only [union_subset_iff, biUnion_subset, mem_univ, forall_const] at points
  refine ⟨S, univ.biUnion B₁, fun _ h => (mem_biUnion.1 h).elim fun _ h => sub' _ _ h.2, fun K => ?_⟩
  obtain ⟨c, h⟩ := h (K + 1)
  choose c' h' using fun β : B₀ => h' β (2 * β.1.card + 0 + #S * c + (K + 1))
  obtain ⟨c₁, hc₁⟩ := Finite.exists_le fun β : B₀ => c + c' β + 2 * β.1.card
  obtain ⟨c₂, hc₂, both⟩ := exists_quasi ((quasi_bounded c).mul (quasi_bounded c₁)) c₁
  refine ⟨c₂, ?_⟩
  filter_upwards [h, eventually_all.2 h', eventually_le_pow_self ((QuasiPolyBounded.const 1).add (quasi_bounded c))]
    with N h h' few W _ ends e
  refine ((h.mono points.1 W ends e).trans_of_few ?_ few).mono le_rfl (both N) fun _ => id
  rintro G ⟨β, hβ, net⟩
  have inside : Within (β + 0) S :=
    within.of_le ((add_zero β).trans_le (single_le_sum (f := id) (fun _ _ => Multiset.zero_le _) hβ))
  have large := hc₁ ⟨β, hβ⟩
  refine (((h' ⟨β, hβ⟩).mono (points.2 _)).substitute (H := c) (loc := endLoc ends) (by simpa using net) inside
    le_rfl).mono le_rfl (quasi_mono (by omega) le_rfl) ?_
  rintro G' ⟨β', hβ', net'⟩
  exact ⟨β', mem_biUnion.2 ⟨_, mem_univ _, hβ'⟩,
    net'.mono subset_rfl (by rw [add_zero]) (Nat.mul_le_mul_right N (large.trans hc₂))⟩

/-- The points can be moved, and the inner ones after the outcome is known. -/
protected theorem push {B' : Set (Load V')} (π : V → V') (h : Approximates σ B)
    (hB : ∀ β ∈ B, ∃ π' : V → V', (∀ e ∈ σ, π' e.1 = π e.1 ∧ π' e.2 = π e.2) ∧ push π' β ∈ B') :
    Approximates (push π σ) B' := by
  classical
  obtain ⟨S, B₀, sub, h⟩ := h
  choose π' agree mem using fun β : B₀ => hB β (sub β β.2)
  obtain ⟨S', onto⟩ : ∃ S' : Finset V', ∀ β, ∀ v ∈ S, π' β v ∈ S' :=
    ⟨univ.biUnion fun β => S.image (π' β), fun β v hv => mem_biUnion.2 ⟨β, mem_univ _, mem_image_of_mem _ hv⟩⟩
  refine ⟨S', univ.image fun β => push (π' β) β, fun _ h => (mem_image.1 h).elim fun β h => h.2 ▸ mem β, fun K => ?_⟩
  obtain ⟨c, h⟩ := h K
  refine ⟨c + #S * c, h.mono fun N h => ?_⟩
  obtain ⟨W, _, ends, e⟩ := exists_loadOf (N • σ)
  refine .of_wires (fun w => (π (ends w).1, π (ends w).2)) (by rw [← push_loadOf, e, push_nsmul])
    ((h W ends e).mono le_rfl (quasi_mono le_self_add le_rfl) ?_)
  rintro G ⟨β, hβ, net⟩
  have fixed (w : W) := agree ⟨β, hβ⟩ (ends w) (Multiset.mem_of_mem_nsmul (e ▸ mem_loadOf.2 ⟨w, rfl⟩))
  have moved := (net.push (π' ⟨β, hβ⟩) (onto _)).rename (loc' := endLoc fun w => (π (ends w).1, π (ends w).2)) id
    (Sum.rec (fun w => (fixed w).1.symm) fun w => (fixed w).2.symm)
  exact ⟨_, mem_image_of_mem _ (mem_univ ⟨β, hβ⟩),
    moved.mono subset_rfl (push_nsmul ..).le (by rw [← mul_assoc]; gcongr; omega)⟩

end Approximates

/-- Reductions with linear precision obey the rules. -/
def linear (identity : CrossingIdentity) : System where
  Reduces := Approximates
  finite := fun ⟨S, B₀, sub, h⟩ => ⟨B₀, sub, B₀.finite_toSet, S, B₀, fun _ => id, h⟩
  pad le mem := Achieves.approximates ((explicit identity).pad le mem)
  add τ h := h.add τ
  trans := .trans
  push π h := h.push π
  loop u := Achieves.approximates ((explicit identity).loop u)
  subdivide u v w := Achieves.approximates ((explicit identity).subdivide u v w)
  crossing n₁ n₂ a b c d o o' w w' _ hB :=
    Achieves.approximates ((explicit identity).crossing n₁ n₂ a b c d o o' w w' hB)

end ThresholdCircuits

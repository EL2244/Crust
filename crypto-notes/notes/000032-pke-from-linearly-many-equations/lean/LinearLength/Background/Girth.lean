import LinearLength.Background.Hypergraph
import Shared.Algebra.Graphs.Moore

/-!
# A hypergraph without short cycles expands

If a few edges contained too few unknowns, their incidence graph would have more links than nodes by a constant factor.
By the Moore bound, such a graph is either large or has a short cycle.
-/

noncomputable section

namespace LinearLength
open Filter Finset SimpleGraph

namespace Hypergraph
variable {k m : ℕ}

/-- The incidence graph joins each edge to its unknowns. -/
def incidenceGraph (H : Hypergraph k) : SimpleGraph (H.Edge ⊕ H.Unknown) :=
  .fromRel fun x y => ∃ e v, x = .inl e ∧ y = .inr v ∧ e ∈ H.edgesAt v

/-- No cycle passes through `m` or fewer edges. -/
def NoShortCycles (H : Hypergraph k) (m : ℕ) : Prop := (2 * m : ℕ) < H.incidenceGraph.egirth

theorem NoShortCycles.expands {H : Hypergraph k} (girth : H.NoShortCycles m) {c : ℝ} (hc : 0 < c) :
    H.Expands (k / c - 1) (c ^ m / (k + 2)) := by
  classical
  intro S small
  obtain rfl | ⟨e, he⟩ := S.eq_empty_or_nonempty
  · simp
  by_contra! few
  have : Nonempty (S ⊕ H.unknownsOf S) := ⟨.inl ⟨e, he⟩⟩
  let node : S ⊕ H.unknownsOf S ↪ H.Edge ⊕ H.Unknown := .sumMap (.subtype _) (.subtype _)
  let G := H.incidenceGraph.comap node
  let link (p : S × Fin k) : Sym2 (S ⊕ H.unknownsOf S) :=
    s(.inl p.1, .inr ⟨H.unknown p.1 p.2, mem_unknownsOf.2 ⟨p.1, p.1.2, p.2, rfl⟩⟩)
  have links : #(univ : Finset (S × Fin k)) ≤ #G.edgeFinset := by
    refine card_le_card_of_injOn link (fun p _ => mem_edgeFinset.2 ?_) fun ⟨e, i⟩ _ ⟨e', j⟩ _ same => ?_
    · exact (mem_edgeSet G).2 ⟨Sum.inl_ne_inr, .inl ⟨_, _, rfl, rfl, mem_edgesAt.2 ⟨p.2, rfl⟩⟩⟩
    · obtain ⟨rfl, same⟩ : e = e' ∧ H.unknown e i = H.unknown e' j := by simpa [link] using same
      rw [H.distinct e same]
  replace links : (#S * k : ℝ) ≤ #G.edgeFinset := by
    rw [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at links
    exact_mod_cast links
  have nodes : (Fintype.card (S ⊕ H.unknownsOf S) : ℝ) = #S + #(H.unknownsOf S) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Nat.cast_add]
  have dense : c * (#S + #(H.unknownsOf S)) ≤ #S * k :=
    calc c * (#S + #(H.unknownsOf S)) ≤ c * (#S + (k / c - 1) * #S) := by gcongr
      _ = #S * k := by field_simp; ring
  have moore := G.moore_bound hc.le (nodes ▸ dense.trans links)
    (girth.trans_le (Embedding.comap node _).isContained.egirth_le)
  have unknowns : (#(H.unknownsOf S) : ℝ) ≤ k * #S := by exact_mod_cast card_unknownsOf_le S
  have nonempty : (0 : ℝ) < #S := Nat.cast_pos.2 (card_pos.2 ⟨e, he⟩)
  rw [le_div_iff₀ (by positivity)] at small
  linarith

/-- If the girth is proportional to the logarithm of `M`, then sets of `M ^ Ω(1)` edges expand almost as in a tree. -/
theorem exists_expands_of_noShortCycles {H : ℕ → Hypergraph k} {C : ℕ} (girth : ∀ m, (H m).NoShortCycles m)
    (size : ∀ m, (H m).M ≤ C ^ (m + 1)) {α : ℝ} (nonneg : 0 ≤ α) (below : α < k - 1) :
    ∃ δ > (0 : ℝ), ∀ᶠ m in atTop, (H m).Expands α ((H m).M ^ δ) := by
  have ratio : 1 < k / (α + 1) := (one_lt_div (by linarith)).2 (by linarith)
  obtain ⟨b, hb, square⟩ : ∃ b : ℝ, 1 < b ∧ b * b = k / (α + 1) :=
    ⟨_, Real.lt_sqrt_of_sq_lt (by rwa [one_pow]), Real.mul_self_sqrt (by linarith)⟩
  have base : (1 : ℝ) < C + 2 := by linarith [C.cast_nonneg (α := ℝ)]
  have pos := Real.logb_pos base hb
  refine ⟨Real.logb (C + 2) b, pos, ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop (b * (k + 2))] with m large
  refine ((girth m).expands (c := b * b) (by positivity)).mono ?_ ?_
  · rw [square, div_div_cancel₀ (by linarith : (k : ℝ) ≠ 0)]
    linarith
  · have size : ((H m).M : ℝ) ≤ (C + 2) ^ (m + 1) := by
      exact_mod_cast (size m).trans (Nat.pow_le_pow_left (Nat.le_add_right C 2) _)
    calc ((H m).M : ℝ) ^ Real.logb (C + 2) b ≤ ((C + 2 : ℝ) ^ (m + 1)) ^ Real.logb (C + 2) b :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) size pos.le
      _ = b ^ m * b := by
          rw [← Real.rpow_pow_comm (by linarith), Real.rpow_logb (by linarith) base.ne' (by linarith), pow_succ]
      _ ≤ (b * b) ^ m / (k + 2) := by
          rw [le_div_iff₀ (by positivity), mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left large (by positivity)

end Hypergraph
end LinearLength

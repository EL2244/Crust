import PolyMultipliers.Projection
import PolyMultipliers.ListProperty
/-! The list property from pins, and decoding of the witness. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F I W O : Type} [Field B] [Field F] [Algebra B F] [Fintype I] [Fintype W] {Dom : Finset B}
  {μ As : ℕ}

lemma masked_height [FiniteDimensional B F] (σ : Split B B I μ) {H d : ℕ} (ζ : F) {D : B[X]}
    {P : W → B[X]} (hD : D ≠ 0) (hd : D.natDegree ≤ d)
    (hP : ∀ i, (P i).degree < (μ * H + finrank B F * μ + d : ℕ)) :
    σ.Height H (finrank B F + d) fun i => rat (P i) / rat (aeval σ.sg (minpoly B ζ) * D) := by
  obtain ⟨N, D', hN, h1, e, -, h2⟩ := σ.components (B₀ := B) hD hd
  rw [finrank_self, one_mul] at h1 h2
  have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
  refine ⟨minpoly B ζ * N, fun i => D' * P i, mul_ne_zero (minpoly.ne_zero_of_finite B ζ) hN.ne_zero,
    natDegree_mul_le_of_le (minpoly.natDegree_le _) h1, fun i => ⟨?_, ?_⟩⟩
  · dsimp only
    rw [← σ.asm_cmp (D' * P i), ← add_assoc]
    exact σ.asm_deg (h2 (H + finrank B F) _ (by rw [mul_add, mul_comm μ (finrank B F)]; exact hP i))
  · have := rat_ne hD'
    rw [map_mul, ← e, ← mul_assoc, mul_comm _ D']
    simp only [rat, map_mul _ D'] at this ⊢
    rw [mul_div_mul_left _ _ this]

theorem pins_property [Fintype B] [Fintype F] (σ : Split B B I μ) {w e τ H J ℒ₄ ℒ₅ : ℕ}
    {εz εζ : ℝ} {ε₁ ε₂ ε₃ : ℝ≥0} (U : Fin w → Dom → B) {Z : Finset F} (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    {Mu : F → Fin w → B[X]} {c δ N₁ : ℕ} (hc : finrank B F = c) (hδ : δ = c * μ)
    (hN₁ : N₁ = μ * H + δ + e - 1) (hM : ∀ ζ ∈ Z, ∀ a, (Mu ζ a).natDegree ≤ δ + e)
    (h2 : 2 ≤ c) (he : c ≤ e) (heJ : e ≤ J + 1)
    (hJ : ((#Dom).choose e * (1 / Fintype.card B) ^ e / (J + 1).choose e : ℝ) ≤ 1 / Fintype.card F)
    (hN : N₁ ≤ As) (h₄ : pack Dom As N₁ ≤ ℒ₄) (hA : μ * H + δ + 2 * (c - 1) ≤ As - J)
    (h₅ : pack Dom (As - J) (μ * H + δ + 2 * (c - 1)) ≤ ℒ₅) (hz : 0 < εz) (hζ : 0 < εζ)
    (hε₁ : ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ * ((#Z * ℒ₅) ^ 2 + (ℒ₄ / εz) ^ (w + 1) / εζ) ≤ ε₁)
    (hε₂ : εζ + (c * τ : ℕ) / #Z ≤ ε₂) (hε₃ : εz + 1 / Fintype.card F ≤ ε₃) :
    let ψ := fun t : Hand ((Fin τ → F) × (Fin w → Fin τ → F)) O F (Fin w → Fin e → B) =>
      lateMult (Mu t.ζ) (aeval σ.sg (minpoly B t.ζ)) t.late
    ∃ (Λ : (Fin τ → F) × (Fin w → Fin τ → F) → Finset (Fin w → RatFunc B))
      (star : (Fin τ → F) × (Fin w → Fin τ → F) → Fin w → RatFunc B),
      (∀ p, ∀ φ ∈ Λ p, φ ∈ fracList (μ * H) (δ + (c - 1)) (As - J) U) ∧
      ListProperty σ H 1 (2 * c - 1)
        (.coin ε₁ (Fin τ → Z) fun χ => .send (Fin w → Fin τ → F) fun υ => .done (fun j => (χ j).1, υ))
        Λ ε₂ Z ε₃ (fun t G => Survives U N₁ As t.past.1 t.past.2 (ψ t) G) (fun _ G => G) ψ
        fun t _ => star t.past := by
  intro ψ
  by_cases hQ : c < Fintype.card B
  swap
  · refine ⟨fun _ => ∅, fun _ => 0, by simp, Proto.rbr_of_forall (fun p => ⟨by simp, by simp,
      fun o h => Proto.rbr_of_forall (fun t G hG => (hQ ?_).elim) _⟩) _⟩
    have a := hG.2.2.trans ((card_le_univ _).trans (Fintype.card_le_of_injective _
      (Subtype.val_injective (p := (· ∈ Dom)))))
    have b := Nat.le_mul_of_pos_right c σ.pos
    omega
  have := Module.finite_of_finrank_pos (R := B) (M := F) (by omega)
  subst hc
  let m : F → B[X] := fun ζ => aeval σ.sg (minpoly B ζ)
  have md : ∀ ζ, (m ζ).natDegree ≤ δ := fun ζ => hδ ▸ mask_deg σ ζ
  have mr : ∀ ζ ∈ Z, ∀ x : Dom, ev (m ζ) x ≠ 0 := fun ζ h => mask_root σ fun ⟨b, e⟩ =>
    gen_ne (hZ ζ h) (X_sub_C_ne_zero b) (by simp; omega) (by simp [e])
  let Match : (Fin τ → F) → (Fin w → Fin τ → F) → (Fin w → RatFunc B) → Prop := fun χ υ φ =>
    ∃ ζ ∈ Z, ∃ S D P, As - J ≤ #S ∧
      Frac (μ * H + δ) (finrank B F - 1) S (fun a x => ev (m ζ) x * U a x) D P ∧
      (∀ a, φ a = rat (P a) / rat (m ζ * D)) ∧ (∀ j, aeval (χ j) (m ζ * D) ≠ 0) ∧
      ∀ a j, aeval (χ j) (P a) = υ a j * aeval (χ j) (m ζ * D)
  have hstar : ∀ p : (Fin τ → F) × (Fin w → Fin τ → F), ∃ φ, ∀ φ', Match p.1 p.2 φ' → Match p.1 p.2 φ :=
    fun p => by
      by_cases h : ∃ φ, Match p.1 p.2 φ
      · exact h.imp fun _ h _ _ => h
      · exact ⟨0, fun φ hφ => (h ⟨φ, hφ⟩).elim⟩
  choose star hstar using hstar
  -- at most one tuple matches
  have uniq : Pr (fun χ : Fin τ → Z => ∃ υ φ φ', Match (fun j => χ j) υ φ ∧ Match (fun j => χ j) υ φ' ∧
      φ ≠ φ') ≤ ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ * (#Z * ℒ₅) ^ 2 := by
    have hf := fun ζ => (fracList_le (fun a x => ev (m ζ) x * U a x) hA).trans (Nat.cast_le.2 h₅)
    let Ls := Z.biUnion fun ζ => (Set.finite_of_encard_le_coe (hf ζ)).toFinset.image
      fun φ a => φ a / rat (m ζ)
    have hL : #Ls ≤ #Z * ℒ₅ := card_biUnion_le_card_mul _ _ _ fun ζ _ => card_image_le.trans (by
      have := hf ζ
      rwa [(Set.finite_of_encard_le_coe (hf ζ)).encard_eq_coe_toFinset_card, Nat.cast_le] at this)
    have hm : ∀ χ υ φ, Match χ υ φ → φ ∈ Ls := fun χ υ φ ⟨ζ, h, S, D, P, a, b, c, _⟩ =>
      mem_biUnion.2 ⟨ζ, h, mem_image.2 ⟨_, (Set.Finite.mem_toFinset _).2 ⟨S, D, P, a, b, rfl⟩,
        _root_.funext fun i => by rw [c, div_div, mul_comm (m ζ)]; exact congrArg _ (map_mul _ _ _).symm⟩⟩
    refine le_trans ?_ ((Pr_union (Ls ×ˢ Ls) (fun x (χ : Fin τ → Z) => ∃ υ,
      Match (fun j => χ j) υ x.1 ∧ Match (fun j => χ j) υ x.2 ∧ x.1 ≠ x.2)
      (ε := ((N₁ + w * (δ + e) : ℕ) / #Z : ℝ) ^ τ) fun x _ => ?_).trans ?_)
    · apply Pr_mono
      exact fun χ ⟨υ, φ, φ', a, b, c⟩ => ⟨(φ, φ'), mem_product.2 ⟨hm _ _ _ a, hm _ _ _ b⟩, υ, a, b, c⟩
    · by_cases h : ∃ χ υ, Match χ υ x.1 ∧ Match χ υ x.2 ∧ x.1 ≠ x.2
      swap
      · exact (Pr_false fun χ h' => h ⟨_, h'⟩).trans_le (by positivity)
      obtain ⟨-, -, ⟨ζ, -, S, D, P, -, b, c, -⟩, ⟨ζ', -, S', D', P', -, b', c', -⟩, hne⟩ := h
      obtain ⟨a, hne⟩ := Function.ne_iff.1 hne
      replace b := b.unmask (mask_ne σ ζ) (md ζ)
      replace b' := b'.unmask (mask_ne σ ζ') (md ζ')
      have cross : ∀ {p q p' q' : B[X]}, q ≠ 0 → q' ≠ 0 →
          (rat p / rat q = rat p' / rat q' ↔ p * q' = p' * q) := fun hq hq' => by
        rw [div_eq_div_iff (rat_ne hq) (rat_ne hq'), ← rat_inj.eq_iff]; simp only [rat, map_mul]
      have h0 : m ζ' * D' * P a - m ζ * D * P' a ≠ 0 := fun e => hne (by
        rw [c, c', cross b.ne b'.ne]; linear_combination e)
      have hw := Nat.mul_le_mul_right (δ + e) a.pos
      refine le_trans ?_ (Pr_all_roots h0 ((natDegree_le_pred (deg_sub_lt (deg_mul_lt b'.degD
        (b.degP a) le_rfl) (deg_mul_lt b.degD (b'.degP a) le_rfl))).trans (by omega)) Z τ)
      apply Pr_mono
      rintro χ ⟨υ, h, h', -⟩ j
      have key : ∀ {φ} {E Q : B[X]}, Match (fun j => χ j) υ φ → E ≠ 0 → φ a = rat Q / rat E →
          aeval (χ j : F) Q = υ a j * aeval (χ j : F) E := fun ⟨ξ, _, _, D, P, _, b, c, d, e⟩ hE h => by
        have := congrArg (aeval (χ j : F))
          ((cross hE (mul_ne_zero (mask_ne σ ξ) b.ne)).1 (h.symm.trans (c a)))
        rw [map_mul, map_mul (aeval _) (P a), e a j, mul_right_comm] at this
        exact mul_right_cancel₀ (d j) this
      rw [map_sub, map_mul _ _ (P a), map_mul _ _ (P' a), key h b.ne (c a), key h' b'.ne (c' a)]
      ring
    · rw [card_product, mul_comm, ← sq, Nat.cast_pow]
      gcongr
      exact_mod_cast hL
  have hβ : (1 / Fintype.card B : ℝ) ^ e ≤ 1 / Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := B) (V := F), Nat.cast_pow, ← one_div_pow]
    exact pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀
      (by exact_mod_cast Fintype.card_pos) (by positivity)) he
  have hrich := rich (τ := τ) (dψ := δ + e) U (fun ζ : Z => Mu ζ) (fun ζ => m ζ) (fun ζ => mask_ne σ _)
    (fun ζ z a => natDegree_add_le_of_degree_le (hM ζ ζ.2 a) (natDegree_mul_le_of_le (md ζ)
      ((natDegree_le_pred (poly_degree (z a))).trans (Nat.sub_le _ _)))) Z hN h₄ hz hζ hβ
  refine ⟨fun p => ({star p} : Finset _).filter (Match p.1 p.2), star, fun p φ hφ => ?_, _,
    (Pr_or_le _ _).trans ((add_le_add uniq hrich).trans (le_trans (le_of_eq (by ring)) hε₁)),
    fun χ hχ υ => ?_⟩
  · obtain ⟨ζ, -, S, D, P, a, b, c, -⟩ := (mem_filter.1 hφ).2
    exact ⟨S, _, P, a, b.unmask (mask_ne σ ζ) (md ζ), _root_.funext c⟩
  rw [not_or, not_lt] at hχ
  obtain ⟨c1, c2⟩ := hχ
  have one : ∀ {φ φ'}, Match (fun j => χ j) υ φ → Match (fun j => χ j) υ φ' → φ = φ' :=
    fun a b => by_contra fun h => c1 ⟨υ, _, _, a, b, h⟩
  refine ⟨(card_filter_le _ _).trans_eq (card_singleton _), fun φ hφ => ?_, fun o h => ?_⟩
  · obtain ⟨ζ, -, S, D, P, -, b, c, -⟩ := (mem_filter.1 hφ).2
    rw [_root_.funext c, show 2 * finrank B F - 1 = finrank B F + (finrank B F - 1) by omega]
    exact masked_height σ ζ b.ne b.degD (hδ ▸ b.degP)
  choose T t1 t2 using fun j => conj_few (B := B) (aeval (χ j : F) σ.sg)
  refine ⟨_, (Pr_or_le _ fun ζ : Z => ζ.1 ∈ univ.biUnion T).trans
    ((add_le_add c2 ?_).trans hε₂), fun ζ hζ => ?_⟩
  · rw [Pr_mem]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
    exact (card_le_card inter_subset_right).trans
      ((card_biUnion_le_card_mul univ T _ fun j _ => t1 j).trans_eq (by rw [card_fin, mul_comm]))
  rw [not_or] at hζ
  obtain ⟨d1, d3⟩ := hζ
  have hmχ : ∀ j, aeval (χ j : F) (m ζ) ≠ 0 := fun j e =>
    d3 (mem_biUnion.2 ⟨j, mem_univ _, t2 j _ (by rwa [aeval_algHom_apply])⟩)
  have h3 := not_lt.1 fun h => d1 ⟨υ, Match (fun j => χ j) υ, fun φ hφ => by
    have := light (k' := μ * H + δ) (As := As) rfl he hQ heJ hJ U (fun j => hZ _ (χ j).2) υ (Mu ζ)
      (mask_ne σ _) (mr _ ζ.2) hmχ φ fun ⟨S, D, P, a, b, c, d⟩ =>
      hφ ⟨ζ, ζ.2, S, D, P, a, b, c, fun j => by
        rw [map_mul]
        exact mul_ne_zero (hmχ j) (gen_ne (hZ _ (χ j).2) b.ne (by have := b.degD; omega)), d⟩
    rw [← hN₁] at this
    exact (Pr_inst _ _ _).trans_le this, h⟩
  refine ⟨_, h3.trans hε₃, fun z hz G hG => ?_⟩
  obtain ⟨φ, a, b⟩ : ∃ φ, Match (fun j => χ j) υ φ ∧
      rat G = ∑ a, rat (lateMult (Mu ζ) (m ζ) z a) * φ a :=
    by_contra fun hn => hz ⟨G, hG, fun φ a b => hn ⟨φ, a, b⟩⟩
  have a' := hstar (fun j => χ j, υ) φ a
  refine ⟨mem_filter.2 ⟨mem_singleton_self _, a'⟩, ?_⟩
  rw [one a a'] at b
  exact b

theorem pins_decode (σ : Split B B I μ) {H J : ℕ} {U : W → Dom → B} {S : Finset Dom}
    (hA : μ * H + 2 * J ≤ As) (hS : As ≤ #S) {f : Table B (W × I) H}
    (hf : #{x ∈ S | ∃ a, ev (σ.asm fun u => f (a, u)) x ≠ U a x} ≤ J) :
    ∃ g ∈ decode (μ * H) J U S, ∀ a u, σ.cmp (g a) u = f (a, u) := by
  refine ⟨fun a => ⟨σ.asm fun u => f (a, u), mem_degreeLT.2 (σ.asm_deg fun u =>
    mem_degreeLT.1 (f (a, u)).2)⟩, (decode_eq (hA.trans hS)).2 fun a =>
      le_trans (card_le_card fun x hx => ?_) hf, fun a u => ?_⟩
  · simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, a, hx.2⟩
  · exact congrFun (σ.cmp_asm fun u => (f (a, u) : B[X])) u
end PolyMultLevels

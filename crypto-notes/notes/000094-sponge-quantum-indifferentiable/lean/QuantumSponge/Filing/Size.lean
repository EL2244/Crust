import QuantumSponge.Filing.Gamma
import QuantumSponge.Filing.Routes
import QuantumSponge.Worlds.Tracking
import Shared.Quantum.Permutation.Degree

/-! # The ideal world stays small (Lemma 9.10)

After queries of cost `t`, the registers that have left their initial state lie in a tree, and this tree and the private database
have at most `t` elements together. Γ† takes such a state to one of degree at most `t`. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum Iteration Function
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] {A : Type} [Fintype A]

/-- The registers of the paths outside `T` are in their initial state, and the private database has at most `u` entries. -/
structure Inside (T : List M → Prop) (u : ℕ) (χ : Ket S.Ideal) : Prop where
  blank : ∀ p : S.paths, ¬T p → S.Blank p χ
  small : ∀ k, χ k ≠ 0 → #k.2.2 ≤ u

/-- The states of database size at most `t` (Definition 9.9). -/
def sizeLE (t : ℕ) : Submodule ℂ (Ket S.Ideal) :=
  Submodule.span ℂ {χ | ∃ T u, PrefixClosed T ∧ T [] ∧ S.count T + u ≤ t ∧ S.Inside T u χ}

variable {S} {T T' : List M → Prop} {u t ℓ : ℕ} {χ : Ket S.Ideal}

theorem idealStart_mem : S.idealStart ∈ S.sizeLE 0 := by
  have empty (k) (h : S.idealStart k ≠ 0) : k.2 = (fun _ => none, ∅) := by_contra fun ne => right_ne_zero_of_mul h (ket_of_ne ne)
  refine Submodule.subset_span ⟨(· = []), 0, fun _ _ h => by simp at h, rfl, ?_,
    fun p _ => ⟨fun k h => by rw [empty k h], fun _ _ _ => rfl⟩,
    fun k h => by simp [empty k h]⟩
  simpa [count] using S.nil_notMem

theorem count_or_le (s : Finset (List M)) (h : ∀ p ∈ S.paths, T' p → p ∈ s) : S.count (fun p => T p ∨ T' p) ≤ S.count T + #s := by
  refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_union] at hp ⊢
  exact hp.2.imp (fun h => ⟨hp.1, h⟩) (h p hp.1)

theorem extend_update {p : S.paths} {p' : List M} (ne : p' ≠ p) (f : S.paths → X) (y : X) :
    S.extend S.iv (update f p y) p' = S.extend S.iv f p' := by
  unfold extend
  split_ifs
  exacts [update_of_ne (fun e => ne (congrArg Subtype.val e)) _ _, rfl]

theorem Inside.mask (h : S.Inside T u χ) {E : S.Ideal → Prop}
    (indep : ∀ p : S.paths, ¬T p → ∀ f y μ, μ.1 p = none → (E (update f p y, μ) ↔ E (f, μ))) : S.Inside T u (mask E χ) := by
  refine ⟨fun p hp => ⟨fun k hk => (h.blank p hp).empty k (mask_ne_zero.1 hk).2, fun f y μ => ?_⟩,
    fun k hk => h.small k (mask_ne_zero.1 hk).2⟩
  by_cases zero : χ (f, μ) = 0
  · simp [QuantumSponge.mask, Set.indicator, (h.blank p hp).uniform, zero]
  · exact Set.indicator_eq_indicator (indep p hp f y μ ((h.blank p hp).empty _ zero)) ((h.blank p hp).uniform f y μ)

/-- An operator on the simulator's memory that touches no register outside `T` and adds at most `d` entries. -/
theorem Inside.controlled (h : S.Inside T u χ) (B : (S.paths → X) → Op S.Memory) (d : ℕ)
    (keeps : ∀ f μ' μ, B f μ' μ ≠ 0 → (∀ p : S.paths, ¬T p → μ'.1 p = μ.1 p) ∧ #μ'.2 ≤ #μ.2 + d)
    (indep : ∀ p : S.paths, ¬T p → ∀ f y, B (update f p y) = B f) : S.Inside T (u + d) (controlled B *ᵥ χ) := by
  refine ⟨fun p hp => ⟨fun k hk => ?_, fun f y μ => by simp only [controlled_mulVec, indep p hp, (h.blank p hp).uniform]⟩,
    fun k hk => ?_⟩ <;>
    obtain ⟨μ, step, hμ⟩ := exists_ne_zero_of_mulVec_ne_zero (controlled_mulVec B χ k ▸ hk)
  · exact ((keeps _ _ _ step).1 p hp).trans ((h.blank p hp).empty _ hμ)
  · exact (keeps _ _ _ step).2.trans (Nat.add_le_add_right (h.small _ hμ) d)

theorem Inside.or (h : S.Inside T u χ) (T' : List M → Prop) : S.Inside (fun p => T p ∨ T' p) u χ :=
  ⟨fun p hp => h.blank p fun h => hp (.inl h), h.small⟩

theorem raises_of_inside {r : Reading S.Ideal A} (h : ∀ a t T u χ, PrefixClosed T → T [] → S.count T + u ≤ t → S.Inside T u χ →
    r.unpack *ᵥ mask (r.value · = a) (r.unpack *ᵥ χ) ∈ S.sizeLE (t + ℓ)) : r.Raises S.sizeLE ℓ := fun t χ hχ => by
  rw [Reading.select, ← sum_mask r.value (fun _ => mem_univ _) fun a => r.unpack *ᵥ χ a, mulVec_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  simp only [← proj_eq_mask] at h ⊢
  let read := r.unpack.mulVecLin ∘ₗ (proj (r.value · = a)).mulVecLin ∘ₗ r.unpack.mulVecLin
  suffices S.sizeLE t ≤ (S.sizeLE (t + ℓ)).comap read from this (hχ a)
  exact Submodule.span_le.2 fun ψ ⟨T, u, closed, root, size, inside⟩ => h a t T u ψ closed root size inside

/-- A hash query adds the prefixes of its path to the tree. -/
theorem ReadsPath.raises_size {γ : (List M → X) → A} (reads : S.ReadsPath ℓ γ) :
    (Reading.plain fun k : S.Ideal => γ (S.extend S.iv k.1)).Raises S.sizeLE ℓ := by
  obtain ⟨p, short, -, only⟩ := reads
  refine raises_of_inside fun a t T u χ closed root size inside => ?_
  simp only [Reading.plain, one_mulVec]
  refine Submodule.subset_span ⟨_, u, fun q m => Or.imp (closed q m) (List.prefix_append _ _).trans, .inl root, ?_,
    (inside.or (· <+: p)).mask fun q hq f y _ _ => ?_⟩
  · have := count_or_le (S := S) (T := T) (T' := (· <+: p)) (p.inits.toFinset.erase []) fun q hq h => by simp [ne_nil_of_mem hq, h]
    rw [card_erase_of_mem (by simp)] at this
    have := p.inits.toFinset_card_le.trans_eq p.length_inits
    omega
  · rw [only _ (S.extend S.iv f) fun p' h => by rw [extend_update fun e : p' = q => hq (.inr (e ▸ h))]]

/-- A call to the simulator adds one path to the tree, or one entry to the private database. -/
theorem raises_size_call [Zero A] (shown : X → A) (z : Z) : (S.idealReading shown z).Raises S.sizeLE 1 := by
  refine raises_of_inside fun a t T u χ closed root size inside => ?_
  -- Treat one route at a time.
  obtain ⟨s, hs, -⟩ := exists_classes (fun k : S.Ideal => S.routeOf z k.1 k.2) fun k : S.Ideal => S.routeOf z k.1 k.2
  rw [← proj_eq_mask, ← show _ = χ from sum_mask _ hs fun _ => χ]
  simp only [mulVec_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  replace inside := inside.mask (E := fun k => S.routeOf z k.1 k.2 = r) fun p _ f y μ empty => Eq.congr_left <|
    route_congr rfl fun p' shows _ => by rw [extend_update fun e => by rw [e, extend_coe, empty] at shows; cases shows]
  have route (k) (h : mask (fun k => S.routeOf z k.1 k.2 = r) χ k ≠ 0) := (mask_ne_zero.1 h).1
  generalize mask (fun k => S.routeOf z k.1 k.2 = r) χ = ψ at inside route
  let B (f : S.paths → X) := S.unpackOn z r * (proj (fun μ => (S.answerOn z f μ r).elim 0 shown = a) * S.unpackOn z r)
  have onRoute : (S.idealReading shown z).unpack *ᵥ proj ((S.idealReading shown z).value · = a) *ᵥ (S.idealReading shown z).unpack *ᵥ ψ =
      controlled B *ᵥ ψ := by
    funext k
    have stays (μ') (h : (S.unpackOn z r *ᵥ fun μ => ψ (k.1, μ)) μ' ≠ 0) : S.routeOf z k.1 μ' = r := by
      obtain ⟨μ, step, hμ⟩ := exists_ne_zero_of_mulVec_ne_zero h
      obtain rfl := route _ hμ
      exact S.keepsKey z k.1 _ _ step
    have middle : (fun μ => (proj ((S.idealReading shown z).value · = a) *ᵥ (S.idealReading shown z).unpack *ᵥ ψ) (k.1, μ)) =
        mask (fun μ => (S.answerOn z k.1 μ r).elim 0 shown = a) (S.unpackOn z r *ᵥ fun μ => ψ (k.1, μ)) := by
      rw [← mask_congr (E := ((S.reading shown k.1 z).value · = a)) fun μ h => by rw [← stays μ h]; rfl,
        ← switch_mulVec (key := S.routeOf z k.1) (S.unpackOn z) fun μ => route (k.1, μ), proj_eq_mask]
      exact funext fun μ => Set.indicator_eq_indicator .rfl (controlled_mulVec _ ψ (k.1, μ))
    refine (controlled_mulVec _ _ k).trans ?_
    rw [middle, controlled_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, proj_eq_mask]
    exact congrFun (switch_mulVec _ fun μ h => stays μ (mask_ne_zero.1 h).2) _
  have twice {f μ' μ} (h : B f μ' μ ≠ 0) : ∃ ν, S.unpackOn z r μ' ν ≠ 0 ∧ S.unpackOn z r ν μ ≠ 0 := by
    obtain ⟨ν, -, term⟩ := exists_ne_zero_of_sum_ne_zero h
    simp only [proj, diagonal_mul] at term
    exact ⟨ν, left_ne_zero_of_mul term, right_ne_zero_of_mul (right_ne_zero_of_mul term)⟩
  rw [onRoute]
  cases r with
  | none =>
    have step {μ' μ : S.Memory} (h : S.unpackOn z none μ' μ ≠ 0) : μ'.1 = μ.1 ∧ S.prim.forget z μ'.2 = S.prim.forget z μ.2 :=
      ⟨by_contra fun no => left_ne_zero_of_mul h (one_apply_ne no),
        by_contra fun no => right_ne_zero_of_mul h (compressAlong_apply_of_ne (S.prim.forget_forget z) no)⟩
    refine Submodule.subset_span ⟨T, u + 1, closed, root, by omega, inside.controlled B 1 (fun f μ' μ h => ?_) fun _ _ _ _ => rfl⟩
    obtain ⟨ν, h₁, h₂⟩ := twice h
    refine ⟨fun p _ => by rw [(step h₁).1, (step h₂).1], ?_⟩
    have rest := card_le_card (S.prim.forget_subset z μ.2)
    rw [← (step h₂).2, ← (step h₁).2] at rest
    by_cases same : S.prim.forget z μ'.2 = μ'.2
    · rw [same] at rest; omega
    · obtain ⟨db, defined⟩ := IdealOracle.forget_ne_iff.1 same
      have := db.card_forget defined
      omega
  | some e =>
    by_cases zero : ψ = 0
    · rw [zero, mulVec_zero]; exact zero_mem _
    obtain ⟨k, hk⟩ := Function.ne_iff.1 zero
    obtain ⟨p, found, follows⟩ := route_eq_some.1 (route k hk)
    have inTree : T p := found.holds.elim (· ▸ root) fun shows => by_contra fun out => by
      obtain ⟨hp, shows⟩ := extend_eq_some.1 shows
      cases shows.symm.trans ((inside.blank ⟨p, hp⟩ out).empty k hk)
    refine Submodule.subset_span ⟨fun q => T q ∨ q = source (S.prim.point z) e, u, fun q m h => .inl ?closed, .inl root, ?size,
      (inside.or (· = source (S.prim.point z) e)).controlled B 0 (fun f μ' μ h => ?keeps) fun q hq f y => ?independent⟩
    case closed =>
      rcases h with h | h
      · exact closed q m h
      obtain ⟨m', near⟩ := follows.near
      rw [← show q ++ [m] = _ from h] at near
      split_ifs at near
      exacts [(List.append_inj' near rfl).1 ▸ inTree, closed _ _ (closed _ _ (near ▸ inTree))]
    case size =>
      have := count_or_le (S := S) (T := T) (T' := (· = source (S.prim.point z) e)) {source (S.prim.point z) e} fun _ _ => mem_singleton.2
      rw [card_singleton] at this
      omega
    case keeps =>
      obtain ⟨ν, h₁, h₂⟩ := twice h
      have same {μ' μ : S.Memory} (h : S.unpackOn z (some e) μ' μ ≠ 0) : μ'.2 = μ.2 :=
        by_contra fun no => right_ne_zero_of_mul h (one_apply_ne no)
      refine ⟨fun q hq => ?_, by rw [same h₁, same h₂]; rfl⟩
      simpa only [extend_coe] using (S.extend_eq_of_openCell (left_ne_zero_of_mul h₁) q fun h => hq (.inr h)).trans
        (S.extend_eq_of_openCell (left_ne_zero_of_mul h₂) q fun h => hq (.inr h))
    case independent =>
      simp only [B, answerOn, extend_update (p := q) (p' := source (S.prim.point z) e) fun h => hq (.inr h.symm)]

variable [Fintype Φ] [DecidableEq Φ]

theorem adjoint_mem (e : S.prim.Embedding) (hχ : χ ∈ S.sizeLE t) : (S.Γ e)ᴴ *ᵥ χ ∈ S.prim.degreeLE t := by
  suffices S.sizeLE t ≤ (S.prim.degreeLE t).comap (S.Γ e)ᴴ.mulVecLin from this hχ
  refine Submodule.span_le.2 fun χ ⟨T, u, closed, _, size, inside⟩ => ?_
  show (S.Γ e)ᴴ *ᵥ χ ∈ S.prim.degreeLE t
  rw [Γ, conjTranspose_mul, conjTranspose_mul, conjTranspose_proj, ← mulVec_mulVec, ← mulVec_mulVec, proj_eq_mask, mul_basisMap,
    ← sum_smul_ket (mask _ _), mulVec_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [mulVec_smul]
  by_cases zero : mask S.Good (((S.write []).submatrix id S.file)ᴴ *ᵥ χ) I = 0
  · rw [zero, zero_smul]; exact zero_mem _
  obtain ⟨good, (overlap : braket (fun k => S.write [] k (S.file I)) χ ≠ 0)⟩ := mask_ne_zero.1 zero
  obtain ⟨k, -, term⟩ := exists_ne_zero_of_sum_ne_zero overlap
  have entries : #(S.file I).2 ≤ u := private_eq (star_ne_zero.1 (left_ne_zero_of_mul term)) ▸ inside.small k (right_ne_zero_of_mul term)
  have paths : S.count (S.Has (S.file I).1) ≤ S.count T := card_le_card fun p hp => by
    simp only [mem_filter] at hp ⊢
    refine ⟨hp.1, by_contra fun out => ?_⟩
    obtain ⟨q, has, out, leaf⟩ := exists_leaf closed hp.1 hp.2 out
    exact overlap ((inside.blank q out).braket_write has ⟨leaf, ne_nil_of_mem q.2⟩)
  exact Submodule.smul_mem _ _ (IdealOracle.degreeLE_mono (by have := good.card_file; omega) (e.degree I))

end QuantumSponge.Setting

import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.AnyPredicate.NoisyParities.CoordinatesAndErrorCounts
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements

/-! # Pads by listing the errors

Pseudorandom matrices that are sums of a matrix of low rank and sparse noise give pads (`listSt`). Except with small
probability, every small subcube contains few errors. These are listed one by one, and the indicator of each is a
product of two indicators, each of which ignores one block of coordinates.

The main theorem does not need this file. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.WeakPrfs.Lin NoisyParity Classical

/-- Suppose that any k points are all errors with probability at most 2^(-(f + 1) k). Then a set of at most 2^f points
has more than J errors with probability at most 2^-(J + 1). -/
theorem many_errors_are_rare {Ω X : Type} [Finite Ω] [Nonempty Ω] (C : Finset X) (E : Ω → X → Prop) {f : ℕ}
    (hC : #C ≤ 2 ^ f) (hE : ∀ Y : Finset X, ((unif Ω).pr fun ω => ∀ r ∈ Y, E ω r) ≤ 1 / 2 ^ ((f + 1) * #Y)) (J : ℕ) :
    Rare (J + 1) fun ω => J < #(C.filter (E ω)) := by
  have cd : #(powersetCard (J + 1) C) ≤ 2 ^ (f * (J + 1)) := by
    rw [card_powersetCard, pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hC _)
  refine (Rare.exists_mem _ cd (Q := fun Y ω => ∀ r ∈ Y, E ω r) fun Y hY => ?_).mono fun ω h => ?_
  · have := hE Y
    rwa [(mem_powersetCard.1 hY).2, show (f + 1) * (J + 1) = J + 1 + f * (J + 1) by ring] at this
  · obtain ⟨Y, sub, c⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    exact ⟨Y, mem_powersetCard.2 ⟨sub.trans (filter_subset _ _), c⟩, fun r hr => (mem_filter.1 (sub hr)).2⟩

/-- The coordinates that p does not send to block i do not depend on that block. -/
theorem place_congr {n T f : ℕ} {p : Fin n → Option (Fin T × Fin f)} {o : V n} {y y' : Fin T → V f} {i : Fin T}
    (e : ∀ i', i' ≠ i → y i' = y' i') {c : Fin n} (h : ¬∃ q, p c = some (i, q)) :
    Generic.place p o y c = Generic.place p o y' c := by
  unfold Generic.place
  rcases hp : p c with _ | ⟨i', q⟩
  · rfl
  · exact congrFun (e i' fun w => h ⟨q, w ▸ hp⟩) q

/-- Erase the noise in the rare case that some subcube of dimension at most f, within one column, has more than 2^Λ
errors. On a subcube, the part of low rank then has one term for each of its products, and the noise has one product of
two factors for each error. This is the identity that gives pads, with two blocks. -/
theorem listSt (Fi : TreeFitsCoordinates) (Ro : TwoPartIdentityGivesPads) : LowRankPlusSparseGivesPads := by
  intro κ j z n τ Λ f₀ L room hf hL pairs
  have short := (Fi κ j z n room.2.2.1 room.1 room.2.1 room.2.2.2.1).short
  have un : 2 ^ j * z ≤ n :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)) (le_trans (Nat.le_mul_of_pos_left _ (by decide)) short)
  -- It is enough to give an identity with two blocks of f bits, for each f.
  refine (Ro κ j z n 2 τ Λ f₀ (2 ^ (L + 2 ^ j * z + 1)) (lv (L + 2 ^ j * z)) room hf fun f a b => ?_).mono
    (Nat.pow_le_pow_right two_pos (by omega)) (NoisyTools.mul_err_le le_rfl (by omega))
  obtain ⟨Ω, _, _, I, _, e, v, N, cI, prf, thin⟩ := pairs f a b
  clear pairs short room
  generalize 2 ^ j * z = u at *
  obtain ⟨ι⟩ : Nonempty (I ↪ Fin (2 ^ (τ * f + u))) := Function.Embedding.nonempty_of_card_le (by simpa using cI)
  obtain ⟨list, hl⟩ := NoisyTools.exists_list_of_ones (V n) (2 ^ Λ)
  -- A key is bad if, in some column, a subcube of dimension at most f has more than 2^Λ errors.
  let bad (ω : Ω) : Prop := ∃ q ∈ (univ : Finset (Finset (Fin n) × V n × V n × V n)), #q.1 ≤ f ∧
    2 ^ Λ < #(((univ.filter fun x : V n => ∀ c ∉ q.1, x c = q.2.2.1 c).image fun x => (q.2.1, x)).filter
      fun r => N ω r q.2.2.2 = 1)
  -- This is rare, by a union bound over the subcubes and columns.
  have rare : Rare (L + u + 1) bad := by
    refine Rare.exists_mem (k := 4 * n) _ (le_of_eq ?_) fun q _ => ?_
    · simp only [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      ring
    by_cases h : #q.1 ≤ f
    · exact ((many_errors_are_rare _ (fun ω r => N ω r q.2.2.2 = 1)
        (card_image_le.trans ((pd_cube q.1 q.2.2.1).trans (Nat.pow_le_pow_right two_pos h)))
        (thin _) (2 ^ Λ)).of_le (by omega)).mono fun ω w => by convert w.2
    · exact rare_of_forall_not _ fun ω w => h w.1
  -- So the matrix stays pseudorandom when the noise of bad keys is erased.
  let N' (ω : Ω) (r : V n × V n) (x : V n) : F2 := if bad ω then 0 else N ω r x
  refine ⟨Ω, inferInstance, inferInstance,
    fun ω q => ∑ c, e ω c q.2.2 * v ω c (q.1, q.2.1) + N' ω (q.1, q.2.1) q.2.2, ?_,
    fun k p inj a => ⟨fun c x _ => Function.extend ι (fun i => e k i x) 0 c, fun o => ?_⟩⟩
  · have inj : Function.Injective fun q : V n × V n × V n => ((q.1, q.2.1), q.2.2) :=
      (Equiv.prodAssoc ..).symm.injective
    refine (NoisyTools.pseudorandom_of_bad (prf.restrict inj) rare fun ω h => funext fun q => ?_).mono le_rfl
      (le_of_eq ?_)
    · exact congrArg _ (ite_eq_right h)
    · rw [← NoisyTools.err_eq]
      exact NoisyTools.err_add_err _
  -- As the blocks vary, the row runs through a subcube on the coordinates G, of dimension at most f.
  let G : Finset (Fin n) := univ.filter fun c => (p c).isSome
  have cG : #G ≤ f := by
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin f)).image some) (fun c => (p c).map Prod.snd)
      (fun c hc => ?_)
      fun c hc c' _ w => ?_).trans (card_image_le.trans (by simp))
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_coe.1 hc)).2
      exact mem_coe.2 (mem_image.2 ⟨q.2, mem_univ _, by simp [hq]⟩)
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (mem_coe.1 hc)).2
      simp only [hq, Option.map_some] at w
      obtain ⟨q', h', w'⟩ := Option.map_eq_some_iff.1 w.symm
      exact inj c c' q.1 q'.1 q.2 hq (by rw [h', ← w'])
  -- In each column, that subcube has at most 2^Λ errors, so they can be listed.
  let cube (x : V n) (o' : V n) : F2 := if ∀ c ∉ G, o' c = o c then N' k (a, o') x else 0
  have few (x : V n) : #{o' | cube x o' = 1} ≤ 2 ^ Λ := by
    by_cases hb : bad k
    · refine le_trans (card_eq_zero.2 (eq_empty_of_forall_notMem fun o' h => ?_)).le (Nat.zero_le _)
      have := (mem_filter.1 h).2
      simp only [cube, N', ite_eq_left hb, ite_self] at this
      exact zero_ne_one this
    refine le_trans (card_le_card_of_injOn (fun o' => (a, o')) (fun o' h => ?_) fun _ _ _ _ w => (Prod.mk.inj w).2)
      (not_lt.1 fun w => hb ⟨(G, a, o, x), mem_univ _, cG, w⟩)
    have h := (mem_filter.1 (mem_coe.1 h)).2
    by_cases g : ∀ c ∉ G, o' c = o c
    · exact mem_coe.2 (mem_filter.2
        ⟨mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, g⟩), (ite_eq_right hb).symm.trans ((ite_eq_left g).symm.trans h)⟩)
    · exact absurd ((ite_eq_right g).symm.trans h) zero_ne_one
  -- Factor i of product t says that the row agrees with error number t outside block i.
  let On (t : Fin (2 ^ Λ)) (i : Fin 2) (x : V n) (y : Fin 2 → V f) : Prop :=
    ∃ o', list (cube x) t = some o' ∧ ∀ c, (¬∃ q, p c = some (i, q)) → o' c = Generic.place p o y c
  refine ⟨fun c y => Function.extend ι (fun i => v k i (a, Generic.place p o y)) 0 c,
    fun t i x y => if On t i x y then 1 else 0,
    fun t i x y y' w => ?_, fun x (y : Fin 2 → V f) => congrArg₂ (· + ·) ?_ ?_⟩
  -- So it ignores block i.
  · have : On t i x y = On t i x y' := propext (exists_congr fun o' => and_congr_right fun _ => forall_congr' fun c =>
      imp_congr_right fun h => by rw [place_congr w h])
    exact if_congr this.to_iff rfl rfl
  -- The part of low rank gives the terms of the first kind.
  · exact Fintype.sum_of_injective ι ι.injective _ _
      (fun c hc => by beta_reduce; rw [Function.extend_apply' _ _ _ hc]; exact zero_mul _)
      fun i => by beta_reduce; rw [ι.injective.extend_apply, ι.injective.extend_apply]
  -- The two factors of product t are both 1 exactly if the row is error number t.
  have inside : cube x (Generic.place p o y) = N' k (a, Generic.place p o y) x := ite_eq_left fun c hc => by
    have : p c = none := Option.not_isSome_iff_eq_none.1 fun w => hc (mem_filter.2 ⟨mem_univ _, w⟩)
    unfold Generic.place
    rw [this]; rfl
  refine inside.symm.trans ((hl _ (few x) _).trans (sum_congr rfl fun t _ => ?_))
  rw [Fin.prod_univ_two]
  beta_reduce
  by_cases w : list (cube x) t = some (Generic.place p o y)
  · have on (i) : On t i x y := ⟨_, w, fun _ _ => rfl⟩
    rw [ite_eq_left (on 0), ite_eq_left (on 1), mul_one]
    exact ite_eq_left w
  refine (ite_eq_right w).trans ?_
  by_cases h0 : On t 0 x y
  · rw [ite_eq_right (c := On t 1 x y), mul_zero]
    rintro ⟨o₁, a₁, b₁⟩
    obtain ⟨o₀, a₀, b₀⟩ := h0
    obtain rfl : o₀ = o₁ := Option.some.inj (a₀.symm.trans a₁)
    refine w (a₀.trans (congrArg some (funext fun c => ?_)))
    by_cases g : ∃ q, p c = some (0, q)
    · obtain ⟨q, g⟩ := g
      exact b₁ c fun ⟨q', g'⟩ =>
        absurd (congrArg Prod.fst (Option.some.inj (g.symm.trans g'))) (show (0 : Fin 2) ≠ 1 by decide)
    · exact b₀ c g
  · rw [ite_eq_right h0, zero_mul]

end Pke.GeneralProof

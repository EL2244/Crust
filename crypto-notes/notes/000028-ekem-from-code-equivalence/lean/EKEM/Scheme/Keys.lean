import EKEM.Scheme.NormalForm
import EKEM.Scheme.Regular

/-! # The key exists and is unique

The codewords with `x = 0` at the pivots have all possible second blocks, once each. So the normal form prescribes the
map `a`, and this map is an isometry because the code is self-dual. -/

noncomputable section
namespace EKEM
open Matrix Module Finset

variable {X C₀ : Padded} {sk : SecretKey} {seed : List Bool} {g : Mask n} {a : Block →ₗ[F] Block}

/-- The test in key generation. Every second block occurs, so that the paper's `H` has dimension `half`, and no nonzero
word of `H` has `x = 0`. -/
structure Keyable (X : Padded) : Prop where
  onto : ∀ y, ∃ c ∈ X, block₂ c.1 = y
  inj : ∀ c ∈ X, block₂ c.1 = 0 → xPart c.1 = 0 → c.1 = 0

/-- A codeword can be reduced modulo `H`. -/
theorem exists_reduced {c} (hc : c ∈ X) :
    ∃ d ∈ X, block₂ d.1 = block₂ c.1 ∧ ∀ i ∈ pivots (shortX X), xPart d.1 i = 0 := by
  obtain ⟨_, hx, same⟩ := exists_of_pivots (shortX X) (xPart c.1)
  obtain ⟨d, hd, zero, rfl⟩ := mem_shortX.1 hx
  exact ⟨c - d, X.sub_mem hc hd, sub_eq_self.2 zero, fun i hi => by simp [same i hi]⟩

/-! ## Scrambling the second block -/

def scrambleMap (a : Block →ₗ[F] Block) : Word × F →ₗ[F] Word × F :=
  (LinearMap.id.prodMap (LinearMap.id.prodMap a)).prodMap .id

theorem scrambleMap_apply (c : Word × F) : scrambleMap a c = ((positions c.1, block₁ c.1, a (block₂ c.1)), c.2) := rfl

theorem scrambleMap_of_zero {c : Word × F} (h : block₂ c.1 = 0) : scrambleMap a c = c :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl (show a (block₂ c.1) = block₂ c.1 by rw [h, map_zero]))) rfl

theorem move_eq_scramble (g : Mask n) (a : Block →ₗ[F] Block) (C : Padded) :
    move g id a C = (move g id id C).map (scrambleMap a) := by
  rw [show move g id id C = _ from move_eq_map 1 1 g C, ← Submodule.map_comp]
  unfold move
  apply image_eq_map_of
  exact fun _ => rfl

theorem mem_scramble_of_zero (inj : Function.Injective a) {c : Word × F} (h : block₂ c.1 = 0) :
    c ∈ X.map (scrambleMap a) ↔ c ∈ X := by
  refine ⟨?_, fun hc => ⟨c, hc, scrambleMap_of_zero h⟩⟩
  rintro ⟨d, hd, rfl⟩
  rwa [scrambleMap_of_zero (inj (h.trans (map_zero a).symm))]

theorem shortX_scramble (inj : Function.Injective a) : shortX (X.map (scrambleMap a)) = shortX X :=
  Submodule.ext fun x => by
    rw [mem_shortX, mem_shortX]
    exact exists_congr fun c => and_congr_left fun h => mem_scramble_of_zero inj h.1

/-- The normal form prescribes `a`. -/
theorem isNormal_scramble {P} (hP : PivotSet P) : IsNormal P (X.map (scrambleMap a)) ↔
    ∀ c ∈ X, (∀ i ∈ P, xPart c.1 i = 0) → a (block₂ c.1) = normalBlock P c.1 := by
  simp +contextual only [IsNormal, Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun c _ => imp_congr (forall₂_congr fun i hi => ?_) ?_
  · rw [scrambleMap_apply, xPart_of_lt _ _ (hP.lt i hi)]
  · rw [scrambleMap_apply, hP.normalBlock_eq]

/-! ## What a key says about the code -/

/-- The secret map, as an isometry. -/
def SecretKey.Valid.toIsometry (h : sk.Valid) : Isometries Block := .of sk.a h.isometry

/-- The key `sk` puts the code `X` in normal form. -/
structure Normalizes (sk : SecretKey) (X : Padded) : Prop where
  valid : sk.Valid
  graph_eq : graph sk.pk.T sk.pk.t = X.map (scrambleMap sk.a)

namespace Normalizes
variable (h : Normalizes sk X)
include h

theorem pivots_eq : sk.pk.P = pivots (shortX X) := by
  rw [← shortX_scramble (a := sk.a) h.valid.toIsometry.injective, ← h.graph_eq]
  exact h.valid.pk.pivots_eq.symm

/-- The formula for the secret map. -/
theorem apply_block : ∀ c ∈ X, (∀ i ∈ sk.pk.P, xPart c.1 i = 0) → sk.a (block₂ c.1) = normalBlock sk.pk.P c.1 :=
  (isNormal_scramble h.valid.pk.pivotSet).1 (h.graph_eq ▸ h.valid.pk.isNormal)

theorem keyable : Keyable X where
  onto y := by
    obtain ⟨x, zero, hu, hv⟩ := h.valid.pk.pivotSet.exists_vector (-(sk.a y).2) (sk.a y).1
    have mem := graphWord_mem sk.pk.T sk.pk.t x
    have normal := h.valid.pk.isNormal _ mem (by simpa [graphWord] using zero)
    obtain ⟨c, hc, eq⟩ := h.graph_eq ▸ mem
    refine ⟨c, hc, h.valid.toIsometry.injective (show sk.a _ = sk.a y from (congrArg (block₂ ·.1) eq).trans ?_)⟩
    refine Prod.ext (funext fun k => ?_) ?_
    · rw [← xPart_natAdd, graphWord, xPart_parts_symm, ← hv]
    · rw [normal]; simp [normalBlock_apply, graphWord, hu]
  inj c hc block zero := by
    have mem : c ∈ graph sk.pk.T sk.pk.t := h.graph_eq ▸ ⟨c, hc, scrambleMap_of_zero block⟩
    exact eq_zero_of_parts zero (by rw [(mem_graph.1 mem).1, zero, zero_vecMul])

theorem unique {sk' : SecretKey} (h' : Normalizes sk' X) (seed : sk.pk.seed = sk'.pk.seed) : sk = sk' := by
  have hP := h.pivots_eq.trans h'.pivots_eq.symm
  have ha : sk.a = sk'.a := LinearMap.ext fun y => by
    obtain ⟨c, hc, rfl⟩ := h.keyable.onto y
    obtain ⟨d, hd, same, zero⟩ := exists_reduced hc
    rw [← same, h.apply_block d hd (h.pivots_eq ▸ zero), h'.apply_block d hd (h'.pivots_eq ▸ zero), hP]
  obtain ⟨hT, ht⟩ := graph_injective (h.graph_eq.trans (ha ▸ h'.graph_eq.symm))
  exact SecretKey.ext (PublicKey.ext seed hP hT ht) ha

end Normalizes

/-! ## Existence -/

theorem Keyable.pivotSet (h : Keyable X) (hX : IsSelfDual X) : PivotSet (pivots (shortX X)) := by
  refine ⟨?_, fun _ => lt_of_mem_pivots_shortX⟩
  let second := secondBlock ∘ₗ LinearMap.fst F Word F
  let x := isLinear_xPart.mk' _ ∘ₗ LinearMap.fst F Word F
  have count := X.finrank_map_add_finrank_inf_ker second
  rw [(Submodule.eq_top_iff' (p := X.map second)).2 h.onto, finrank_top, finrank_block, hX.finrank_eq] at count
  have short : shortX X = image x (X ⊓ LinearMap.ker second) := Submodule.ext fun v =>
    mem_shortX.trans (.symm ((mem_image x.isLinear).trans (exists_congr fun _ => and_assoc)))
  rw [card_pivots, short, finrank_image x.isLinear fun c hc d hd eq => ?_]
  · simp only [R, G] at count
    omega
  have mem := Submodule.sub_mem _ hc hd
  have zero := h.inj _ mem.1 mem.2 ((map_sub x c d).trans (sub_eq_zero.2 eq))
  obtain ⟨C, θ, -, rfl⟩ := hX
  exact sub_eq_zero.1 (Prod.ext zero (by rw [(mem_withPad.1 mem.1).2, zero]; exact map_zero _))

theorem blockDot_normalBlock (P) (c d : Word) : blockDot (normalBlock P c) (normalBlock P d) =
    -(∑ k, xPart c (other P k) * zPart d (other P k) + ∑ k, xPart d (other P k) * zPart c (other P k)) := by
  change ∑ k, zPart c (other P k) * -xPart d (other P k) + ∑ k, -xPart c (other P k) * zPart d (other P k) = _
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem Keyable.exists_isometry (h : Keyable X) (hX : IsSelfDual X) : ∃ a : Isometries Block,
    ∀ c ∈ X, (∀ i ∈ pivots (shortX X), xPart c.1 i = 0) → a (block₂ c.1) = normalBlock (pivots (shortX X)) c.1 := by
  have hP := h.pivotSet hX
  let Y : Padded := X ⊓ LinearMap.ker
    (LinearMap.funLeft F F (Subtype.val : pivots (shortX X) → _) ∘ₗ isLinear_xPart.mk' _ ∘ₗ .fst F Word F)
  have hY {c} : c ∈ Y ↔ c ∈ X ∧ ∀ i ∈ pivots (shortX X), xPart c.1 i = 0 :=
    and_congr_right' (funext_iff.trans Subtype.forall)
  let second := secondBlock ∘ₗ LinearMap.fst F Word F ∘ₗ Y.subtype
  have bij : Function.Bijective second := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨c, hc⟩ zero => ?_, fun y => ?_⟩
    · have zero := h.inj c hc.1 zero (eq_zero_of_pivots (mem_shortX.2 ⟨c, hc.1, zero, rfl⟩) (hY.1 hc).2)
      obtain ⟨C, θ, -, eq⟩ := hX
      exact Subtype.ext (Prod.ext zero ((mem_withPad.1 (eq ▸ hc.1 : c ∈ _)).2.trans (by rw [zero]; exact map_zero _)))
    · obtain ⟨c, hc, rfl⟩ := h.onto y
      obtain ⟨d, hd, same, zero⟩ := exists_reduced hc
      exact ⟨⟨d, hY.2 ⟨hd, zero⟩⟩, same⟩
  let e := LinearEquiv.ofBijective second bij
  let a := (normalBlock (pivots (shortX X)) ∘ₗ LinearMap.fst F Word F ∘ₗ Y.subtype) ∘ₗ e.symm.toLinearMap
  have ha (c : Y) : a (second c) = normalBlock (pivots (shortX X)) c.1.1 :=
    congrArg (fun c : Y => normalBlock _ c.1.1) (e.symm_apply_apply c)
  refine ⟨.of a (bij.2.forall₂.2 fun c d => ?_), fun c hc zero => ha ⟨c, hY.2 ⟨hc, zero⟩⟩⟩
  have zero : form c.1.1 d.1.1 = 0 := by
    obtain ⟨C, θ, hC, eq⟩ := hX
    exact hC.form_eq_zero (mem_withPad.1 (eq.le c.2.1)).1 (mem_withPad.1 (eq.le d.2.1)).1
  rw [form_eq_parts, dotProduct_comm (zPart _), hP.dotProduct_eq (hY.1 c.2).2, hP.dotProduct_eq (hY.1 d.2).2] at zero
  rw [ha, ha]
  change blockDot _ _ = blockDot (block₂ c.1.1) (block₂ d.1.1)
  rw [blockDot_normalBlock, blockDot, dotProduct_comm (block₂ c.1.1).2, dotProduct, dotProduct]
  simp only [xPart_natAdd, zPart_natAdd] at zero
  linear_combination -zero

theorem Keyable.exists_key (h : Keyable X) (hX : IsSelfDual X) (length : seed.length = 512) :
    ∃ sk, Normalizes sk X ∧ sk.pk.seed = seed := by
  obtain ⟨a, ha⟩ := h.exists_isometry hX
  have hP := h.pivotSet hX
  have normal := (isNormal_scramble (a := a.linear) hP).2 ha
  obtain ⟨C, θ, hC, eq⟩ : IsSelfDual (X.map (scrambleMap a.linear)) := by
    rw [← move_one X, ← move_eq_scramble]
    exact hX.move 1 1 a
  obtain ⟨T, t, skew, graph_eq⟩ := exists_graph hC (fun c hc zero => by
    have mem : (c, form θ c) ∈ X.map (scrambleMap a.linear) := eq.ge ⟨c, hc, rfl⟩
    have block : block₂ c = 0 := Prod.ext (funext fun k => (xPart_natAdd c k).symm.trans (congrFun zero _))
      ((congrArg (·.2) (normal _ mem fun i _ => congrFun zero i)).trans
        (funext fun k => neg_eq_zero.2 (congrFun zero _)))
    exact h.inj _ ((mem_scramble_of_zero a.injective block).1 mem) block zero) θ
  rw [← eq] at graph_eq
  refine ⟨⟨⟨seed, pivots (shortX X), T, t⟩, a.linear⟩, ⟨⟨⟨length, skew, ?_, hP.card, ?_⟩, a.form_map⟩, graph_eq⟩, rfl⟩
  · exact congrArg pivots ((congrArg shortX graph_eq).trans (shortX_scramble a.injective))
  · exact (hP.outside_iff skew).2 ((hP.isNormal_iff skew t).1 (graph_eq ▸ normal))

/-! ## The function `makeKey` -/

theorem makeKey_eq_some : makeKey seed C₀ g = some sk ↔ Normalizes sk (move g id id C₀) ∧ sk.pk.seed = seed := by
  have spec (sk : SecretKey) : sk.Valid ∧ sk.pk.seed = seed ∧ graph sk.pk.T sk.pk.t = move g id sk.a C₀ ↔
      Normalizes sk (move g id id C₀) ∧ sk.pk.seed = seed := by
    rw [move_eq_scramble]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  simp only [makeKey, spec]
  exact ⟨fun h => (solution_spec h :), fun h => solution_eq_some h fun _ h' => h'.1.unique h.1 (h'.2.trans h.2.symm)⟩

theorem makeKey_spec (h : makeKey seed C₀ g = some sk) :
    sk.Valid ∧ sk.pk.seed = seed ∧ graph sk.pk.T sk.pk.t = move g id sk.a C₀ := (solution_spec h :)

/-- Key generation aborts exactly when the masked code fails the test. -/
theorem makeKey_isSome (hC : IsSelfDual C₀) (length : seed.length = 512) :
    (makeKey seed C₀ g).isSome ↔ Keyable (move g id id C₀) := by
  simp only [Option.isSome_iff_exists, makeKey_eq_some]
  exact ⟨fun ⟨_, h, _⟩ => h.keyable, fun h => h.exists_key (hC.move g 1 1) length⟩

/-- The public key does not change if the code is masked beforehand, and scrambled on the second block. -/
theorem makeKey_move (seed : List Bool) (C₀ : Padded) (g g' : Mask n) (b : Isometries Block) :
    (makeKey seed (move g' id b C₀) g).map (·.pk) = (makeKey seed C₀ (g * g')).map (·.pk) := by
  have spec (C g) (pk) : (makeKey seed C g).map (·.pk) = some pk ↔
      pk.Valid ∧ pk.seed = seed ∧ ∃ a : Isometries Block, graph pk.T pk.t = move g id a C := by
    rw [Option.map_eq_some_iff]
    refine ⟨?_, fun ⟨valid, same, a, eq⟩ => ⟨⟨pk, a.linear⟩,
      makeKey_eq_some.2 ⟨⟨⟨valid, a.form_map⟩, eq.trans (move_eq_scramble g a.linear C)⟩, same⟩, rfl⟩⟩
    rintro ⟨sk, h, rfl⟩
    obtain ⟨valid, same, eq⟩ := makeKey_spec h
    exact ⟨valid.pk, same, valid.toIsometry, eq⟩
  have both (a : Isometries Block) : move g id a (move g' id b C₀) = move (g * g') id ⇑(a * b) C₀ :=
    move_move g g' 1 a 1 b C₀
  refine Option.ext fun pk => ?_
  rw [spec, spec, (mul_right_surjective b).exists (p := fun a : Isometries Block => _ = move (g * g') id a C₀)]
  simp only [both]

end EKEM

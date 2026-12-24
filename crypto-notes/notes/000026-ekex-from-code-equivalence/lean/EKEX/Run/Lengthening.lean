import EKEX.Run.Lifts
import EKEX.Geometry.Frames

/-! # The moves keep a code uniform, and can be run backwards -/

noncomputable section
namespace EKEX.Run
open Matrix
variable {p : ℕ} [Modulus p] {I J : Type} [Coordinates I] [Coordinates J] {e h : ℕ} {x : ℤ} {C : Code p I}
  {b : Fin e → I → ZMod p}

/-- What lengthening by the frame `b` does to an opening. -/
def extend (b : Fin e → I → ZMod p) : (I → ZMod p) →ₗ[ZMod p] Fin e ⊕ I → ZMod p where
  toFun z := Sum.elim (fun i => -b i ⬝ᵥ z) z
  map_add' _ _ := by ext (_ | _); exacts [dotProduct_add _ _ _, rfl]
  map_smul' c z := by ext (i | _); exacts [dotProduct_smul c (-b i) z, rfl]

/-- The code lengthened by the frame `b`, seen as the result of a move. -/
def lengthen (C : Code p I) (b : Fin e → I → ZMod p) : Code p (Fin e ⊕ I) := push (extend b) C

theorem mem_lengthen {c : Fin e ⊕ I → ZMod p} : c ∈ lengthen C b ↔ c ∘ Sum.inr - ∑ i, c (.inl i) • b i ∈ C :=
  mem_push fun z => by
    refine (Fintype.sum_sum_type _).trans ?_
    rw [dotProduct_sub, dotProduct_sum, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    exact congrArg₂ _ (Finset.sum_congr rfl fun i _ => by simp [extend, dotProduct_comm z, mul_comm]) rfl

/-- The code shortened at the coordinates `J`. -/
def shorten (L : Code p (J ⊕ I)) : Code p I := (L.dual.restrict Sum.inr).dual

theorem mem_shorten {L : Code p (J ⊕ I)} {c : I → ZMod p} : c ∈ shorten L ↔ Sum.elim (0 : J → ZMod p) c ∈ L := by
  rw [shorten, mem_dual_restrict, LinearCode.dual_dual]

@[simp] theorem shorten_lengthen : shorten (lengthen C b) = C := by ext c; simp [mem_shorten, mem_lengthen]

theorem frame_reduced (mem : b ∈ (randomFrame C e).support) (i j) (pivot : echelon C j j ≠ 0) : b i j = 0 := by
  by_cases some : ∃ b : Fin e → _, IsFrame C b
  · exact (representative_eq_iff.1 (((mem_support_uniformOn some).1 mem).reduced i)).2 j pivot
  · rw [randomFrame, uniformOn_of_not some, Law.support_pure, Finset.mem_singleton] at mem
    rw [mem]; rfl

theorem close_lengthen_hull (large : 300 ≤ h) (le : 2 * h + e ≤ Fintype.card I) (long : 1000 ≤ Fintype.card I) :
    Close (slip / 2 ^ 20) ((randomCode p I h).bind fun C => (randomFrame C e).map (lengthen C)) (randomCode p _ (h + e)) := by
  have same (C : Code p I) : lengthen (e := e) C = Geometry.lengthen C :=
    funext fun b => Submodule.ext fun c => mem_lengthen.trans Geometry.mem_lengthen.symm
  simp only [same]
  exact (Geometry.close_lengthen le (by omega)).mono (by norm_num [Geometry.tiny, Geometry.negligible, slip])

theorem slip_div_le : slip / 2 ^ 20 ≤ slip := div_le_self slip_pos.le (by norm_num)

/-- With no new coordinates there is nothing to do. -/
theorem close_of_isEmpty [IsEmpty J] {K : Code p I → Law (Code p (J ⊕ I))}
    (same : ∀ C, ∀ Y ∈ (K C).support, ∀ c, c ∈ Y ↔ c ∘ Sum.inr ∈ C) : Close slip ((codeLaw p I x).bind K) (codeLaw p _ x) := by
  refine .of_eq (Eq.trans (Law.bind_congr _ fun C => ?_) (codeLaw_restrict (Equiv.emptySum J I))) slip_pos.le
  refine (Law.map_id _).symm.trans ((Law.map_congr_support _ fun Y hY => ?_).trans (Law.map_const ..))
  ext c
  rw [same C Y hY, mem_restrict_equiv]; rfl

theorem close_lengthen (card : 2 * h + x.natAbs = Fintype.card I) (large : 600 ≤ h) (low : e = 0 ∨ x + e ≤ 0) :
    Close slip ((codeLaw p I x).bind fun C => (randomFrame C e).map (lengthen C)) (codeLaw p _ (x + e)) := by
  rcases low with rfl | low
  · rw [Nat.cast_zero, add_zero]
    refine close_of_isEmpty fun C Y hY c => ?_
    obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 hY
    simp [mem_lengthen]
  rw [codeLaw_of_nonpos (h := h) (by omega) (by omega), codeLaw_of_nonpos (h := h + e) (by simp; omega) low]
  exact (close_lengthen_hull (by omega) (by omega) (by omega)).mono slip_div_le

/-- A uniform code that gives `C` when it is punctured at `e` coordinates. -/
def unpuncture (e : ℕ) (C : Code p I) : Law (Code p (Fin e ⊕ I)) := (randomFrame C.dual e).map fun b => (lengthen C.dual b).dual

theorem restrict_unpuncture {Y} (mem : Y ∈ (unpuncture e C).support) : Y.restrict Sum.inr = C := by
  obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 mem
  exact LinearCode.dual_injective shorten_lengthen

theorem close_unpuncture (card : 2 * h + (x + e).natAbs = Fintype.card I) (large : 600 ≤ h) (high : e = 0 ∨ 0 ≤ x) :
    Close slip ((codeLaw p I (x + e)).bind (unpuncture e)) (codeLaw p _ x) := by
  rcases high with rfl | high
  · rw [Nat.cast_zero, add_zero]
    refine close_of_isEmpty fun C Y hY c => ?_
    rw [← restrict_unpuncture hY, LinearCode.mem_restrict]
    exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨d, h, e⟩ => (funext (Sum.rec isEmptyElim (congrFun e)) : d = c) ▸ h⟩
  rw [codeLaw_of_nonneg (h := h) (by omega) (by omega), codeLaw_of_nonneg (h := h + e) (by simp; omega) high]
  simpa only [Law.map_bind, unpuncture, LinearCode.dual_dual, Law.bind_map, Law.map_map] using
    ((close_lengthen_hull (p := p) (I := I) (h := h) (e := e) (by omega) (by omega) (by omega)).mono slip_div_le).map LinearCode.dual

/-- A uniform code that gives `C` when it is reduced at `g` pairs. -/
def unreduce (g : ℕ) (C : Code p I) : Law (Code p ((Fin g × Bool) ⊕ I)) := law fun ω => lift C (shearFor C ω)

theorem close_unreduce_code {g : ℕ} (card : 2 * h + x.natAbs = Fintype.card I) (large : 600 ≤ h) (low : g = 0 ∨ x ≤ 0) :
    Close slip ((codeLaw p I x).bind (unreduce g)) (codeLaw p _ x) := by
  rcases low with rfl | low
  · refine close_of_isEmpty fun C Y hY c => ?_
    obtain ⟨ω, rfl⟩ := mem_support_law.1 hY
    have same (a) : vec (c ∘ Sum.inr) a 0 = c := funext (Sum.rec isEmptyElim fun _ => rfl)
    conv_rhs => rw [← reduce_lift (Z := C) (t := shearFor C ω), mem_reduce]
    simp only [same, exists_const]
  rw [codeLaw_of_nonpos (h := h) (by omega) low, codeLaw_of_nonpos (h := h + g) (by simp; omega) low]
  exact close_unreduce (by omega) (by omega) (by omega)

end EKEX.Run

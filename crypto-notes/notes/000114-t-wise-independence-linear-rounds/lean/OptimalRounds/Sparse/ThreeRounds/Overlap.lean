import AESIndependence.Blocks.Even
import AESIndependence.Blocks.GeneratingAlternating
import AESIndependence.Blocks.GeneratingLinear
import AESIndependence.Blocks.TwoShears
import OptimalRounds.General.Products
import OptimalRounds.Sparse.Round
import OptimalRounds.Sparse.ThreeRounds.SetsOfWords

/-!
# Overlapping sets (Lemmas 11.4 and 11.5)

If two sets of words have a large overlap, then mixing one and then the other is nearly the same as mixing their union.
We cut the union into a cycle of four large blocks, so that any two consecutive ones lie in one of the sets. The groups
that add a function of one block to the one before it have small cosines, and together they generate all even
permutations.

The paper uses one BCH transvection group and three affine ones. Here all four are BCH groups, which makes the cycle
symmetric.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset AESIndependence

variable {Pos X Y : Type} [Fintype Pos] [DecidableEq Pos] [AddCommGroup X] [AddCommGroup Y] {b h : ℕ}
  {K K' I I' : Finset Pos}

theorem card_word : Fintype.card (Word b) = 2 ^ b := by simp

theorem five_le_card_word (hb : 3 ≤ b) : 5 ≤ Fintype.card (Word b) :=
  card_word ▸ le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hb)

/-- A permutation that leaves a word of `I` unused is an even permutation of the values on `I`. -/
theorem supportedOn_le_altOn (hb : 0 < b) (proper : K ⊂ I) : supportedOn (Word b) K ≤ altOn (Word b) I := by
  obtain ⟨ι, _, _, e, K, I, cover, rfl, rfl⟩ := exists_cover K I
  rw [map_ssubset_map] at proper
  obtain ⟨i, -, unused⟩ := exists_of_ssubset proper
  rw [← map_supportedOn, ← map_altOn, ← union_eq_right.2 proper.subset, cover, altOn_univ]
  refine Subgroup.map_mono fun g hg => ?_
  have key : addKey (Pi.single i 1) ∈ supportedOn (Word b) {i} := addKey_mem_supportedOn.2 (by simp +contextual)
  exact even_of_unused_bit (φ := ⟨⟨fun v => v i ⟨0, hb⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    (w := Pi.single i 1) (by simp)
    (fun v => congrFun (writes_only hg v unused) _)
    (Equiv.congr_fun (commute_of_disjoint (disjoint_singleton_right.2 unused) hg key))

/-! ## A set of words as a block -/

/-- The block `x` consists of the words in `K`. -/
def Occupies (x : Block (State Pos b) X) (K : Finset Pos) : Prop := ∀ v, x.incl (x.proj v) = K.piecewise v 0

section
omit [Fintype Pos]
variable {x : Block (State Pos b) X}

theorem Occupies.incl_outside (hx : Occupies x K) (value : X) {i : Pos} (hi : i ∉ K) : x.incl value i = 0 := by
  simpa [hi] using congrFun (hx (x.incl value)) i

theorem Occupies.proj_congr (hx : Occupies x K) {v v' : State Pos b} (agree : ∀ i ∈ K, v i = v' i) :
    x.proj v = x.proj v' :=
  x.incl_injective (by rw [hx, hx, K.piecewise_congr agree fun _ _ => rfl])

theorem Occupies.disjoint {y : Block (State Pos b) Y} (hx : Occupies x K) (hy : Occupies y K') (apart : Disjoint K K') :
    x.Disjoint y :=
  ⟨fun _ => (hx.proj_congr fun _ hi => hy.incl_outside _ (disjoint_left.1 apart hi)).trans (map_zero x.proj),
    fun _ => (hy.proj_congr fun _ hi => hx.incl_outside _ (disjoint_right.1 apart hi)).trans (map_zero y.proj)⟩

theorem Occupies.cubicShears_le {F : Type} [Field F] {y : Block (State Pos b) F} (hx : Occupies x K)
    (hy : Occupies y K') : cubicShears x y ≤ supportedOn (Word b) (K ∪ K') := fun g ⟨f, ⟨_, _, _, hf⟩, _, hg⟩ =>
  mem_supportedOn (fun v i hi => by rw [hg, Pi.add_apply, hx.incl_outside _ (mt (mem_union_left _) hi), add_zero])
    fun v v' agree i hi => by
      simp only [hg, hf, Pi.add_apply, agree i hi, hy.proj_congr fun j hj => agree j (mem_union_right _ hj)]

end

omit [Fintype Pos] in
/-- The joint value of some words can be read as an element of a field. -/
theorem exists_field_block (hb : 0 < b) (pos : 0 < h) (large : h ≤ #K) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (x : Block (State Pos b) F), Occupies x K ∧ 2 ^ h ≤ Fintype.card F := by
  have size : 2 ^ h ≤ Fintype.card (K → Word b) := by
    rw [Fintype.card_fun, card_word, Fintype.card_coe, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (large.trans (Nat.le_mul_of_pos_left _ hb))
  have : Nontrivial (K → Word b) := Fintype.one_lt_card_iff_nontrivial.1 ((Nat.one_lt_two_pow pos.ne').trans_le size)
  obtain ⟨F, _, _, ⟨e⟩⟩ := Binary.exists_field (V := K → Word b)
  let x : Block (State Pos b) (K → Word b) :=
    { incl := .mk' (fun value i => if hi : i ∈ K then value ⟨i, hi⟩ else 0) fun _ _ => funext fun i => by
        by_cases hi : i ∈ K <;> simp [hi]
      proj := .mk' (fun v i => v i) fun _ _ => rfl
      proj_incl value := funext fun i => dite_eq_left i.2 }
  refine ⟨F, inferInstance, inferInstance, x.comp (.ofEquiv e), fun v => ?_,
    size.trans_eq (Fintype.card_congr e.toEquiv)⟩
  simp only [Block.comp_incl, Block.comp_proj, Block.ofEquiv_incl, Block.ofEquiv_proj, e.symm_apply_apply]
  rfl

/-! ## A cycle of four blocks -/

section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {F : Fin 4 → Type}
  [∀ k, Field (F k)] [∀ k, Fintype (F k)] (x : ∀ k, Block V (F k)) (apart : ∀ k l, k ≠ l → (x k).Disjoint (x l))

/-- The group `V_k ⇐ V_(k+1)`. -/
abbrev cycleGroup (k : Fin 4) : Subgroup (Perm V) := cubicShears (x k) (x (k + 1))

include apart

/-- Opposite groups commute, and consecutive ones have a small cosine. -/
theorem cycle_cosines (large : ∀ k, 2 ^ h ≤ Fintype.card (F k)) (k l : Fin 4) :
    CosLE (cycleGroup x k ⊔ cycleGroup x l) (cycleGroup x k) (cycleGroup x l) (2 * (√2)⁻¹ ^ h) := by
  have next (k : Fin 4) :
      CosLE (cycleGroup x k ⊔ cycleGroup x (k + 1)) (cycleGroup x k) (cycleGroup x (k + 1)) (2 * (√2)⁻¹ ^ h) := by
    refine (cosLE_cubicShears_shears (apart k (k + 1) (by omega))
      (fun g hg => ⟨(apart _ _ (by omega)).ignores_cubic g hg, (apart _ _ (by omega)).ignores_cubic g hg⟩)
      fun c g ⟨B, A, d, hg⟩ => ⟨(AddMonoidHom.mulLeft c).comp B, (AddMonoidHom.mulLeft c).comp A, c * d,
        by simp [hg, mul_add]⟩).mono (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [mul_pow, pow_right_comm, inv_pow, Real.sq_sqrt zero_le_two, inv_pow, ← div_eq_mul_inv]
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (by exact_mod_cast large _)
  obtain rfl | rfl | rfl | rfl : l = k ∨ l = k + 1 ∨ k = l + 1 ∨ l = k + 2 := by omega
  · exact (CosLE.of_normalizes Subgroup.le_normalizer).mono (by positivity)
  · exact next k
  · exact (next l).swap
  · exact (CosLE.of_commute (commute_shears (apart _ _ (by omega)).ignores_cubic
      (apart _ _ (by omega)).ignores_cubic)).mono (by positivity)

/-- The four groups generate all even permutations. -/
theorem cycle_generates (cover : ∀ v, ∑ k, (x k).part v = v) (large : ∀ k, 16 ≤ Fintype.card (F k)) :
    alternatingGroup V ≤ ⨆ k, cycleGroup x k := by
  have affine (k) := (affineShears_le_cubicShears _ _).trans (le_iSup (cycleGroup x) k)
  let Path := Relation.TransGen fun k l => Feeds (⨆ k, cycleGroup x k) (x k).part (x l).part
  have step (k) : Path k (k + 1) :=
    .single (feeds_of_le (apart _ _ (by omega)) ((linearShears_le_affineShears _ _).trans (affine k)))
  have linear : linearGroup V ≤ ⨆ k, cycleGroup x k := by
    refine linearGroup_le (e := fun k => (x k).part)
      ⟨cover, fun k l ne v => by simp [(apart k l ne).left], fun k => ⟨(x k).incl 1, by simp⟩⟩ fun k l => ?_
    have around : ∀ k l : Fin 4, l = k + 1 ∨ l = k + 1 + 1 ∨ l = k + 1 + 1 + 1 ∨ l = k + 1 + 1 + 1 + 1 := by decide
    obtain rfl | rfl | rfl | rfl := around k l
    exacts [step _, (step _).trans (step _), ((step _).trans (step _)).trans (step _),
      (((step _).trans (step _)).trans (step _)).trans (step _)]
  exact alternatingGroup_le ((large 0).trans (Fintype.card_le_of_injective _ (x 0).incl_injective))
    (le_trans (by norm_num) (large _))
    (affineGroup_le linear (u := (x 0).incl 1) (by simp) (affine 0 (addKey_mem_affineShears _ 1)))
    (apart 0 (0 + 1) (by decide)) (le_iSup (cycleGroup x) 0)

end

/-- **Lemma 11.4.** Let the words be cut into four parts of at least `h` words each. The groups that leave out part 2
and part 0 have an exponentially small cosine. -/
theorem cosLE_four_parts (hb : 0 < b) (hh : 4 ≤ h) (part : Pos → Fin 4) (large : ∀ k, h ≤ #{i | part i = k}) :
    CosLE (altOn (Word b) univ) (altOn (Word b) {i | part i ≠ 2}) (altOn (Word b) {i | part i ≠ 0})
      (64 * (√2)⁻¹ ^ h) := by
  choose F _ _ x occupies size using fun k => exists_field_block hb (by omega) (large k)
  have apart (k l) (ne : k ≠ l) : (x k).Disjoint (x l) :=
    (occupies k).disjoint (occupies l) (disjoint_filter.2 fun _ _ h => h ▸ ne)
  have inside (k out spare : Fin 4) (hk : k ≠ out ∧ k + 1 ≠ out ∧ spare ≠ out ∧ spare ≠ k ∧ spare ≠ k + 1) :
      cycleGroup x k ≤ altOn (Word b) {i | part i ≠ out} := by
    obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_le (by omega) (large spare))
    refine ((occupies k).cubicShears_le (occupies _)).trans
      (supportedOn_le_altOn hb ((ssubset_iff_of_subset fun j => ?_).2 ⟨i, ?_⟩))
    all_goals simp only [mem_union, mem_filter, mem_univ, true_and] at hi ⊢; omega
  refine (cosLE_of_family (by positivity) (cycle_cosines x apart size) (fun k => ?_) (altOn_mono (subset_univ _))
    (altOn_mono (subset_univ _)) (altOn_univ.trans_le (cycle_generates x apart (fun v => ?_) fun k => ?_))).mono
    (le_of_eq (by rw [Fintype.card_fin]; ring))
  · fin_cases k
    exacts [.inl (inside 0 2 3 (by decide)), .inr (inside 1 0 3 (by decide)), .inr (inside 2 0 1 (by decide)),
      .inl (inside 3 2 1 (by decide))]
  · exact funext fun i => by simp [occupies _ v, Finset.piecewise]
  · exact (Nat.pow_le_pow_right two_pos hh).trans (size k)

/-- **Lemma 11.5.** The cosine of two alternating groups is exponentially small in their overlap. -/
theorem cosLE_altOn (hb : 0 < b) (hh : 4 ≤ h) (overlap : 4 * h ≤ #(I ∩ I')) :
    CosLE (altOn (Word b) (I ∪ I')) (altOn (Word b) I) (altOn (Word b) I') (64 * (√2)⁻¹ ^ h) := by
  obtain ⟨ι, _, _, e, I, I', cover, rfl, rfl⟩ := exists_cover I I'
  rw [← map_inter, card_map] at overlap
  rw [← map_union, ← map_altOn, ← map_altOn, ← map_altOn, cover]
  -- Each part receives `h` words of the overlap. The other words of `I` go to part 0, and the rest to part 2.
  obtain ⟨share⟩ : Nonempty (Fin 4 × Fin h ↪ (I ∩ I' : Finset ι)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe])
  have inj : Function.Injective fun p => (share p).1 := Subtype.val_injective.comp share.injective
  let part := Function.extend (fun p => (share p).1) Prod.fst fun i => if i ∈ I then 0 else 2
  have outside {i} (hi : i ∉ I ∩ I') : part i = if i ∈ I then 0 else 2 :=
    Function.extend_apply' _ _ i fun ⟨p, hp⟩ => hi (hp ▸ (share p).2)
  have large (k) : h ≤ #{i | part i = k} := by
    simpa using card_le_card_of_injOn (s := univ) (t := ({i | part i = k} : Finset ι)) (fun j => (share (k, j)).1)
      (fun j _ => mem_filter.2 ⟨mem_univ _, inj.extend_apply _ _ (k, j)⟩) fun _ _ _ _ eq => congrArg Prod.snd (inj eq)
  refine ((cosLE_four_parts hb hh part large).enlarge (altOn_mono fun i hi => ?_) (altOn_mono fun i hi => ?_)
    (altOn_mono (subset_univ I)) (altOn_mono (subset_univ I'))).map _
  · by_contra no
    simp [outside (i := i) (by simp [no]), no] at hi
  · by_contra no
    simp [outside (i := i) (by simp [no]), (mem_union.1 (cover ▸ mem_univ i)).resolve_right no] at hi

/-- Mixing `I'` and then `I` is nearly the same as mixing their union. -/
theorem overlapping_sets {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hb : 0 < b) (hh : 4 ≤ h)
    (overlap : 4 * h ≤ #(I ∩ I')) (ρ : OrthRep (Perm (State Pos b)) E) {v : E} (mixed : ρ.Fixed (altOn (Word b) I') v) :
    ‖ρ.avg (altOn (Word b) I) v - ρ.avg (altOn (Word b) (I ∪ I')) v‖ ≤ 64 * (√2)⁻¹ ^ h * ‖v‖ := by
  have cos := cosLE_altOn hb hh overlap
  rw [← ρ.avg_avg_of_le cos.left_le, ← map_sub]
  exact (cos.symm.norm_avg_le ρ (mixed.sub_avg cos.right_le) (ρ.avg_sub_avg _ v)).trans
    (mul_le_mul_of_nonneg_left ((ρ.isProjection _).compl.norm_le v) cos.nonneg)

end OptimalRounds.Sparse

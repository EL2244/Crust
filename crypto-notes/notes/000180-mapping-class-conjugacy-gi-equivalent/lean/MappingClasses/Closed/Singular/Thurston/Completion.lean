import MappingClasses.Closed.Singular.Thurston.Limits
import MappingClasses.Closed.Singular.Tiling

/-!
# Completing the circle

A circle without jumps lies densely in a compact one, which consists of its Dedekind cuts. Maps that keep the cyclic
order extend to the compact circle, and tilings carry over to it.
-/

noncomputable section

namespace MappingClasses.Singular

open Equiv Filter

variable {α β : Type} [LinearOrder α] [LinearOrder β] {ι : α → β} {φ ψ : Perm α} {φ' ψ' : Perm β}

/-- `ι` embeds one circle densely in another. -/
structure IsDense (ι : α → β) : Prop where
  injective : Function.Injective ι
  preservesOrder : PreservesOrder ι
  dense : ∀ {x y}, x ≠ y → ∃ z, Ccw x (ι z) y

open DedekindCut in
/-- A dense order without a last point lies densely in a compact circle. -/
theorem exists_completion [Nonempty α] [DenselyOrdered α] [NoMaxOrder α] :
    ∃ (β : Type) (_ : LinearOrder β) (_ : CompactCircle β) (ι : α → β), IsDense ι := by
  -- The two ends of the line are one point of the circle, so we leave out the last cut.
  let β := {c : DedekindCut α // c < ⊤}
  let ι (x : α) : β := ⟨.principal x, (exists_gt x).elim fun _ lt => (principal_lt_principal.2 lt).lt_top⟩
  have mono : StrictMono ι := fun _ _ => principal_lt_principal.2
  have between {c d : DedekindCut α} (lt : c < d) : ∃ x, c < ι x ∧ ι x < d :=
    let ⟨_, ce, ed⟩ := exists_between lt
    (lt_iff_exists.1 ce).imp fun _ h => ⟨h.1, h.2.trans_lt ed⟩
  have isDense : IsDense ι := ⟨mono.injective, fun _ _ _ h => by simpa only [ccw_def, mono.lt_iff_lt] using h,
    fun {c d} ne => ne.lt_or_gt.elim (fun lt => (between lt).imp fun _ => .inl)
      fun lt => (between c.2).imp fun _ h => .inr (.inr ⟨lt, h.1⟩)⟩
  let bottom : β := ⟨⊥, bot_le.trans_lt (ι (Classical.arbitrary α)).2⟩
  have : Nontrivial β := (between bottom.2).elim fun x h => nontrivial_of_lt bottom (ι x) h.1
  refine ⟨β, _, ⟨fun ne => (isDense.dense ne).elim fun _ h => ⟨_, h⟩, fun F _ => ?_⟩, ι, isDense⟩
  obtain unbounded | bounded := eq_top_or_lt_top (liminf Subtype.val F)
  · -- The net runs to the end of the line, which is also its beginning.
    refine ⟨bottom, fun a b around => Eventually.frequently ?_⟩
    have least : bottom ≤ a := bot_le (a := a.1)
    filter_upwards [eventually_lt_of_lt_liminf (a.2.trans_eq unbounded.symm)] with c (lt : a < c)
    by_picture [around, least, lt]
  · -- Otherwise its lower limit is a cluster point.
    let low : β := ⟨_, bounded⟩
    refine ⟨low, fun a b around => ?_⟩
    have from_below : ∀ᶠ c in F, a < low → a < c :=
      eventually_imp_distrib_left.2 fun lt => eventually_lt_of_lt_liminf (u := Subtype.val) lt
    have from_above : ∃ᶠ c in F, low < b → c < b :=
      frequently_imp_distrib_left.2 fun lt => frequently_lt_of_liminf_lt (u := Subtype.val) (h := lt)
    exact (from_above.and_eventually from_below).mono fun c hc => by by_picture [around, hc]

/-! ## Extending maps -/

/-- `φ'` is the extension of `φ` to the larger circle. -/
structure Extends (ι : α → β) (φ : Perm α) (φ' : Perm β) : Prop where
  preservesOrder : PreservesOrder φ'
  apply : ∀ x, φ' (ι x) = ι (φ x)

section
omit [LinearOrder α]

theorem Extends.one : Extends ι 1 1 := ⟨.one, fun _ => rfl⟩

theorem Extends.mul (h : Extends ι φ φ') (h' : Extends ι ψ ψ') : Extends ι (φ * ψ) (φ' * ψ') :=
  ⟨h.1.mul h'.1, fun x => by simp [h.2, h'.2]⟩

theorem Extends.inv (h : Extends ι φ φ') : Extends ι φ⁻¹ φ'⁻¹ := ⟨h.1.inv, fun x => φ'.injective (by simp [h.2])⟩

theorem Extends.pow (h : Extends ι φ φ') : ∀ n : ℕ, Extends ι (φ ^ n) (φ' ^ n)
  | 0 => .one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h

/-- The extensions of the members of a group. -/
def extensions (ι : α → β) (G : Subgroup (Perm α)) : Subgroup (Perm β) where
  carrier := {γ' | ∃ γ ∈ G, Extends ι γ γ'}
  one_mem' := ⟨1, G.one_mem, .one⟩
  mul_mem' := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, G.mul_mem m m', h.mul h'⟩
  inv_mem' := fun ⟨_, m, h⟩ => ⟨_, G.inv_mem m, h.inv⟩

end

namespace IsDense

variable (d : IsDense ι)
include d

theorem exists_around {a x b : β} (h : Ccw a x b) : ∃ p q, Ccw a (ι p) x ∧ Ccw x (ι q) b ∧ Ccw (ι p) x (ι q) := by
  obtain ⟨p, hp⟩ := d.dense h.ne₁₂
  obtain ⟨q, hq⟩ := d.dense h.ne₂₃
  exact ⟨p, q, hp, hq, by by_picture [h, hp, hq]⟩

/-- A point is determined by the arcs around it. -/
theorem eq_of_ccw {x y : β} (h : ∀ p q, Ccw (ι p) x (ι q) → Ccw (ι p) y (ι q)) : x = y := by
  by_contra ne
  obtain ⟨p, hp⟩ := d.dense (Ne.symm ne)
  obtain ⟨q, hq⟩ := d.dense ne
  by_picture [hp, hq, h p q]

/-- A map and its extension determine each other. -/
theorem eq_iff (h : Extends ι φ φ') (h' : Extends ι ψ ψ') : φ' = ψ' ↔ φ = ψ := by
  constructor <;> rintro rfl <;> ext x
  · exact d.injective (by rw [← h.2, h'.2])
  · refine d.eq_of_ccw fun p q c => ?_
    obtain ⟨p, rfl⟩ := φ.surjective p
    obtain ⟨q, rfl⟩ := φ.surjective q
    rw [← h.2, ← h.2, h.1.ccw_iff] at c
    simpa only [h'.2] using h'.1 c

/-- A map that keeps the cyclic order has an extension. -/
theorem exists_extends [CompactCircle β] (hφ : PreservesOrder φ) : ∃ φ', Extends ι φ φ' := by
  -- The image of `x` is a limit of the images of points that approach it.
  have image {φ : Perm α} (hφ : PreservesOrder φ) (x : β) :
      ∃ y, ∀ p q, Ccw (ι p) x (ι q) → Ccw (ι (φ p)) y (ι (φ q)) := by
    obtain ⟨a, b, around, -⟩ := exists_isolating x Set.finite_empty
    obtain ⟨F, _, near⟩ := exists_filter_of_total (S := {z | ι z ≠ x}) (fun z z' => ¬ Ccw x (ι z') (ι z))
      ((d.dense around.ne₁₂).imp fun _ h => h.ne₂₃) (fun _ _ _ _ => by by_picture [])
      fun _ _ z (hz : ι z ≠ x) _ _ => by by_picture [hz]
    obtain ⟨F', le, _, y, hy⟩ := exists_converges F fun z => ι (φ z)
    refine ⟨y, fun p q c => ?_⟩
    obtain ⟨p', q', hp, hq, c'⟩ := d.exists_around c
    have keeps {a b c : α} (h : Ccw (ι a) (ι b) (ι c)) := d.preservesOrder (hφ (d.preservesOrder.ccw_iff.1 h))
    have : ¬ Ccw (ι (φ q')) y (ι (φ p')) := converges_const.not_ccw hy converges_const <| Eventually.frequently <|
      le <| (near q' hq.ne₁₂.symm).mono fun z (hz : ι z ≠ x ∧ _) out => by
        by_picture [c', hz, d.preservesOrder (hφ.ccw_iff.1 (d.preservesOrder.ccw_iff.1 out))]
    obtain ⟨h₁, h₂⟩ : Ccw (ι p) (ι p') (ι q') ∧ Ccw (ι p) (ι q') (ι q) := by by_picture [c, hp, hq]
    by_picture [keeps h₁, keeps h₂, this]
  choose f hf using image hφ
  choose g hg using image hφ.inv
  refine ⟨⟨f, g, fun x => (d.eq_of_ccw fun p q c => by simpa using hg _ _ _ (hf x p q c)).symm,
    fun x => (d.eq_of_ccw fun p q c => by simpa using hf _ _ _ (hg x p q c)).symm⟩, fun x y z h => ?_,
    fun x => (d.eq_of_ccw fun p q c => ?_).symm⟩
  · obtain ⟨a, ha⟩ := d.dense h.ne₁₂
    obtain ⟨b, hb⟩ := d.dense h.ne₂₃
    obtain ⟨c, hc⟩ := d.dense h.ne₁₃.symm
    obtain ⟨abc, h₁, h₂, h₃⟩ : Ccw (ι a) (ι b) (ι c) ∧ Ccw (ι c) x (ι a) ∧ Ccw (ι a) y (ι b) ∧ Ccw (ι b) z (ι c) := by
      by_picture [h, ha, hb, hc]
    show Ccw (f x) (f y) (f z)
    by_picture [d.preservesOrder (hφ (d.preservesOrder.ccw_iff.1 abc)), hf _ _ _ h₁, hf _ _ _ h₂, hf _ _ _ h₃]
  · simpa using hf (ι x) (φ⁻¹ p) (φ⁻¹ q) (by simpa using d.preservesOrder (hφ.inv (d.preservesOrder.ccw_iff.1 c)))

end IsDense

/-! ## Extending tilings -/

/-- The same tiles, on the larger circle. -/
def imageTile (ι : α → β) (Tile : α → α → α → Prop) (x y z : β) : Prop :=
  ∃ a b c, Tile a b c ∧ ι a = x ∧ ι b = y ∧ ι c = z

/-- A tiling is also a tiling on the larger circle. -/
theorem IsTiling.image {G : Subgroup (Perm α)} {Tile : α → α → α → Prop} {K : ℕ} [CompactCircle β]
    (t : IsTiling G Tile K) (d : IsDense ι) : IsTiling (extensions ι G) (imageTile ι Tile) K where
  preservesOrder := fun _ ⟨_, _, h⟩ => h.1
  ccw := by rintro _ _ _ ⟨a, b, c, h, rfl, rfl, rfl⟩; exact d.preservesOrder (t.ccw h)
  rotate := by rintro _ _ _ ⟨a, b, c, h, rfl, rfl, rfl⟩; exact ⟨b, c, a, t.rotate h, rfl, rfl, rfl⟩
  not_linked := by
    rintro _ _ _ _ _ _ ⟨a, b, c, h, rfl, rfl, rfl⟩ ⟨a', b', c', h', rfl, rfl, rfl⟩
    exact mt d.preservesOrder.linked_iff.1 (t.not_linked h h')
  map := by
    rintro _ _ _ _ ⟨γ, hγ, e⟩ ⟨a, b, c, h, rfl, rfl, rfl⟩
    exact ⟨_, _, _, t.map hγ h, (e.2 a).symm, (e.2 b).symm, (e.2 c).symm⟩
  free := by
    rintro _ _ _ _ ⟨γ, hγ, e⟩ ⟨a, b, c, h, rfl, rfl, rfl⟩ ha hb
    rw [e.2] at ha hb
    exact (d.eq_iff e .one).2 (t.free hγ h (d.injective ha) (d.injective hb))
  few := by
    obtain ⟨F, few, all⟩ := t.few
    refine ⟨F.image fun r => (ι r.1, ι r.2.1, ι r.2.2), Finset.card_image_le.trans few, ?_⟩
    rintro _ _ _ ⟨a, b, c, h, rfl, rfl, rfl⟩
    obtain ⟨γ, hγ, mem⟩ := all a b c h
    obtain ⟨γ', e⟩ := d.exists_extends (t.preservesOrder γ hγ)
    exact ⟨γ', ⟨γ, hγ, e⟩, Finset.mem_image.2 ⟨_, mem, by simp only [e.2]⟩⟩
  dense ne := by
    obtain ⟨p, hp⟩ := d.dense ne
    obtain ⟨q, hq⟩ := d.dense hp.ne₂₃
    obtain ⟨z, ⟨b, c, h⟩, hz⟩ := t.dense (mt (congrArg ι) hq.ne₁₂)
    exact ⟨ι z, ⟨_, _, z, b, c, h, rfl, rfl, rfl⟩, by by_picture [hp, hq, d.preservesOrder hz]⟩
  exists_tile {A B C} ccw cover hA hB hC := by
    have ample {A B C : Set β} (ccw : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, Ccw a b c) (cover : ∀ z, z ∈ A ∨ z ∈ B ∨ z ∈ C)
        (hA : Ample (imageTile ι Tile) A) (hB : Ample (imageTile ι Tile) B) (hC : Ample (imageTile ι Tile) C) :
        Ample Tile (ι ⁻¹' A) := by
      obtain ⟨_, ha, _, _, a, _, _, tile, rfl, -⟩ := hA.corner
      obtain ⟨_, hb, _, _, b, _, _, -, rfl, -⟩ := hB.corner
      obtain ⟨c, hc, -⟩ := hC.corner
      refine ⟨⟨a, ha, _, _, tile⟩, fun z hz ⟨_, _, tile⟩ => ?_⟩
      obtain ⟨z', hz', o, ho, later⟩ := hA.later _ hz ⟨_, _, _, _, _, tile, rfl, rfl, rfl⟩
      have seen {o : β} (ho : o ∉ A) : Ccw o (ι z) z' ↔ Ccw (ι b) (ι z) z' := by
        obtain h | h := (cover o).resolve_left ho
        · by_picture [ccw _ hz _ hb _ hc, ccw _ hz' _ hb _ hc, ccw _ hz _ h _ hc, ccw _ hz' _ h _ hc]
        · by_picture [ccw _ hz _ hb _ h, ccw _ hz' _ hb _ h]
      obtain ⟨p, hp⟩ := d.dense later.ne₂₃
      rw [seen ho] at later
      exact ⟨p, by_contra fun out => by by_picture [hp, (seen out).2 later], b, fun h => (ccw _ h _ hb _ hc).ne₁₂ rfl,
        d.preservesOrder.ccw_iff.1 (by by_picture [later, hp])⟩
    obtain ⟨a, ha, b, hb, c, hc, h⟩ := t.exists_tile (A := ι ⁻¹' A) (B := ι ⁻¹' B) (C := ι ⁻¹' C)
      (fun a ha b hb c hc => d.preservesOrder.ccw_iff.1 (ccw _ ha _ hb _ hc)) (fun z => cover _)
      (ample ccw cover hA hB hC)
      (ample (fun b hb c hc a ha => (ccw a ha b hb c hc).rotate) (fun z => or_rotate.1 (cover z)) hB hC hA)
      (ample (fun c hc a ha b hb => (ccw a ha b hb c hc).rotate.rotate) (fun z => or_rotate.2 (cover z)) hC hA hB)
    exact ⟨_, ha, _, hb, _, hc, a, b, c, h, rfl, rfl, rfl⟩

end MappingClasses.Singular

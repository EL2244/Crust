import AnyHardCode.Advice.Derivation.Giant.Exceptions

/-! # Fixing the points one at a time

Symmetries that are `(t + 1)`-fold transitive are still `t`-fold transitive when they have to fix a point. So, as in Lemma 11.7,
we can fix one point after another for as long as there is room. A symmetry in a given coset comes along: at each stage, a
further symmetry corrects it at the new point. -/

noncomputable section
namespace AnyHardCode.Advice.Giant
open Complexity Equiv Finset PermGroups
open scoped Pointwise

variable (G : Giant) {F : Finset G.Ω} {p : G.Ω}

/-! ## One point -/

/-- Each coset of `𝓔` prescribes the images of `p` and of at most `t` other points. -/
def PrescribeAlso (p : G.Ω) (𝓔 : Finset (Set (Perm G.V))) : Prop :=
  ∀ E ∈ 𝓔, ∃ g W, #W ≤ G.degree ∧ G.agreeing g (insert p W) = E

/-- Their claims follow from the premises. -/
@[efficient] def withPoint (p : G.Ω) (𝓔 : Finset (Set (Perm G.V))) (large : G.room ≤ Fintype.card G.Ω)
    (form : G.PrescribeAlso p 𝓔) : G.transitive ⊢ claims G.x 𝓔 :=
  each fun E =>
    let found := search (fun s : G.perms × G.upTo G.degree => G.agreeing s.1.1 (insert p s.2.1) = E.1) <| by
      have := G.sizes
      obtain ⟨g, W, few, eq⟩ := form E.1 E.2
      obtain ⟨φ, listed, same⟩ := G.exists_mem_perms g (W := insert p W) (by grw [card_insert_le]; omega)
      exact ⟨(⟨φ, listed⟩, ⟨W, G.mem_upTo.2 (by omega)⟩), (G.agreeing_congr fun q mem => same q (.inl mem)).trans eq⟩
    (G.oneMore found.1.1.1 _ p large (G.mem_upTo.1 found.1.2.2).1).cast rfl (congrArg (claim G.x) found.2)

/-- Some symmetry is `y` times a mask that fixes the points of `F`. -/
@[efficient] def carried (y : Perm G.V) (F : Finset G.Ω) : Line F2 := claim G.x (y • G.agreeing 1 F)

/-- Wherever such a mask takes the point `p`, so does one of the premises, and their quotient fixes it. -/
@[efficient] def correct (y : Perm G.V) (p : G.Ω) : G.transitive ⋏ G.carried y ∅ ⊢ G.carried y {p} :=
  have one : #{p} ≤ G.degree ∧ #{p} ≤ G.room := by rw [card_singleton]; have := G.sizes; omega
  have inverses : (y • G.agreeing 1 ∅)⁻¹ ⊆ G.shifted y 1 ∅ :=
    Set.inv_subset_inv.2 (Set.smul_set_mono fun _ ⟨σ, mem, _⟩ => ⟨σ⁻¹, inv_mem mem, by simp⟩)
  derive premises & coset =>
    have inverse := Claim.widen G.x _ _ inverses ⟮Claim.invert G.x _ ⟮coset⟯⟯
    (G.extendShifted y {p} (empty_subset _) one.2 ⟮inverse⟯).cases fun φ moved =>
      Claim.divide G.x (G.shifted y φ.1 {p}) (G.agreeing φ.1 {p}) _ (fun l mem l' mem' => mem_smul_iff.2 <| by
        simpa [mul_assoc] using inv_mul_mem_agreeing (g'' := 1) (W'' := {p}) (by simp) (G.mem_shifted.1 mem) mem')
        ⟮moved, G.premise φ.1 {p} one.1 ⟮premises⟯⟯

/-! ## Many points -/

/-- The masks that fix the points of `F`, acting on the other points. -/
def restrict (F : Finset G.Ω) : Giant where
  V := G.V
  X := G.X
  Ω := {q // q ∉ F}
  scale := G.scale
  card_le := (Fintype.card_subtype_le _).trans G.card_le
  x := G.x
  graph := G.graph.comap (.prodMap (.id _) Perm.ofSubtype)

variable {G} in
theorem exists_ofSubtype_eq {g : Perm G.Ω} (fixes : ∀ q ∈ F, g q = q) : ∃ σ : Perm {q // q ∉ F}, Perm.ofSubtype σ = g :=
  Perm.mem_range_ofSubtype_iff.2 fun q moved mem => Perm.mem_support.1 moved (fixes q mem)

theorem agreeing_restrict (g : Perm {q // q ∉ F}) (W : Finset {q // q ∉ F}) :
    (G.restrict F).agreeing g W = G.agreeing (Perm.ofSubtype g) (F ∪ W.image Subtype.val) := by
  have fixes (σ : Perm {q // q ∉ F}) : ∀ q ∈ F, Perm.ofSubtype σ q = q := fun _ mem => σ.ofSubtype_apply_of_not_mem (· mem)
  have same (σ : Perm {q // q ∉ F}) :
      (∀ q ∈ F ∪ W.image Subtype.val, Perm.ofSubtype σ q = Perm.ofSubtype g q) ↔ ∀ q ∈ W, σ q = g q := by
    rw [forall_mem_union, and_iff_right (by simp +contextual [fixes])]
    simp only [forall_mem_image, Perm.ofSubtype_apply_coe, Subtype.ext_iff]
  refine Set.ext fun l => ⟨fun ⟨σ, mem, agrees⟩ => ⟨_, mem, (same σ).2 agrees⟩, fun ⟨σ, mem, agrees⟩ => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_ofSubtype_eq fun q mem => (agrees q (mem_union_left _ mem)).trans (fixes g q mem)
  exact ⟨σ, mem, (same σ).1 agrees⟩

efficient restrict by
  have agreeing : PTime (ext e fun a => Perm {q // q ∉ F a} × Finset {q // q ∉ F a}) fun p =>
      (G p.1).agreeing (Perm.ofSubtype p.2.1) (F p.1 ∪ p.2.2.image Subtype.val) := by by_parts
  exact ⟨hG.masks, hG.objects, show Listed e fun a => {q // q ∉ F a} by by_parts, hG.action, hG.scale, hG.object,
    agreeing.congr fun p => (G p.1).agreeing_restrict p.2.1 p.2.2⟩

/-- A premise over `F + p` is a premise over `F` with the image of `p` prescribed as well. -/
theorem prescribeAlso (new : p ∉ F) : (G.restrict F).PrescribeAlso ⟨p, new⟩ (G.restrict (insert p F)).injections := by
  intro E mem
  obtain ⟨g : Perm {q // q ∉ insert p F}, W : Finset {q // q ∉ insert p F}, few, rfl⟩ := (G.restrict _).mem_injections.1 mem
  obtain ⟨σ, same⟩ := exists_ofSubtype_eq (F := F) fun _ mem => g.ofSubtype_apply_of_not_mem (· (mem_insert_of_mem mem))
  let W' : Finset {q // q ∉ F} := W.image fun q => ⟨q.1, mt mem_insert_of_mem q.2⟩
  refine ⟨σ, W', card_image_le.trans few,
    (G.agreeing_restrict σ (insert ⟨p, new⟩ W')).trans (.trans ?_ (G.agreeing_restrict g W).symm)⟩
  rw [same, image_insert, image_image, union_insert, insert_union]
  rfl

theorem carried_restrict (y : Perm G.V) (W : Finset {q // q ∉ F}) (F' : Finset G.Ω) (union : F ∪ W.image Subtype.val = F') :
    (G.restrict F).carried y W = G.carried y F' :=
  congrArg (fun E : Set (Perm G.V) => claim G.x (y • E)) ((G.agreeing_restrict 1 W).trans (by rw [map_one, union]))

/-- The symmetries that fix the points of `F` are `t`-fold transitive, and the symmetry that comes along fixes them too. -/
@[efficient] abbrev stage (y : Perm G.V) (F : Finset G.Ω) : Line F2 := (G.restrict F).transitive ⋏ G.carried y F

/-- Fixing one more point. -/
@[efficient] def nextStage (y : Perm G.V) (F : Finset G.Ω) (p : G.Ω) (new : p ∉ F) (large : #F + G.room ≤ Fintype.card G.Ω) :
    G.stage y F ⊢ G.stage y (insert p F) :=
  have large : G.room ≤ Fintype.card {q // q ∉ F} := by rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  derive premises & coset =>
    have corrected := (G.restrict F).correct y ⟨p, new⟩ ⟮premises, coset.cast (G.carried_restrict y ∅ F (by simp)).symm⟯
    ((G.restrict F).withPoint ⟨p, new⟩ _ large (G.prescribeAlso new) ⟮premises⟯).cast rfl &
      corrected.cast (G.carried_restrict y {⟨p, new⟩} (insert p F) (by simp))

/-- Fixing all the points of `F`, from any claims that include the premises. -/
@[efficient] def fixAll (𝓔 : Finset (Set (Perm G.V))) (y : Perm G.V) (F : Finset G.Ω) (large : #F + G.room ≤ Fintype.card G.Ω)
    (included : ∀ g W, #W ≤ G.degree → G.agreeing g W ∈ 𝓔) : claims G.x 𝓔 ⋏ G.carried y ∅ ⊢ G.carried y F :=
  let start : claims G.x 𝓔 ⊢ (G.restrict ∅).transitive := .cast (source := rfl) (target := rfl) <|
    (G.restrict ∅).ofClaims 𝓔 fun g W few =>
      G.agreeing_restrict g W ▸ included _ _ (by rw [empty_union]; exact card_image_le.trans few)
  let stageAt (done : Finset G.Ω) := G.stage y (done ∩ F)
  let next (done : Finset G.Ω) (p : F) (new : p.1 ∉ done) : stageAt done ⊢ stageAt (insert p.1 done) :=
    (G.nextStage y (done ∩ F) p.1 (by simp [new]) (by grw [inter_subset_right, large])).cast rfl
      (congrArg (G.stage y) (insert_inter_of_mem p.2).symm)
  inAnd start (.refl _) ≫
  (Derivation.induct stageAt F next).cast (congrArg (G.stage y) (empty_inter F)) (congrArg (G.stage y) (inter_self F)) ≫ right

end AnyHardCode.Advice.Giant

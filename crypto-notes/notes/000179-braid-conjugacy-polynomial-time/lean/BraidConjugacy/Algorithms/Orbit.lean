import BraidConjugacy.Algorithms.Frames

/-!
# One curve and its image are enough

Apply the members of a tuple to some loops, again and again. The images form a net, and a new image matters only if it
cuts one of the holes of the net. That can happen at most `n` times, so a few short images already give the frame of the
whole orbit. This is the argument of the paper's Lemmas 14.3 and 17.1.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n i : ℕ} {fs fs' : List Word} {L L' : List LoopCode} {φ g : Braid} {x : F} {X : Set F} {c : LoopCode}

/-- The group that a tuple of words generates. -/
def generated (fs : List Word) : Subgroup Braid := Subgroup.closure {β | ∃ f ∈ fs, braid f = β}

open scoped Pointwise in
/-- All images of the loops `X` under the group `Γ`. -/
def orbitOf (Γ : Subgroup Braid) (X : Set F) : Set F := (Γ : Set Braid) • X

/-- The images of the loops under the members of the tuple. -/
def images (fs : List Word) (L : List LoopCode) : List LoopCode := fs.flatMap fun f => L.map (LoopCode.moved f)

/-- Add the first image that cuts a hole of the net. -/
def orbitStep (n : ℕ) (fs : List Word) (L : List LoopCode) : List LoopCode :=
  ((images fs L).find? fun c => (frameOf n L).2.card < (frameOf n (c :: L)).2.card).toList ++ L

theorem mem_images : c ∈ images fs L ↔ ∃ f ∈ fs, ∃ d ∈ L, d.moved f = c := by
  simp only [images, List.mem_flatMap, List.mem_map]

theorem of_mem_orbitStep (h : c ∈ orbitStep n fs L) : (∃ f ∈ fs, ∃ d ∈ L, d.moved f = c) ∨ c ∈ L :=
  (List.mem_append.1 h).imp_left fun h => mem_images.1 (List.mem_of_find?_eq_some (Option.mem_toList.1 h))

theorem orbitStep_short (n : ℕ) (fs : List Word) (L : List LoopCode) (i : ℕ) :
    ((orbitStep n fs)^[i] L).length ≤ L.length + i ∧
      ∀ c ∈ (orbitStep n fs)^[i] L, codeLength c ≤ codeLength L + i * codeLength fs := by
  induction i with
  | zero => exact ⟨le_rfl, fun c hc => by simpa [codeLength_eq] using size_enc_le_of_mem hc⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    generalize (orbitStep n fs)^[i] L = M at ih
    refine ⟨?_, fun c hc => ?_⟩
    · rw [orbitStep, List.length_append]
      exact (Nat.add_le_add Option.length_toList_le ih.1).trans_eq (by omega)
    rcases of_mem_orbitStep hc with ⟨f, hf, d, hd, rfl⟩ | hc
    · have h₁ := ih.2 d hd
      have h₂ := size_enc_le_of_mem hf
      have h₃ := size_enc_append f d.1
      rw [codeLength_pair] at h₁ ⊢
      simp only [LoopCode.moved, codeLength_eq] at h₁ ⊢
      omega
    · exact (ih.2 c hc).trans (by omega)

/-- Enough images of the loops `L` to form the net of their whole orbit. -/
def orbitNet (n : ℕ) (fs : List Word) (L : List LoopCode) : List LoopCode := (orbitStep n fs)^[n] L

@[polytime] theorem polyTime_orbitNet : PolyTime fun p : ℕ × List Word × List LoopCode => orbitNet p.1 p.2.1 p.2.2 :=
  polyTime_iterate_list (step := fun p : ℕ × List Word × List LoopCode => orbitStep p.1 p.2.1)
    (length := fun p => p.2.2.length + p.1) (size := fun p => codeLength p.2.2 + p.1 * codeLength p.2.1)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) fun p i le =>
      let ⟨len, size⟩ := orbitStep_short p.1 p.2.1 p.2.2 i
      ⟨len.trans (Nat.add_le_add_left le _),
        fun c hc => (size c hc).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩

/-- The frame of the net that the images of the loops `L` under products of the braids `fs` form. -/
def orbitFrame (n : ℕ) (fs : List Word) (L : List LoopCode) : Frame := frameOf n (orbitNet n fs L)

@[polytime] theorem polyTime_orbitFrame :
    PolyTime fun p : ℕ × List Word × List LoopCode => orbitFrame p.1 p.2.1 p.2.2 := by polytime

/-! ## The tuple permutes the holes of the net -/

/-- If a braid maps the tubes of a frame into tubes, then it permutes them. -/
theorem Frame.Valid.mem_preserving_of_conj {T : Frame} (hT : T.Valid n) (hg : g ∈ Br 0 n)
    (h : ∀ p ∈ T.inside n, g * p * g⁻¹ ∈ T.inside n) : g ∈ T.preserving n := by
  obtain ⟨w, hw, rfl⟩ := mem_Br_iff.1 hg
  have maps := Frame.mapsTubes_move hw T
  have eq : (T.move w).inside n = T.inside n := (hT.move hw).inside_eq_of_card_le hT
    (fun p hp => by simpa [mul_assoc] using h _ ((maps.inv.conj_mem p).2 hp)) le_rfl
  exact ⟨hg, fun p => by rw [← maps.conj_mem p, eq]⟩

/-- A braid permutes the holes of a net if the images of the loops cut none of them. -/
theorem mem_preserving_frameOf (h : ∀ c ∈ L, IsLoop n (loop c)) (hg : g ∈ Br 0 n)
    (fixed : ∀ p ∈ fixing n (loopsOf L), ∀ c ∈ L, p • g • loop c = g • loop c) : g ∈ (frameOf n L).preserving n := by
  refine inv_inv g ▸ inv_mem ((valid_frameOf h).mem_preserving_of_conj (inv_mem hg) fun p hp => ?_)
  rw [inside_frameOf h] at hp ⊢
  refine mem_fixing.2 ⟨mul_mem (mul_mem (inv_mem hg) hp.1) (inv_mem (inv_mem hg)), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  rw [inv_inv, mul_smul, mul_smul, fixed p hp c hc, inv_smul_smul]

theorem smul_eq_of_preserving (h : ∀ c ∈ L, IsLoop n (loop c)) (hg : g ∈ (frameOf n L).preserving n)
    (hφ : φ ∈ fixing n (loopsOf L)) (hx : x ∈ loopsOf L) : φ • g • x = g • x := by
  have := (hg.inv.conj_mem φ).2
  rw [inside_frameOf h] at this
  simpa only [mul_smul, inv_inv, inv_smul_eq_iff] using (mem_fixing.1 (this hφ)).2 x hx

section
variable (hf : ∀ f ∈ fs, OnStrands 0 n f) (h : ∀ c ∈ L, IsLoop n (loop c))

theorem iterate_orbitStep (i : ℕ) : L ⊆ (orbitStep n fs)^[i] L ∧
    ∀ c ∈ (orbitStep n fs)^[i] L, loop c ∈ orbitOf (generated fs) (loopsOf L) := by
  induction i with
  | zero => exact ⟨fun _ hc => hc, fun c hc => ⟨1, one_mem _, _, ⟨c, hc, rfl⟩, one_smul ..⟩⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun c hc => List.mem_append_right _ (ih.1 hc), fun c hc => (of_mem_orbitStep hc).elim ?_ (ih.2 c)⟩
    rintro ⟨f, hf, d, hd, rfl⟩
    obtain ⟨γ, hγ, x, hx, eq⟩ := Set.mem_smul.1 (ih.2 d hd)
    exact Set.mem_smul.2
      ⟨braid f * γ, mul_mem (Subgroup.subset_closure ⟨f, hf, rfl⟩) hγ, x, hx, by rw [mul_smul, eq, loop_moved]⟩

include hf

theorem generated_le : generated fs ≤ Br 0 n := (Subgroup.closure_le _).2 fun _ ⟨f, mem, eq⟩ => eq ▸ (hf f mem).mem

include h

theorem isLoop_iterate_orbitStep (i : ℕ) : ∀ c ∈ (orbitStep n fs)^[i] L, IsLoop n (loop c) := fun c hc => by
  obtain ⟨γ, hγ, _, ⟨d, hd, rfl⟩, eq⟩ := (iterate_orbitStep i).2 c hc
  exact eq ▸ (h d hd).smul (generated_le hf hγ)

theorem isLoop_cons_images (hc : c ∈ images fs L) : ∀ d ∈ c :: L, IsLoop n (loop d) := by
  obtain ⟨f, mem, d, hd, rfl⟩ := mem_images.1 hc
  exact List.forall_mem_cons.2 ⟨loop_moved f d ▸ (h d hd).smul (hf f mem).mem, h⟩

theorem valid_orbitFrame : (orbitFrame n fs L).Valid n := valid_frameOf (isLoop_iterate_orbitStep hf h n)

/-- The tuple permutes the holes in the net of an orbit. -/
theorem generated_le_preserving_orbitFrame : generated fs ≤ (orbitFrame n fs L).preserving n := by
  have loops := isLoop_iterate_orbitStep hf h
  -- Each image that is added makes a new cut, so after `n` steps no image cuts a hole.
  have rest : orbitStep n fs (orbitNet n fs L) = orbitNet n fs L := by
    refine done_iterate (orbitStep n fs) L n (∀ c ∈ ·, IsLoop n (loop c)) (fun M => orbitStep n fs M = M)
      (fun M => (frameOf n M).2.card) loops (fun _ hM => (valid_frameOf hM).card_le_add (valid_frameOf h)) fun M _ => ?_
    unfold orbitStep
    cases found : (images fs M).find? fun c => (frameOf n M).2.card < (frameOf n (c :: M)).2.card
    exacts [.inl ⟨rfl, rfl⟩, .inr (by simpa using List.find?_some found)]
  have hM : ∀ c ∈ orbitNet n fs L, IsLoop n (loop c) := loops n
  unfold orbitFrame
  generalize orbitNet n fs L = M at rest hM
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨f, mem, rfl⟩
  refine mem_preserving_frameOf hM (hf f mem).mem fun p hp c hc => ?_
  have image : c.moved f ∈ images fs M := List.mem_flatMap.2 ⟨f, mem, List.mem_map_of_mem hc⟩
  have more := isLoop_cons_images hf hM image
  have few := List.find?_eq_none.1 (Option.toList_eq_nil_iff.1 (List.append_left_eq_self.1 rest)) _ image
  have eq := (valid_frameOf more).inside_eq_of_card_le (valid_frameOf hM)
  rw [inside_frameOf more, inside_frameOf hM] at eq
  have sub : loopsOf M ⊆ loopsOf (c.moved f :: M) := fun _ ⟨c, hc, e⟩ => ⟨c, .tail _ hc, e⟩
  rw [← eq (inf_le_inf_left _ (fixingSubgroup_antitone Braid F sub)) (by simpa using few)] at hp
  exact (mem_fixing.1 hp).2 _ ⟨_, .head _, loop_moved f c⟩

/-- **The braids that fix the whole orbit are those that act inside the tubes.** -/
theorem inside_orbitFrame : (orbitFrame n fs L).inside n = fixing n (orbitOf (generated fs) (loopsOf L)) := by
  have loops := isLoop_iterate_orbitStep hf h n
  obtain ⟨first, within⟩ := iterate_orbitStep (n := n) (fs := fs) (L := L) n
  rw [orbitFrame, orbitNet, inside_frameOf loops]
  refine le_antisymm (fun p hp => mem_fixing.2 ⟨hp.1, ?_⟩)
    (inf_le_inf_left _ (fixingSubgroup_antitone Braid F fun _ ⟨c, hc, eq⟩ => eq ▸ within c hc))
  rintro _ ⟨γ, hγ, x, ⟨c, hc, eq⟩, rfl⟩
  exact smul_eq_of_preserving loops (generated_le_preserving_orbitFrame hf h hγ) hp ⟨c, first hc, eq⟩

end

/-! ## Conjugators carry one net to the other -/

theorem loopsOf_eq_image (h : L'.map loop = L.map fun c => φ • loop c) : loopsOf L' = (φ • ·) '' loopsOf L := by
  ext x
  refine (List.mem_map (f := loop) (l := L')).symm.trans ?_
  rw [h, List.mem_map]
  exact ⟨fun ⟨c, hc, eq⟩ => ⟨_, ⟨c, hc, rfl⟩, eq⟩, fun ⟨_, ⟨c, hc, e⟩, eq⟩ => ⟨c, hc, e ▸ eq⟩⟩

/-- Two searches through corresponding lists, with corresponding tests, find corresponding members. -/
theorem map_find?_eq {α β γ : Type*} {f : α → γ} {g : β → γ} {p : α → Bool} {q : β → Bool} {l : List α} {l' : List β}
    (h : l.map f = l'.map g) (test : ∀ a ∈ l, ∀ b ∈ l', f a = g b → p a = q b) :
    (l.find? p).toList.map f = (l'.find? q).toList.map g := by
  induction l generalizing l' with
  | nil => cases l' <;> simp at h ⊢
  | cons a l ih =>
    rcases l' with _ | ⟨b, l'⟩
    · simp at h
    obtain ⟨head, tail⟩ := List.cons.inj h
    rw [List.find?_cons, List.find?_cons, test a (.head _) b (.head _) head]
    cases q b
    exacts [ih tail fun a ha b hb => test a (.tail _ ha) b (.tail _ hb), congrArg ([·]) head]

/-- **One curve and its image are enough.** A conjugator that takes `L` to `L'` carries one frame to the other. -/
theorem carries_orbitFrame (hf : ∀ f ∈ fs, OnStrands 0 n f) (h : ∀ c ∈ L, IsLoop n (loop c)) (hφ : φ ∈ Br 0 n)
    (hfs : fs'.map braid = fs.map fun f => φ * braid f * φ⁻¹) (hL : L'.map loop = L.map fun c => φ • loop c) :
    Frame.Carries φ (orbitFrame n fs L) (orbitFrame n fs' L') := by
  suffices ∀ i, ((orbitStep n fs')^[i] L').map loop = ((orbitStep n fs)^[i] L).map fun c => φ • loop c from
    carries_frameOf (isLoop_iterate_orbitStep hf h n) hφ (loopsOf_eq_image (this n))
  intro i
  induction i with
  | zero => exact hL
  | succ i ih =>
    have hM := isLoop_iterate_orbitStep hf h i
    simp only [Function.iterate_succ_apply']
    generalize (orbitStep n fs)^[i] L = M, (orbitStep n fs')^[i] L' = M' at ih hM
    have value (fs : List Word) (M : List LoopCode) :
        (images fs M).map loop = (fs.map braid).flatMap fun β => (M.map loop).map (β • ·) := by
      simp [images, List.map_flatMap, List.flatMap_map, Function.comp_def]
    rw [orbitStep, orbitStep, List.map_append, List.map_append, ih]
    refine congrArg (· ++ _) (map_find?_eq ?_ fun c' _ c hc eq => ?_)
    · rw [value, hfs, ih]
      simp [images, List.map_flatMap, List.flatMap_map, Function.comp_def, mul_smul]
    · rw [(carries_frameOf hM hφ (loopsOf_eq_image ih)).cuts,
        (carries_frameOf (L' := c' :: M') (isLoop_cons_images hf hM hc) hφ (loopsOf_eq_image (by simp [eq, ih]))).cuts]

/-- The first `n + 1` iterates of a loop fill as much of the disc as all of them. -/
theorem fixing_iterates (hg : g ∈ Br 0 n) (hx : IsLoop n x) (hφ : φ ∈ Br 0 n)
    (h : ∀ i ≤ n, φ • g ^ i • x = g ^ i • x) (i : ℤ) : φ • g ^ i • x = g ^ i • x := by
  obtain ⟨w, hw, rfl⟩ := mem_Br_iff.1 hg
  obtain ⟨c, rfl, -⟩ := hx.exists_straightens
  have powers (k : ℕ) : ∀ d ∈ (orbitStep n [w])^[k] [c], ∃ j ≤ k, loop d = braid w ^ j • loop c := by
    induction k with
    | zero => exact fun d hd => ⟨0, le_rfl, by rw [List.mem_singleton.1 hd, pow_zero, one_smul]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine fun d hd => (of_mem_orbitStep hd).elim ?_ fun hd => (ih d hd).imp fun j hj => ⟨by omega, hj.2⟩
      rintro ⟨f, hf, e, he, rfl⟩
      obtain ⟨j, le, eq⟩ := ih e he
      exact ⟨j + 1, by omega, by rw [loop_moved, eq, List.mem_singleton.1 hf, pow_succ', mul_smul]⟩
  have hf : ∀ f ∈ [w], OnStrands 0 n f := List.forall_mem_singleton.2 hw
  have hc : ∀ d ∈ [c], IsLoop n (loop d) := List.forall_mem_singleton.2 hx
  have inside : φ ∈ (orbitFrame n [w] [c]).inside n := by
    refine (inside_frameOf (isLoop_iterate_orbitStep hf hc n)).ge (mem_fixing.2 ⟨hφ, ?_⟩)
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨j, le, eq⟩ := powers n d hd
    rw [eq, h j le]
  rw [inside_orbitFrame hf hc, mem_fixing] at inside
  exact inside.2 _ ⟨_, zpow_mem (Subgroup.subset_closure (by exact ⟨w, .head _, rfl⟩)) i, _, ⟨c, .head _, rfl⟩, rfl⟩

end BraidConjugacy

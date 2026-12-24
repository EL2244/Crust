import BraidConjugacy.Outer.Corners
import BraidConjugacy.Outer.Periodic

/-!
# Case (ii): the tubes of the members fill the outer piece

The corners of two clashing braids form a cycle that every conjugator must respect. The orbit of this cycle gives the
tubes of the tuple. A conjugator is determined outside them by the corner to which it takes the first one, so there are
polynomially many candidates.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n k : ℕ} {a b a' b' : Word} {fs : List Word} {φ : Braid} {I : Problem} {gs : List (Word × Word)}
  {z : Word × Word}

/-- All the corners, beginning after the `k`-th. -/
def cornerList (n : ℕ) (a b : Word) (k : ℕ) : List LoopCode :=
  (List.range (iterations n)).map fun i => corner n a b (k + i + 1)

theorem Clashing.isLoop_cornerList (h : Clashing n a b) (k : ℕ) : ∀ c ∈ cornerList n a b k, IsLoop n (loop c) :=
  let ⟨_, walk⟩ := h.isTour_corner
  List.forall_mem_map.2 fun _ _ => (walk.essential _).toIsLoop

/-- The tubes do not depend on the corner with which we begin. -/
theorem Clashing.inside_cornerList (h : Clashing n a b) (hf : ∀ f ∈ fs, OnStrands 0 n f) (k : ℕ) :
    (orbitFrame n fs (cornerList n a b k)).inside n =
      fixing n (orbitOf (generated fs) (corners n (braid a) (braid b))) := by
  obtain ⟨v, walk⟩ := h.isTour_corner
  rw [inside_orbitFrame hf (h.isLoop_cornerList k)]
  apply le_antisymm <;> refine fun p hp => mem_fixing.2 ⟨hp.1, ?_⟩
  · rintro _ ⟨γ, hγ, y, ⟨x, hx, fixed, next⟩, rfl⟩
    obtain ⟨j, i, hi, next'⟩ := (walk.later k).passes h.left.onStrands.mem h.apart hx fixed
    have eq := next.smul_eq next' (zpow_mem (turn_mem n) j) fun x _ => by
      rw [← turns_smul_comm h.right.onStrands.mem, smul_left_cancel_iff]
    have : p • γ • turn n ^ j • y = γ • turn n ^ j • y :=
      (mem_fixing.1 hp).2 _ ⟨γ, hγ, _, ⟨_, List.mem_map_of_mem (List.mem_range.2 hi), eq.symm⟩, rfl⟩
    rwa [← turns_smul_comm (generated_le hf hγ), ← turns_smul_comm hp.1, smul_left_cancel_iff] at this
  · rintro _ ⟨γ, hγ, _, ⟨c, hc, rfl⟩, rfl⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact (mem_fixing.1 hp).2 _ ⟨γ, hγ, _, walk.mem_corners _, rfl⟩

/-- Up to full turns, a braid that respects the fixed loops takes one list of corners to a shift of the other. -/
theorem Clashing.cornerList_match (h : Clashing n a b) (h' : Clashing n a' b') (hφ : φ ∈ Br 0 n)
    (left : TakesFixed n φ (braid a) (braid a')) (right : TakesFixed n φ (braid b) (braid b')) :
    ∃ j : ℤ, ∃ k < iterations n,
      (cornerList n a' b' k).map loop = (cornerList n a b 0).map fun c => (turn n ^ j * φ) • loop c := by
  obtain ⟨v, walk⟩ := h.isTour_corner
  obtain ⟨v', walk'⟩ := h'.isTour_corner
  obtain ⟨j, k, hk, next⟩ := walk'.passes h'.left.onStrands.mem h'.apart ((walk.first 0).essential.smul hφ)
    ((left _ (walk.first 0).essential.toIsLoop).2 (walk.first 0).fixed)
  have mem := mul_mem (zpow_mem (turn_mem n) j) hφ
  have turned {β β'} (takes : TakesFixed n φ β β') (hβ : β' ∈ Br 0 n) :
      TakesFixed n (turn n ^ j * φ) β β' := fun x hx => by
    rw [mul_smul, ← turns_smul_comm hβ, smul_left_cancel_iff, takes x hx]
  have same (i : ℕ) : (turn n ^ j * φ) • loop (corner n a b (i + 1)) = loop (corner n a' b' (k + i + 1)) := by
    induction i with
    | zero => exact (walk.second 0).smul_eq (by rwa [mul_smul]) mem (turned right h'.right.onStrands.mem)
    | succ i ih =>
      have half := (walk.first (i + 1)).smul_eq (by rw [ih]; exact walk'.first (k + i + 1)) mem
        (turned left h'.left.onStrands.mem)
      exact (walk.second (i + 1)).smul_eq (by rw [half]; exact walk'.second (k + i + 1)) mem
        (turned right h'.right.onStrands.mem)
  exact ⟨j, k, hk, by simp [cornerList, same]⟩

/-- Clashing braids for each of the two tuples, whose fixed loops correspond under every conjugator. -/
structure Problem.Clashes (I : Problem) (a b a' b' : Word) : Prop where
  first : Clashing I.1 a b
  second : Clashing I.1 a' b'
  left (φ : Braid) : I.Conjugator φ → TakesFixed I.1 φ (braid a) (braid a')
  right (φ : Braid) : I.Conjugator φ → TakesFixed I.1 φ (braid b) (braid b')

/-- After some full turns, which move no strand, a conjugator carries the first frame to one of a few frames. -/
theorem Problem.Clashes.exists_carries (h : I.Clashes a b a' b') (hI : I.Valid) (hφ : I.Conjugator φ) :
    ∃ ψ, I.Conjugator ψ ∧ (∀ A : Finset ℕ, ψ • A = φ • A) ∧ ∃ k < iterations I.1,
      Frame.Carries ψ (orbitFrame I.1 (I.2.map (·.1)) (cornerList I.1 a b 0))
        (orbitFrame I.1 (I.2.map (·.2)) (cornerList I.1 a' b' k)) := by
  obtain ⟨j, k, hk, same⟩ := h.first.cornerList_match h.second hφ.mem (h.left φ hφ) (h.right φ hφ)
  have hψ : I.Conjugator (turn I.1 ^ j * φ) := ⟨mul_mem (zpow_mem (turn_mem _) j) hφ.mem, fun f mem => by
    rw [mul_assoc, hφ.conj f mem, ← mul_assoc, ((commute_turn (hI f mem).2.mem).zpow_left j).eq, mul_assoc]⟩
  refine ⟨_, hψ, fun A => by simp [smul_strands, turn], k, hk,
    carries_orbitFrame (List.forall_mem_map.2 fun f hf => (hI f hf).1) (h.first.isLoop_cornerList 0) hψ.mem ?_ same⟩
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun f mem => eq_mul_inv_of_mul_eq (hψ.conj f mem).symm

/-- Then the quotients of the words of the frames are a complete list of candidates. -/
theorem rigid_of_carries {T : Frame} {T' : ℕ → Frame} {N : ℕ} (hT : T.Valid I.1) (hT' : ∀ k, (T' k).Valid I.1)
    (preserved : ∀ f ∈ I.2, braid f.1 ∈ T.preserving I.1)
    (carries : ∀ φ, I.Conjugator φ →
      ∃ ψ, I.Conjugator ψ ∧ (∀ A : Finset ℕ, ψ • A = φ • A) ∧ ∃ k < N, Frame.Carries ψ T (T' k)) (bound : ℕ → ℕ) :
    I.Rigid T ((List.range N).map fun k => ((T' k).1 ++ invRev T.1, [])) bound := by
  intro φ _ hφ
  obtain ⟨ψ, hψ, strands, k, hk, carried⟩ := carries _ hφ
  have on := onStrands_append.2 ⟨(hT' k).onStrands, onStrands_invRev.2 hT.onStrands⟩
  obtain ⟨p, hp, eq⟩ : ∃ p ∈ T.inside I.1, braid ((T' k).1 ++ invRev T.1) = ψ * p :=
    ⟨_, carried.mem_inside hψ.mem on, (mul_inv_cancel_left ..).symm⟩
  refine ⟨_, [], List.mem_map_of_mem (List.mem_range.2 hk), on, fun f mem => ?_, onStrands_nil, one_mem _,
    fun f _ => by simp [one_mem], 0, Nat.zero_le _, fun A hA => ?_⟩
  · rw [eq, ← mul_assoc (braid f.2), ← hψ.conj f mem]
    simpa [mul_assoc] using mul_mem (inv_mem hp) (((Frame.mem_preserving.1 (preserved f mem)).inv.conj_mem p).2 hp)
  · rw [pow_zero, mul_one, eq, mul_smul, Frame.smul_tube hp hA, strands]

/-! ## The algorithm -/

/-- The frame of the first tuple, if the braid `z` clashes. -/
def fillingFrame (I : Problem) (gs : List (Word × Word)) (z : Word × Word) : Frame :=
  orbitFrame I.1 (I.2.map (·.1)) (cornerList I.1 (veerAll I.1 ((merged I gs).map (·.1))) (veerAll I.1 [z.1]) 0)

/-- The frame of the second tuple, beginning after the `k`-th corner. -/
def fillingFrame' (I : Problem) (gs : List (Word × Word)) (z : Word × Word) (k : ℕ) : Frame :=
  orbitFrame I.1 (I.2.map (·.2)) (cornerList I.1 (veerAll I.1 ((merged I gs).map (·.2))) (veerAll I.1 [z.2]) k)

/-- One candidate for each corner. -/
def fillingCandidates (I : Problem) (gs : List (Word × Word)) (z : Word × Word) : List (Word × Word) :=
  (List.range (iterations I.1)).map fun k => ((fillingFrame' I gs z k).1 ++ invRev (fillingFrame I gs z).1, [])

@[polytime] theorem polyTime_fillingFrame :
    PolyTime fun p : Problem × List (Word × Word) × Word × Word => fillingFrame p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_fillingFrame' :
    PolyTime fun p : Problem × List (Word × Word) × (Word × Word) × ℕ =>
      fillingFrame' p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  polytime

@[polytime] theorem polyTime_fillingCandidates :
    PolyTime fun p : Problem × List (Word × Word) × Word × Word => fillingCandidates p.1 p.2.1 p.2.2 := by polytime

/-- A list of braids with a common essential loop gives a sweeping braid for each of the two tuples. -/
theorem sweeps_veerAll {ps : List (Word × Word)} (h : ∀ z ∈ ps, I.Reducible z) (hφ : I.Conjugator φ)
    (fixes : ∃ x ∈ commonLoops I.1 (ps.map (·.1)), Essential I.1 x) :
    Sweeps I.1 (veerAll I.1 (ps.map (·.1))) ∧ Sweeps I.1 (veerAll I.1 (ps.map (·.2))) ∧
      TakesFixed I.1 φ (braid (veerAll I.1 (ps.map (·.1)))) (braid (veerAll I.1 (ps.map (·.2)))) := by
  obtain ⟨on, veers, fixed⟩ := veerAll_spec (onStrands_fst h)
  obtain ⟨on', veers', fixed'⟩ := veerAll_spec (onStrands_snd h)
  obtain ⟨x, ⟨hx, common⟩, essential⟩ := fixes
  have takes : TakesFixed I.1 φ (braid (veerAll I.1 (ps.map (·.1)))) (braid (veerAll I.1 (ps.map (·.2)))) := by
    intro x hx
    rw [fixed x hx, fixed' _ (hx.smul hφ.mem), List.forall_mem_map, List.forall_mem_map]
    exact forall₂_congr fun z hz => by simp [← (h z hz).conj φ hφ, mul_smul]
  have stays := (fixed x hx).2 common
  exact ⟨⟨on, veers, x, essential, stays⟩, ⟨on', veers', _, essential.smul hφ.mem, (takes x hx).2 stays⟩, takes⟩

/-- The list and the braid that clashes with it give such braids. -/
theorem clashes_of_clash (hI : I.Valid) (two : 2 ≤ I.1) (hgs : ∀ z ∈ gs, I.Reducible z) (found : clash I gs = some z)
    (hφ : I.Conjugator φ) : I.Clashes (veerAll I.1 ((merged I gs).map (·.1))) (veerAll I.1 [z.1])
      (veerAll I.1 ((merged I gs).map (·.2))) (veerAll I.1 [z.2]) := by
  obtain ⟨all, many⟩ : (∀ z ∈ merged I gs, I.Reducible z) ∧ 2 < commonCuts I.1 (merged I gs) :=
    iterate_mergeStep hI two hgs _
  obtain ⟨hz, apart⟩ := clash_eq_some hI two hgs found
  have left {φ} (hφ : I.Conjugator φ) := sweeps_veerAll all hφ ((two_lt_card_commonFrame (onStrands_fst all)).1 many)
  have right {φ} (hφ : I.Conjugator φ) := sweeps_veerAll (List.forall_mem_singleton.2 hz) hφ
    (hz.fixes.imp fun x hx => ⟨⟨hx.1.toIsLoop, by simpa using hx.2⟩, hx.1⟩)
  have apart (x) (hx : Essential I.1 x) (fixed : braid (veerAll I.1 ((merged I gs).map (·.1))) • x = x) :
      braid (veerAll I.1 [z.1]) • x ≠ x := fun fixed' =>
    apart x ⟨hx.toIsLoop, ((veerAll_spec (onStrands_fst all)).2.2 x hx.toIsLoop).1 fixed⟩ hx
      (((veerAll_spec (List.forall_mem_singleton.2 hz.onStrands)).2.2 x hx.toIsLoop).1 fixed' _ (.head _))
  simp only [List.map_cons, List.map_nil] at right
  refine ⟨⟨two, (left hφ).1, (right hφ).1, apart⟩, ⟨two, (left hφ).2.1, (right hφ).2.1, fun x hx ha hb => ?_⟩,
    fun _ hφ => (left hφ).2.2, fun _ hφ => (right hφ).2.2⟩
  have back := hx.smul (inv_mem hφ.mem)
  exact apart _ back (((left hφ).2.2 _ back.toIsLoop).1 (by rwa [smul_inv_smul]))
    (((right hφ).2.2 _ back.toIsLoop).1 (by rwa [smul_inv_smul]))

/-- **Case (ii).** If a braid clashes, then the tuple has canonical tubes, and the list of candidates is complete. -/
theorem rigid_of_clash (hI : I.Valid) (two : 2 ≤ I.1) (hgs : ∀ z ∈ gs, I.Reducible z) (found : clash I gs = some z)
    (conjugate : ∃ φ, I.Conjugator φ) (bound : ℕ → ℕ) :
    I.HasTubes (fillingFrame I gs z) (fillingFrame' I gs z 0) ∧
      I.Rigid (fillingFrame I gs z) (fillingCandidates I gs z) bound := by
  have h := clashes_of_clash hI two hgs found conjugate.choose_spec
  unfold fillingCandidates fillingFrame fillingFrame'
  generalize veerAll I.1 ((merged I gs).map (·.1)) = a, veerAll I.1 ((merged I gs).map (·.2)) = a',
    veerAll I.1 [z.1] = b, veerAll I.1 [z.2] = b' at h
  have hf : ∀ f ∈ I.2.map (·.1), OnStrands 0 I.1 f := List.forall_mem_map.2 fun f hf => (hI f hf).1
  have hf' : ∀ f ∈ I.2.map (·.2), OnStrands 0 I.1 f := List.forall_mem_map.2 fun f hf => (hI f hf).2
  have hT := valid_orbitFrame hf (h.first.isLoop_cornerList 0)
  have hT' (k) := valid_orbitFrame hf' (h.second.isLoop_cornerList k)
  have preserved (f) (mem : f ∈ I.2) := generated_le_preserving_orbitFrame hf (h.first.isLoop_cornerList 0)
    (Subgroup.subset_closure ⟨f.1, List.mem_map_of_mem mem, rfl⟩)
  refine ⟨⟨hT, hT' 0, ?proper, preserved, ?canonical⟩,
    rigid_of_carries hT hT' preserved (fun _ => h.exists_carries hI) bound⟩
  case proper =>
    -- A corner is an essential loop outside the tubes.
    obtain ⟨v, walk⟩ := h.first.isTour_corner
    exact hT.two_lt_card (walk.essential 1) fun p hp =>
      (mem_fixing.1 ((h.first.inside_cornerList hf 0).le hp)).2 _ ⟨1, one_mem _, _, walk.mem_corners 0, one_smul ..⟩
  case canonical =>
    -- All the frames of the second tuple have the same tubes.
    intro φ hφ A hA
    obtain ⟨ψ, hψ, strands, k, -, carried⟩ := h.exists_carries hI hφ
    rw [← strands, (hT' 0).tubes_eq (hT' k) (by rw [h.second.inside_cornerList hf', h.second.inside_cornerList hf'])]
    exact (carried.mapsTubes hψ.mem).smul_mem_tubes hT (hT' k) hA

end BraidConjugacy

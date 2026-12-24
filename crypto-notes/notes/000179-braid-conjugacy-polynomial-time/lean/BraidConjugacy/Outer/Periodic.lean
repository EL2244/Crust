import BraidConjugacy.Outer.CommonLoops
import BraidConjugacy.Outer.Spec

/-!
# The common outer piece of braids that are periodic outside their tubes

Suppose that each braid of a list fixes an essential loop. We look for the loops that they all fix, together with all
their conjugates by the tuple. Add the braids and their conjugates one at a time, as long as this merges some tubes but
not all of them. If in the end nothing more would merge, the tuple permutes the tubes, and we are in case (iii) of the
paper's Lemma 18.4. Otherwise two braids *clash*: each fixes an essential loop, but they fix none in common. That is
case (ii).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity Finset

variable {n : ℕ} {I : Problem} {gs ps : List (Word × Word)} {z : Word × Word} {φ : Braid}

/-- A braid that fixes an essential loop, together with its image under every conjugator. -/
structure Problem.Reducible (I : Problem) (z : Word × Word) : Prop where
  onStrands : OnStrands 0 I.1 z.1
  onStrands' : OnStrands 0 I.1 z.2
  conj : ∀ φ, I.Conjugator φ → φ * braid z.1 * φ⁻¹ = braid z.2
  fixes : ∃ x, Essential I.1 x ∧ braid z.1 • x = x

theorem onStrands_fst (h : ∀ z ∈ ps, I.Reducible z) : ∀ g ∈ ps.map (·.1), OnStrands 0 I.1 g :=
  List.forall_mem_map.2 fun z hz => (h z hz).onStrands

theorem onStrands_snd (h : ∀ z ∈ ps, I.Reducible z) : ∀ g ∈ ps.map (·.2), OnStrands 0 I.1 g :=
  List.forall_mem_map.2 fun z hz => (h z hz).onStrands'

/-- A conjugator takes the common tubes of some braids to those of their images. -/
theorem mapsTubes_commonFrame (h : ∀ z ∈ ps, I.Reducible z) (hφ : I.Conjugator φ) :
    Frame.MapsTubes I.1 φ (commonFrame I.1 (ps.map (·.1))) (commonFrame I.1 (ps.map (·.2))) := by
  have on := onStrands_fst h
  have on' := onStrands_snd h
  refine Frame.mapsTubes_iff.2 ⟨hφ.mem, conj_mem_commonFrame on on' hφ.mem (List.forall_mem_map.2 fun z hz => ?_), ?_⟩
  · exact (h z hz).conj φ hφ ▸ mem_inside_commonFrame on' (List.mem_map_of_mem hz)
  · simpa only [inv_inv] using conj_mem_commonFrame on' on (inv_mem hφ.mem) <| List.forall_mem_map.2 fun z hz => by
      simpa [← (h z hz).conj φ hφ, mul_assoc] using mem_inside_commonFrame on (List.mem_map_of_mem hz)

/-! ## Merging tubes -/

/-- The number of cuts of the common frame, on the side of the first tuple. -/
def commonCuts (n : ℕ) (ps : List (Word × Word)) : ℕ := #(commonFrame n (ps.map (·.1))).2

/-- The braids that may be added to the list `ps`: those of `gs`, and the conjugates of those in the list. -/
def additions (I : Problem) (gs ps : List (Word × Word)) : List (Word × Word) :=
  gs ++ I.2.flatMap fun f => ps.map fun z => (f.1 ++ z.1 ++ invRev f.1, f.2 ++ z.2 ++ invRev f.2)

/-- The first addition that merges some tubes. -/
def merger (I : Problem) (gs ps : List (Word × Word)) : Option (Word × Word) :=
  (additions I gs ps).find? fun z => commonCuts I.1 (z :: ps) < commonCuts I.1 ps

/-- Add it, unless it merges all of them. -/
def mergeStep (I : Problem) (gs ps : List (Word × Word)) : List (Word × Word) :=
  (merger I gs ps).toList.filter (fun z => 2 < commonCuts I.1 (z :: ps)) ++ ps

/-- The list at which this comes to rest. -/
def merged (I : Problem) (gs : List (Word × Word)) : List (Word × Word) := (mergeStep I gs)^[I.1] []

/-- A braid that clashes with that list, if there is one. -/
def clash (I : Problem) (gs : List (Word × Word)) : Option (Word × Word) := merger I gs (merged I gs)

/-- The tubes of the first tuple, if there is no clash. -/
def periodicFrame (I : Problem) (gs : List (Word × Word)) : Frame := commonFrame I.1 ((merged I gs).map (·.1))

/-- The tubes of the second tuple. -/
def periodicFrame' (I : Problem) (gs : List (Word × Word)) : Frame := commonFrame I.1 ((merged I gs).map (·.2))

theorem mergeStep_cases (I : Problem) (gs ps : List (Word × Word)) :
    mergeStep I gs ps = ps ∧ (∀ z, merger I gs ps = some z → commonCuts I.1 (z :: ps) ≤ 2) ∨
      ∃ z ∈ additions I gs ps, mergeStep I gs ps = z :: ps ∧
        2 < commonCuts I.1 (z :: ps) ∧ commonCuts I.1 (z :: ps) < commonCuts I.1 ps := by
  rcases found : merger I gs ps with _ | z
  · simp [mergeStep, found]
  by_cases many : 2 < commonCuts I.1 (z :: ps)
  · exact .inr ⟨z, List.mem_of_find?_eq_some found, by simp [mergeStep, found, many], many,
      by simpa using List.find?_some found⟩
  · exact .inl ⟨by simp [mergeStep, found, many], by rintro _ ⟨⟩; omega⟩

theorem codeLength_conj_le (f w : Word) : codeLength (f ++ w ++ invRev f) ≤ codeLength w + 4 * codeLength f := by
  have back : (enc (invRev f)).size ≤ 3 * (enc f).size := by
    induction f with
    | nil => decide
    | cons l f ih =>
      have := size_enc_append (invRev f) [(l.1, !l.2)]
      have sign : codeLength (!l.2) ≤ 3 := by cases l.2 <;> decide
      rw [show invRev (l :: f) = invRev f ++ [(l.1, !l.2)] by simp [invRev]]
      rw [size_enc_cons, ← codeLength_eq (_, _), codeLength_pair, show (enc ([] : Word)).size = 1 from rfl] at this
      rw [size_enc_cons, ← codeLength_eq l, codeLength_pair]
      dsimp only at this
      omega
  have := size_enc_append f w
  have := size_enc_append (f ++ w) (invRev f)
  simp only [codeLength_eq]
  omega

theorem mergeStep_short (I : Problem) (gs : List (Word × Word)) (i : ℕ) : ((mergeStep I gs)^[i] []).length ≤ i ∧
    ∀ z ∈ (mergeStep I gs)^[i] [], codeLength z ≤ codeLength gs + i * (4 * codeLength I.2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul i]
    generalize (mergeStep I gs)^[i] [] = ps at ih
    rcases mergeStep_cases I gs ps with ⟨eq, -⟩ | ⟨z, hz, eq, -⟩ <;> rw [eq]
    · exact ⟨by omega, fun z hz => (ih.2 z hz).trans (by omega)⟩
    refine ⟨Nat.succ_le_succ ih.1, List.forall_mem_cons.2 ⟨?_, fun z hz => (ih.2 z hz).trans (by omega)⟩⟩
    simp only [additions, List.mem_append, List.mem_flatMap, List.mem_map] at hz
    rcases hz with hz | ⟨f, hf, z, hz, rfl⟩
    · have := size_enc_le_of_mem hz
      simp only [codeLength_eq]
      omega
    · have h₁ := ih.2 z hz
      have h₂ : codeLength f ≤ codeLength I.2 := by simpa only [codeLength_eq] using size_enc_le_of_mem hf
      have := codeLength_conj_le f.1 z.1
      have := codeLength_conj_le f.2 z.2
      rw [codeLength_pair] at h₁ h₂ ⊢
      dsimp only
      omega

@[polytime] theorem polyTime_merger :
    PolyTime fun p : Problem × List (Word × Word) × List (Word × Word) => merger p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_merged : PolyTime fun p : Problem × List (Word × Word) => merged p.1 p.2 :=
  polyTime_iterate_list (step := fun p : Problem × List (Word × Word) => mergeStep p.1 p.2)
    (length := fun p => p.1.1) (size := fun p => codeLength p.2 + p.1.1 * (4 * codeLength p.1.2))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) fun p i le =>
      let ⟨len, size⟩ := mergeStep_short p.1 p.2 i
      ⟨len.trans le, fun z hz => (size z hz).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩

@[polytime] theorem polyTime_clash : PolyTime fun p : Problem × List (Word × Word) => clash p.1 p.2 := by polytime

@[polytime] theorem polyTime_periodicFrame :
    PolyTime fun p : Problem × List (Word × Word) => periodicFrame p.1 p.2 := by polytime

@[polytime] theorem polyTime_periodicFrame' :
    PolyTime fun p : Problem × List (Word × Word) => periodicFrame' p.1 p.2 := by polytime

/-! ## The two outcomes -/

variable (hI : I.Valid) (two : 2 ≤ I.1) (hgs : ∀ z ∈ gs, I.Reducible z)
include hI hgs

theorem reducible_additions (h : ∀ z ∈ ps, I.Reducible z) : ∀ z ∈ additions I gs ps, I.Reducible z := by
  simp only [additions, List.mem_append, List.mem_flatMap, List.mem_map]
  rintro _ (hz | ⟨f, hf, z, hz, rfl⟩)
  · exact hgs _ hz
  obtain ⟨on, on', conj, x, essential, fixed⟩ := h z hz
  refine ⟨by simp [on, (hI f hf).1], by simp [on', (hI f hf).2], fun φ hφ => ?_, _, essential.smul (hI f hf).1.mem,
    by simp [mul_smul, fixed]⟩
  simp [← conj φ hφ, eq_mul_inv_of_mul_eq (hφ.conj f hf).symm, mul_assoc]

include two

theorem iterate_mergeStep (i : ℕ) :
    (∀ z ∈ (mergeStep I gs)^[i] [], I.Reducible z) ∧ 2 < commonCuts I.1 ((mergeStep I gs)^[i] []) := by
  induction i with
  | zero =>
    exact ⟨by simp, (two_lt_card_commonFrame (by simp)).2
      ⟨_, ⟨(essential_first two).toIsLoop, by simp⟩, essential_first two⟩⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases mergeStep_cases I gs ((mergeStep I gs)^[i] []) with ⟨eq, -⟩ | ⟨z, hz, eq, many, -⟩ <;> rw [eq]
    exacts [ih, ⟨List.forall_mem_cons.2 ⟨reducible_additions hI hgs ih.1 z hz, ih.1⟩, many⟩]

/-- A clashing braid fixes no essential loop in common with the list. -/
theorem clash_eq_some (found : clash I gs = some z) :
    I.Reducible z ∧ ∀ x ∈ commonLoops I.1 ((merged I gs).map (·.1)), Essential I.1 x → braid z.1 • x ≠ x := by
  have all : ∀ z ∈ merged I gs, I.Reducible z := (iterate_mergeStep hI two hgs _).1
  -- Each braid that is added removes a cut. So by the end, a braid that merges any tubes merges them all.
  have few : ∀ z, merger I gs (merged I gs) = some z → commonCuts I.1 (z :: merged I gs) ≤ 2 := by
    refine done_iterate (mergeStep I gs) [] I.1 (fun ps => (∀ z ∈ ps, I.Reducible z) ∧ 2 < commonCuts I.1 ps)
      (fun ps => ∀ z, merger I gs ps = some z → commonCuts I.1 (z :: ps) ≤ 2) (fun ps => I.1 + 1 - commonCuts I.1 ps)
      (iterate_mergeStep hI two hgs) (fun ps ⟨_, _⟩ => Nat.le_add_left_of_le (by omega))
      fun ps good => (mergeStep_cases I gs ps).imp And.symm fun ⟨z, _, eq, _, lt⟩ => ?_
    have : commonCuts I.1 ps ≤ _ := (valid_commonFrame (onStrands_fst good.1)).card_le
    rw [eq]
    omega
  have hz := reducible_additions hI hgs all z (List.mem_of_find?_eq_some found)
  refine ⟨hz, fun x hx essential fixed => (few z found).not_gt ?_⟩
  exact (two_lt_card_commonFrame (onStrands_fst (List.forall_mem_cons.2 ⟨hz, all⟩))).2
    ⟨x, ⟨hx.1, List.forall_mem_cons.2 ⟨fixed, hx.2⟩⟩, essential⟩

/-- **If nothing clashes,** the tuple permutes the tubes, and the given braids act inside them. -/
theorem clash_eq_none (found : clash I gs = none) : I.HasTubes (periodicFrame I gs) (periodicFrame' I gs) ∧
    (∀ φ, I.Conjugator φ → Frame.MapsTubes I.1 φ (periodicFrame I gs) (periodicFrame' I gs)) ∧
    ∀ z ∈ gs, braid z.1 ∈ (periodicFrame I gs).inside I.1 := by
  obtain ⟨all, many⟩ : (∀ z ∈ merged I gs, I.Reducible z) ∧ 2 < commonCuts I.1 (merged I gs) :=
    iterate_mergeStep hI two hgs _
  unfold periodicFrame periodicFrame'
  unfold clash at found
  generalize merged I gs = ps at all many found
  have on := onStrands_fst all
  have on' := onStrands_snd all
  -- No addition removes a cut, so each of them acts inside the tubes.
  have inside (z) (hz : z ∈ additions I gs ps) : braid z.1 ∈ (commonFrame I.1 (ps.map (·.1))).inside I.1 := by
    have more := onStrands_fst (List.forall_mem_cons.2 ⟨reducible_additions hI hgs all z hz, all⟩)
    rw [(valid_commonFrame on).inside_eq_of_card_le (valid_commonFrame more) ?_
      (by simpa [commonCuts] using List.find?_eq_none.1 found z hz)]
    · exact mem_inside_commonFrame more (.head _)
    · rw [inside_commonFrame on, inside_commonFrame more]
      exact inf_le_inf_left _ (fixingSubgroup_antitone _ _ fun x hx => ⟨hx.1, fun g hg => hx.2 g (.tail _ hg)⟩)
  have maps (φ) (hφ : I.Conjugator φ) := mapsTubes_commonFrame all hφ
  refine ⟨⟨valid_commonFrame on, valid_commonFrame on', many, fun f hf => ?_,
    fun φ hφ A => (maps φ hφ).smul_mem_tubes (valid_commonFrame on) (valid_commonFrame on')⟩, maps,
    fun z hz => inside z (List.mem_append_left _ hz)⟩
  -- The additions include the conjugates of the list by `f`. Hence `f` permutes the tubes.
  refine (valid_commonFrame on).mem_preserving_of_conj (hI f hf).1.mem
    (conj_mem_commonFrame on on (hI f hf).1.mem (List.forall_mem_map.2 fun z hz => ?_))
  simpa [mul_assoc] using inside _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf, List.mem_map_of_mem hz⟩))

end BraidConjugacy

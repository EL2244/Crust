import MappingClasses.Hardness.Tubes
import MappingClasses.Groups.Marking

/-!
# The surface and its curves, spelled out

We write the loops around the puncture, the necks and the holes as words. The first of these is a *boundary word*: it is
what one reads around the boundary of a disc with a band for each generator. So it does describe a once-punctured
surface, which `Groups/Marking` triangulates.
-/

noncomputable section

namespace MappingClasses.Hardness

open FreeGroup Sum

variable {V E : Type}

/-- The loop around a hole, as a word. -/
def holeWord : E ⊕ E → List ((E ⊕ E) × Bool)
  | inl e => [(inl e, true)]
  | inr e => [(inr e, true), (inl e, false), (inr e, false)]

/-- The product of the loops around all the holes, in any order, is a boundary word. -/
theorem isBoundaryWord_flatMap [Nonempty E] {l : List (E ⊕ E)} (nodup : l.Nodup) (all : ∀ h, h ∈ l) :
    IsBoundaryWord (l.flatMap holeWord) where
  nodup := List.pairwise_flatMap.2 ⟨by rintro (e | e) <;> simp [holeWord],
    nodup.imp (by rintro (e | e) (e' | e') <;> simp +contextual [holeWord, -Prod.forall])⟩
  mem
    | (inl e, true) => List.mem_flatMap.2 ⟨inl e, all _, by simp [holeWord]⟩
    | (inl e, false) | (inr e, true) | (inr e, false) => List.mem_flatMap.2 ⟨inr e, all _, by simp [holeWord]⟩
  long := by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (all (inr (Classical.arbitrary E)))
    simp [holeWord]
    omega
  connected P chain := by
    have inside (e : E) : (P (inr e, false) ↔ P (inl e, false)) ∧ (P (inl e, true) ↔ P (inr e, false)) := by
      obtain ⟨p, q, rfl⟩ := List.append_of_mem (all (inr e))
      simpa [holeWord] using chain.infix (l₁ := holeWord (inr e)) ⟨p.flatMap holeWord, q.flatMap holeWord, by simp⟩
    have along (h : E ⊕ E) (l : List (E ⊕ E))
        (chain : ((h :: l).flatMap holeWord).IsChain fun a b => P (a.1, !a.2) ↔ P b) :
        ∀ h' ∈ h :: l, P (h', true) ↔ P (h, true) := by
      induction l generalizing h with
      | nil => simp [-Sum.forall]
      | cons h' l ih =>
        refine List.forall_mem_cons.2 ⟨.rfl, fun _ mem => (ih h' (chain.suffix ⟨holeWord h, rfl⟩) _ mem).trans ?_⟩
        rcases h with e | e <;> cases h' <;> simp [holeWord] at chain <;> grind
    obtain _ | ⟨h, l⟩ := l
    · exact fun a => nomatch all a.1
    have first (h' : E ⊕ E) := along h l chain h' (all h')
    have const : ∀ a, P a ↔ P (h, true) := by rintro ⟨e | e, _ | _⟩ <;> grind
    exact fun a b => (const b).2 ∘ (const a).1

variable [DecidableEq V] (sphere : E ⊕ E → V) (holes : List (E ⊕ E)) (spheres : List V)

/-- The loop around a neck, as a word. -/
def neckWord (v : V) : List ((E ⊕ E) × Bool) := (holes.filter (sphere · = v)).flatMap holeWord

/-- The loop around the puncture, as a word. -/
def rimWord : List ((E ⊕ E) × Bool) := spheres.flatMap (neckWord sphere holes)

/-- The loop around a neck or a hole, as a word. -/
def curveWord (k : V ⊕ E ⊕ E) : List ((E ⊕ E) × Bool) := k.elim (neckWord sphere holes) holeWord

private theorem mk_flatMap {α κ : Type} (l : List κ) (w : κ → List (α × Bool)) :
    mk (l.flatMap w) = (l.map fun k => mk (w k)).prod := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.flatMap_cons, ← mul_mk, ih, List.map_cons, List.prod_cons]

private theorem mk_holeWord (h : E ⊕ E) : mk (holeWord h) = hole h := by cases h <;> rfl

private theorem mk_neckWord (v : V) : mk (neckWord sphere holes v) = neck sphere holes v := by
  simp only [neckWord, mk_flatMap, mk_holeWord, neck]
  induction holes with
  | nil => rfl
  | cons h holes ih => by_cases mem : sphere h = v <;> simp [holeIn, mem, ih]

theorem mk_rimWord : mk (rimWord sphere holes spheres) = rim sphere holes spheres := by
  simp only [rimWord, mk_flatMap, mk_neckWord, rim]

theorem mk_curveWord (k : V ⊕ E ⊕ E) : mk (curveWord sphere holes k) = curve sphere holes k :=
  k.rec (mk_neckWord sphere holes) mk_holeWord

variable {holes spheres} in
/-- The loop around the puncture is a boundary word. -/
theorem isBoundaryWord_rimWord [Nonempty E] (nodup : holes.Nodup) (all : ∀ h, h ∈ holes) (nodup' : spheres.Nodup)
    (all' : ∀ v, v ∈ spheres) : IsBoundaryWord (rimWord sphere holes spheres) := by
  have := isBoundaryWord_flatMap (l := spheres.flatMap fun v => holes.filter (sphere · = v))
    (List.pairwise_flatMap.2 ⟨fun _ _ => nodup.filter _, nodup'.imp (by grind)⟩) fun h => by simp [all, all']
  rwa [List.flatMap_assoc] at this

end MappingClasses.Hardness

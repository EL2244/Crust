import BraidConjugacy.Algorithms.GrowSize
import BraidConjugacy.Braids.CompareFrames

/-!
# The frame of a list of loops

A list of simple loops determines a frame, whose tubes are the holes in their net. If a braid takes one list to another,
then it takes one frame to the other, and comparing the two frames finds such a braid. This is the counterpart, for
loops in the disc, of the paper's Theorem 8.10(b).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n : ℕ} {L L' : List LoopCode} {φ : Braid}

/-- The frame whose tubes are the holes in the net that the loops form. -/
def frameOf (n : ℕ) (L : List LoopCode) : Frame :=
  clocked (fun p : ℕ × List LoopCode => ∀ c ∈ p.2, IsLoop p.1 (loop c)) (fun p => grow p.1 p.2 p.1) (n, L)

@[polytime] theorem polyTime_frameOf : PolyTime fun p : ℕ × List LoopCode => frameOf p.1 p.2 := polyTime_clocked ..

theorem frameOf_eq (h : ∀ c ∈ L, IsLoop n (loop c)) : frameOf n L = grow n L n :=
  polyTimeOn_grow.clocked_eq (a := (n, L)) h

theorem valid_frameOf (h : ∀ c ∈ L, IsLoop n (loop c)) : (frameOf n L).Valid n := frameOf_eq h ▸ valid_grow h n

/-- **The braids that fix a list of loops are those that act inside the tubes of its frame.** -/
theorem inside_frameOf (h : ∀ c ∈ L, IsLoop n (loop c)) : (frameOf n L).inside n = fixing n (loopsOf L) :=
  frameOf_eq h ▸ inside_grow h

/-- The construction commutes with braids. -/
theorem carries_frameOf (h : ∀ c ∈ L, IsLoop n (loop c)) (hφ : φ ∈ Br 0 n) (hL : loopsOf L' = (φ • ·) '' loopsOf L) :
    Frame.Carries φ (frameOf n L) (frameOf n L') := by
  rw [frameOf_eq h, frameOf_eq (isLoop_of_image h hφ hL)]
  exact carries_grow h hφ hL n

/-- If `φ` carries one frame to another, then the quotient of their words differs from `φ` only inside the tubes. -/
theorem Frame.Carries.mem_inside {T T' : Frame} (h : Frame.Carries φ T T') (hφ : φ ∈ Br 0 n)
    (on : OnStrands 0 n (T'.1 ++ invRev T.1)) : φ⁻¹ * braid (T'.1 ++ invRev T.1) ∈ T.inside n :=
  Frame.mem_inside.2 ⟨mul_mem (inv_mem hφ) on.mem, fun j hj => by simp [mul_smul, ← h.loops j hj]⟩

theorem Frame.Carries.mapsTubes {T T' : Frame} (h : Frame.Carries φ T T') (hφ : φ ∈ Br 0 n) :
    Frame.MapsTubes n φ T T' := by
  refine ⟨hφ, fun p => ?_⟩
  rw [Frame.mem_inside, Frame.mem_inside, h.cuts, mul_mem_cancel_right (inv_mem hφ), mul_mem_cancel_left hφ]
  exact and_congr_right fun _ => forall₂_congr fun c hc => by simp [← h.loops c hc, mul_smul]

/-- A braid that takes the first list of loops to the second, if there is one. -/
def transport (n : ℕ) (L L' : List LoopCode) : Word := (frameOf n L').1 ++ invRev (frameOf n L).1

@[polytime] theorem polyTime_transport :
    PolyTime fun p : ℕ × List LoopCode × List LoopCode => transport p.1 p.2.1 p.2.2 := by polytime

theorem onStrands_transport (h : ∀ c ∈ L, IsLoop n (loop c)) (h' : ∀ c ∈ L', IsLoop n (loop c)) :
    OnStrands 0 n (transport n L L') :=
  onStrands_append.2 ⟨(valid_frameOf h').onStrands, onStrands_invRev.2 (valid_frameOf h).onStrands⟩

/-- **If some braid takes the first list to the second, then `transport` does the same to each loop.** -/
theorem transport_smul (h : ∀ c ∈ L, IsLoop n (loop c)) (hφ : φ ∈ Br 0 n) (hL : loopsOf L' = (φ • ·) '' loopsOf L) :
    ∀ x ∈ loopsOf L, braid (transport n L L') • x = φ • x := by
  have inside : φ⁻¹ * braid (transport n L L') ∈ (frameOf n L).inside n :=
    (carries_frameOf h hφ hL).mem_inside hφ (onStrands_transport h (isLoop_of_image h hφ hL))
  rw [inside_frameOf h] at inside
  exact fun x hx => inv_smul_eq_iff.1 ((mul_smul ..).symm.trans ((mem_fixing.1 inside).2 x hx))

end BraidConjugacy

import MappingClasses.Cutting.Strips
import MappingClasses.Compute.Lifts

/-!
# From a piece back to the surface

A walk in a piece becomes a walk in the surface when a strip is put in after each turn. In this way we find the central
edge that collapses to a given edge of the piece. The length of the walk is multiplied by at most the length of a strip,
which is our form of inequality (9.1) of note 000179 on braids.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity Equiv Triangulation

section
variable (T : Triangulation) (code : SystemCode)

/-- The walk in the surface that takes the turns `u` in central regions, beginning on the left of `e`. -/
def withStrips (e : Fin T.size) (u : Word Bool) : Word Bool :=
  u.transduce (fun e t => partner T code (T.rev (T.afterTurn e t)))
    (fun e t => ⟨[t]⟩ ++ strip T code (T.rev (T.afterTurn e t))) e

/-- The central edge over `G`, given the central edge `E` over `B`, if `G` lies beyond `B`. -/
def expandBeyond (E B G : Chord) : Chord := walkWord E (withStrips T code (T.under E.1 E.2) (turnWord B (apex G.1 G.2)))

open Classical in
/-- The central edge over `G`, given the central edge `E` over the edge from `∞` to `0`. -/
def expandEdge (E G : Chord) : Chord :=
  if Beyond ⊤ 0 G.1 G.2 then expandBeyond T code E (⊤, 0) G
  else if Beyond 0 ⊤ G.1 G.2 then expandBeyond T code (partnerEdge T code E) (0, ⊤) G
  else partnerEdge T code <|
    if Beyond ⊤ 0 G.2 G.1 then expandBeyond T code E (⊤, 0) (G.2, G.1)
    else expandBeyond T code (partnerEdge T code E) (0, ⊤) (G.2, G.1)

end

@[polytime] theorem polyTime_expandEdge :
    PolyTime fun a : Triangulation × SystemCode × Chord × Chord => expandEdge a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have : PolyTime fun a : Triangulation × SystemCode × Chord × Chord × Chord =>
    expandBeyond a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by polytime
  polytime

variable {T Y : Triangulation} {code : SystemCode} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {B E F G : Chord} {N : ℕ}

theorem length_withStrips_le (short : ∀ e, (strip T code e).toList.length < N) (e : Fin T.size) (u : List Bool) :
    (withStrips T code e ⟨u⟩).toList.length ≤ u.length * N := by
  induction u generalizing e with
  | nil => exact Nat.zero_le _
  | cons t u ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact List.length_append.trans_le (Nat.add_le_add (short _) (ih _))

variable (h : T.IsPiece R Y c) (tight : IsTight c)
include h tight

/-- The walk with strips ends at a central edge, and collapses to the walk in the piece. -/
theorem Central.withStrips (hE : Central c E) (u : List Bool)
    (hF : F = walkEdge E (withStrips T (T.systemCode R) (T.under E.1 E.2) ⟨u⟩).toList) :
    Central c F ∧ F.map c c = walkEdge (E.map c c) u := by
  induction u generalizing E with
  | nil => exact hF ▸ ⟨hE, rfl⟩
  | cons t u ih =>
    have farey := farey_turnEdge hE.farey t
    have side : Central c ((turnEdge E t).2, (turnEdge E t).1) := by
      cases t
      exacts [hE.next, by simpa only [nextEdge, turnEdge, hE.farey.triangle.rotate.apex_eq] using hE.next.next]
    have turn : turnEdge (E.map c c) t = (c (turnEdge E t).1, c (turnEdge E t).2) := by
      cases t <;> simp only [turnEdge, Prod.map, (hE.triangle tight).apex_eq]
    rw [walkEdge_cons, turn, ← (side.partner h).2]
    refine ih (side.partner h).1 ?_
    rw [under_partnerEdge side.farey, partnerEdge_eq side.farey, ← walkEdge_append, under_rev farey,
      T.under_turnEdge_eq hE.farey]
    exact hF

theorem central_expandBeyond (hE : Central c E ∧ E.map c c = B) (hG : Farey G.1 G.2) (beyond : Beyond B.1 B.2 G.1 G.2) :
    Central c (expandBeyond T (T.systemCode R) E B G) ∧ (expandBeyond T (T.systemCode R) E B G).map c c = G := by
  have hB : Farey B.1 B.2 := hE.2 ▸ (hE.1.triangle tight).farey
  obtain ⟨u, rfl⟩ := exists_walkEdge hB hG beyond
  rw [expandBeyond, ← walkApex, turnWord_walkApex hB, ← hE.2]
  exact hE.1.withStrips h tight u (walkWord_eq hE.1.farey _)

/-- `expandEdge` finds the central edge that collapses to `G`. -/
theorem central_expandEdge (hE : Central c E ∧ E.map c c = (⊤, 0)) (hG : Farey G.1 G.2) :
    Central c (expandEdge T (T.systemCode R) E G) ∧ (expandEdge T (T.systemCode R) E G).map c c = G := by
  have back {F : Chord} {u v : Cusp} (hF : Central c F ∧ F.map c c = (u, v)) :=
    (hF.1.partner h).imp_right (·.trans (congrArg Prod.swap hF.2))
  unfold expandEdge
  split_ifs with one two three
  · exact central_expandBeyond h tight hE hG one
  · exact central_expandBeyond h tight (back hE) hG two
  · exact back (central_expandBeyond h tight hE hG.symm three)
  · exact back (central_expandBeyond h tight (back hE) hG.symm
      ((((farey_base.beyond_cases hG).resolve_left one).resolve_left three).resolve_left two))

omit tight in
/-- A closed path of the piece moves the central edges as it moves their images. -/
theorem Central.embed (hE : Central c E) {δ : Perm Cusp} (hδ : δ ∈ Y.deck) :
    Central c (E.map (T.embed c δ) (T.embed c δ)) ∧ (E.map (T.embed c δ) (T.embed c δ)).map c c = (E.map c c).map δ δ :=
  have t := hE.farey.triangle.map (deck_le_modular (h.embed_mem hδ))
  have i := h.induces_embed hδ
  ⟨⟨t.farey, by simpa only [Prod.map, t.apex_eq, i _] using preservesOrder_of_mem hδ hE.ccw⟩, Prod.ext (i _) (i _)⟩

/-- Distances in the surface exceed those in the piece by a factor of at most about the length of a strip. -/
theorem Central.edgeDist_le (short : ∀ e, (strip T (T.systemCode R) e).toList.length < N) (hE : Central c E)
    (hF : Central c F) : edgeDist E F ≤ (edgeDist (E.map c c) (F.map c c) + 2) * N := by
  have turn {E B : Chord} (hE : Central c E) (same : B = E.map c c ∨ B = (E.map c c).swap) :
      ∃ E', Central c E' ∧ E'.map c c = B ∧ edgeDist E E' ≤ N := by
    obtain rfl | rfl := same
    · exact ⟨E, hE, rfl, by simp [edgeDist_self]⟩
    · refine ⟨_, (hE.partner h).1, (hE.partner h).2, ?_⟩
      rw [partnerEdge_eq hE.farey, ← edgeDist_swap_left]
      exact (edgeDist_walkEdge hE.farey.symm _).trans_le (short _).le
  obtain ⟨B, u, start, finish, length⟩ :=
    exists_walkEdge_length (E := E.map c c) (F := F.map c c) (hE.triangle tight).farey (hF.triangle tight).farey
  obtain ⟨E', hE', rfl, first⟩ := turn hE start
  obtain ⟨F', hF', image, last⟩ := turn hF finish
  obtain ⟨central, walk⟩ := hE'.withStrips h tight u rfl
  have middle : edgeDist E' F' ≤ u.length * N := by
    rw [← central.unique h tight hF' (walk.trans image.symm), edgeDist_walkEdge hE'.farey]
    exact length_withStrips_le short _ u
  have := edgeDist_triangle hE.farey hE'.farey hF.farey
  have := edgeDist_triangle hE'.farey hF'.farey hF.farey
  rw [edgeDist_comm hF.farey hF'.farey] at last
  rw [← length, Nat.add_mul]
  omega

end MappingClasses.Cutting

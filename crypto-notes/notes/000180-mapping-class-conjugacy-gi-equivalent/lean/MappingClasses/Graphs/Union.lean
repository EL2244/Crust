import MappingClasses.Graphs.Ends
import MappingClasses.Pieces.Iterate

/-!
# The pieces of two dissections together

We compute the first-return maps of a dissection, and then put the ends of two dissections on one list. To treat the two
alike, we call them `B true` and `B false`.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Dissection

/-! ## First-return maps -/

@[polytime] theorem polyTime_period : PolyTime fun p : Σ D : Dissection, Fin D.count => p.1.period p.2 := by
  have returns (p : Σ D : Dissection, Fin D.count) : ∃ n, 0 < n ∧ (p.1.next ^ n) p.2 = p.2 :=
    ⟨_, (p.1.isLeast_period p.2).1⟩
  have eq (p : Σ D : Dissection, Fin D.count) : p.1.period p.2 = Nat.find (returns p) :=
    (p.1.isLeast_period p.2).unique (Nat.isLeast_find _)
  simp only [eq]
  obtain ⟨c, small⟩ : PBound enc fun p : Σ D : Dissection, Fin D.count => p.1.count := PTime.pbound (by polytime)
  exact (PTime.find returns (by polytime) ⟨c, fun p => (eq p).ge.trans ((p.1.period_le p.2).trans (small p))⟩).polyTime

/-- The first-return map of a piece can be computed, as the product of the maps along its orbit. -/
theorem canFind_firstReturn :
    CanFind (fun p : Σ D : Dissection, Fin D.count => p.1.Valid) fun p (g : Lift) => g = p.1.firstReturn p.2 := by
  let factors (D : Dissection) (i : Fin D.count) (n : ℕ) := (List.range n).reverse.map fun k => D.map ((D.next ^ k) i)
  have prod (D : Dissection) (i : Fin D.count) (n : ℕ) : (factors D i n).prod = D.iterate i n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [factors, iterate_succ, ← ih, List.range_succ]
  refine .of_ptime (f := fun p => (factors p.1.1 p.1.2 (p.1.1.period p.1.2)).prod) ?_ fun p => prod ..
  refine ptime_prod_of_isLift (n := fun p => Finset.univ.sup fun i => (p.1.1.piece i).size)
    (by dsimp only [factors]; polytime) (by polytime) fun ⟨⟨D, i⟩, valid⟩ => ?_
  refine ⟨fun k => D.piece ((D.next ^ (D.period i - k)) i),
    fun _ => Finset.le_sup (f := fun i => (D.piece i).size) (Finset.mem_univ _), fun k lt => ?_⟩
  have shift : D.period i - k = D.period i - (k + 1) + 1 := by simp [factors] at lt; omega
  simpa [factors, shift, pow_succ', Nat.sub_sub, Nat.add_comm 1] using
    valid.isLift ((D.next ^ (D.period i - (k + 1))) i)

/-- The powers of the class move the ends as their restrictions to the pieces do. -/
theorem Valid.puncture_iterate {D : Dissection} (h : D.Valid) (x : Fin D.ends) (n : ℕ) : D.puncture ((D.act ^ n) x) =
    (D.piece ((D.next ^ n) (D.pieceOf x))).puncture ((D.iterate (D.pieceOf x) n).1 (D.cusp x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [puncture, h.pieceOf_act_pow] at ih
    rw [pow_succ', pow_succ', Perm.mul_apply, h.puncture_act, h.pieceOf_act_pow]
    exact (h.isLift _).puncture_eq_iff.2 ih

/-! ## One list of ends -/

variable {B : Bool → Dissection} {n : ℕ} (ε : (Σ b, Fin (B b).ends) ≃ Fin n)

/-- The ends of both dissections, numbered by `ε`. The pieces of the first get odd numbers, and those of the second get
even ones. -/
def union : Ends n where
  piece u := 2 * (B (ε.symm u).1).pieceOf (ε.symm u).2 + if (ε.symm u).1 then 1 else 0
  surface u := (B (ε.symm u).1).piece ((B (ε.symm u).1).pieceOf (ε.symm u).2)
  map u := canFind_firstReturn.run ⟨B (ε.symm u).1, (B (ε.symm u).1).pieceOf (ε.symm u).2⟩
  cusp u := (B (ε.symm u).1).cusp (ε.symm u).2

variable {ε} {b c : Bool} {x y : Fin (B b).ends} {z : Fin (B c).ends}

theorem union_piece : (union ε).piece (ε ⟨b, x⟩) = 2 * (B b).pieceOf x + if b then 1 else 0 := by
  dsimp only [union]; rw [symm_apply_apply]

theorem union_surface : (union ε).surface (ε ⟨b, x⟩) = (B b).piece ((B b).pieceOf x) := by
  dsimp only [union]; rw [symm_apply_apply]

theorem union_cusp : (union ε).cusp (ε ⟨b, x⟩) = (B b).cusp x := by
  dsimp only [union]; rw [symm_apply_apply]

theorem union_map (h : (B b).Valid) : (union ε).map (ε ⟨b, x⟩) = (B b).firstReturn ((B b).pieceOf x) := by
  dsimp only [union]; rw [symm_apply_apply]
  exact canFind_firstReturn.spec ⟨B b, _⟩ h

theorem eq_of_union_piece_eq (same : (union ε).piece (ε ⟨c, z⟩) = (union ε).piece (ε ⟨b, y⟩)) : c = b := by
  rw [union_piece, union_piece] at same
  cases b <;> cases c <;> simp at same ⊢ <;> omega

theorem union_piece_eq_iff :
    (union ε).piece (ε ⟨b, x⟩) = (union ε).piece (ε ⟨b, y⟩) ↔ (B b).pieceOf x = (B b).pieceOf y := by
  rw [union_piece, union_piece, Fin.ext_iff]
  omega

/-- The ends of a piece all belong to its own dissection. -/
theorem exists_of_union_piece_eq {u : Fin n} (same : (union ε).piece u = (union ε).piece (ε ⟨b, y⟩)) :
    ∃ x, (B b).pieceOf x = (B b).pieceOf y ∧ u = ε ⟨b, x⟩ := by
  obtain ⟨⟨c, x⟩, rfl⟩ := ε.surjective u
  obtain rfl := eq_of_union_piece_eq same
  exact ⟨x, union_piece_eq_iff.1 same, rfl⟩

theorem union_under_iff {p : Cusp} : (union ε).Under (ε ⟨b, y⟩) p (ε ⟨b, x⟩) ↔
    (B b).pieceOf x = (B b).pieceOf y ∧ (B b).puncture x = ((B b).piece ((B b).pieceOf y)).puncture p := by
  rw [Ends.Under, union_piece_eq_iff, union_surface, union_cusp, puncture]
  exact and_congr_right fun same => by rw [same]

theorem union_valid (h : ∀ b, ∃ g, (B b).IsCanonical g) : (union ε).Valid := by
  choose _ h using h
  have valid (b : Bool) := (h b).toValid
  have same {u v : Fin n} (same : (union ε).piece u = (union ε).piece v) :
      (union ε).surface u = (union ε).surface v ∧ (union ε).map u = (union ε).map v := by
    obtain ⟨⟨b, y⟩, rfl⟩ := ε.surjective v
    obtain ⟨x, eq, rfl⟩ := exists_of_union_piece_eq same
    simp only [union_surface, union_map (valid b), eq, and_self]
  refine ⟨fun e => (same e).1, fun e => (same e).2, fun u => ?_, fun u => ?_, fun u p => ?_⟩ <;>
    obtain ⟨⟨b, y⟩, rfl⟩ := ε.surjective u
  · simpa only [union_surface, union_map (valid b)] using (valid b).isLift_firstReturn _
  · simpa only [union_surface, union_map (valid b)] using (h b).types _
  · obtain ⟨x, under, unique⟩ := (valid b).existsUnique_end ((B b).pieceOf y) p
    refine ⟨_, union_under_iff.2 under, fun u under => ?_⟩
    obtain ⟨z, -, rfl⟩ := exists_of_union_piece_eq under.1
    rw [unique z (union_under_iff.1 under)]

/-- The sets `Iso(Y, Z)` are the same in the new numbering. -/
theorem union_iso_iff (h : ∀ b, ∃ g, (B b).IsCanonical g) {ω : Fin n → Fin n} {η : Fin (B b).ends → Fin (B c).ends}
    (agree : ∀ x, ω (ε ⟨b, x⟩) = ε ⟨c, η x⟩) :
    (union ε).Iso (ε ⟨b, y⟩) (ω (ε ⟨b, y⟩)) ω ↔ (B b).Iso (B c) ((B b).pieceOf y) ((B c).pieceOf (η y)) η := by
  have valid (b : Bool) := (h b).choose_spec.toValid
  refine exists_congr fun ψ => (and_congr_right fun conj => (union_valid h).induces_iff conj.isLift).trans ?_
  rw [agree, union_surface, union_surface, union_map (valid b), union_map (valid c)]
  refine and_congr_right' ⟨fun all x same => ?_, fun all u same => ?_⟩
  · simpa only [agree, union_cusp, union_under_iff] using all _ (union_piece_eq_iff.2 same)
  · obtain ⟨x, eq, rfl⟩ := exists_of_union_piece_eq same
    simpa only [agree, union_cusp, union_under_iff] using all x eq

end Dissection

end MappingClasses

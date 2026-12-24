import MappingClasses.Graphs.Union
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Computing the diagram

The diagram of two dissections with periodic and pseudo-Anosov pieces is valid, its two halves match exactly when the
dissections do, and it can be computed in polynomial time. After `Ends`, this is only a matter of renumbering.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Dissection

variable {B : Bool → Dissection} {n : ℕ} (ε : (Σ b, Fin (B b).ends) ≃ Fin n)

/-- The diagram of the dissections `B true` and `B false`, with their ends numbered by `ε`. -/
abbrev diagram : Diagram where
  size := n
  first u := (ε.symm u).1
  piece := (union ε).piece
  period u := (B (ε.symm u).1).period ((B (ε.symm u).1).pieceOf (ε.symm u).2)
  act := ε.permCongr (sigmaCongrRight fun b => (B b).act)
  opp u := ε ⟨(ε.symm u).1, (B (ε.symm u).1).opp (ε.symm u).2⟩
  screw u := (B (ε.symm u).1).screw (ε.symm u).2
  type := (union ε).type
  cosets := (union ε).cosets

variable {ε} {b : Bool} {x : Fin (B b).ends}

theorem diagram_first : (diagram ε).first (ε ⟨b, x⟩) = b := by
  dsimp only; rw [symm_apply_apply]

theorem diagram_period : (diagram ε).period (ε ⟨b, x⟩) = (B b).period ((B b).pieceOf x) := by
  dsimp only; rw [symm_apply_apply]

theorem diagram_opp : (diagram ε).opp (ε ⟨b, x⟩) = ε ⟨b, (B b).opp x⟩ := by
  dsimp only; rw [symm_apply_apply]

theorem diagram_screw : (diagram ε).screw (ε ⟨b, x⟩) = (B b).screw x := by
  dsimp only; rw [symm_apply_apply]

theorem diagram_act : (diagram ε).act (ε ⟨b, x⟩) = ε ⟨b, (B b).act x⟩ := by
  rw [permCongr_apply, symm_apply_apply]; rfl

theorem diagram_act_pow (k : ℕ) : ((diagram ε).act ^ k) (ε ⟨b, x⟩) = ε ⟨b, ((B b).act ^ k) x⟩ :=
  (Function.Semiconj.iterate_right (f := fun x => ε ⟨b, x⟩) (fun _ => diagram_act.symm) k x).symm

theorem diagram_connected (h : (B b).Valid) (x y : Fin (B b).ends) :
    Relation.ReflTransGen (fun u v => (union ε).piece u = (union ε).piece v ∨ (diagram ε).opp u = v)
      (ε ⟨b, x⟩) (ε ⟨b, y⟩) := by
  have path := h.connected ((B b).pieceOf x) ((B b).pieceOf y)
  generalize last : (B b).pieceOf y = j at path
  induction path generalizing y with
  | refl => exact .single (.inl (union_piece_eq_iff.2 last.symm))
  | tail _ step ih =>
    obtain ⟨z, near, far⟩ := step
    exact ((ih z near).tail (.inr diagram_opp)).tail (.inl (union_piece_eq_iff.2 (far.trans last.symm)))

theorem diagram_bettiLE {g : ℕ} (h : (B true).IsCanonical g) : (diagram ε).BettiLE g := by
  refine le_trans (Nat.add_le_add_right ?_ 2) (h.betti.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ?_ g)))
  · refine Finset.card_le_card_of_surjOn (fun x => ε ⟨true, x⟩) fun u mem => ?_
    obtain ⟨⟨b, x⟩, rfl⟩ := ε.surjective u
    obtain ⟨-, first, side⟩ := Finset.mem_filter.1 mem
    obtain rfl := diagram_first.symm.trans first
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, fun eq => side (by rw [diagram_opp, eq])⟩, rfl⟩
  · refine (Finset.card_fin _).ge.trans
      (Finset.card_le_card_of_injOn (2 * ·.val + 1) (fun i _ => ?_) fun i _ j _ eq => Fin.ext (by simpa using eq))
    obtain ⟨x, rfl⟩ := h.toValid.pieceOf_surjective i
    exact Finset.mem_image.2 ⟨ε ⟨true, x⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, diagram_first⟩, union_piece⟩

variable (h : ∀ b, ∃ g, (B b).IsCanonical g)
include h

theorem diagram_describes : (diagram ε).Describes (union ε) := by
  refine ⟨union_valid h, rfl, rfl, rfl, fun u => ?_⟩
  obtain ⟨⟨b, x⟩, rfl⟩ := ε.surjective u
  have valid := (h b).choose_spec.toValid
  rw [Diagram.ret, diagram_period, diagram_act_pow, union_under_iff, union_map valid, union_cusp,
    valid.puncture_iterate, valid.pieceOf_act_pow, next_pow_period]
  exact ⟨rfl, rfl⟩

/-- The diagram is valid. Its sets `Iso(Y, Z)` form a groupoid because conjugators do. -/
theorem diagram_valid : (diagram ε).Valid :=
  have valid (b : Bool) := (h b).choose_spec.toValid
  have ends := union_valid (ε := ε) h
  have iso {y ω} := (diagram_describes (ε := ε) h).iso_iff (y := y) (ω := ω)
  have all {P : Fin n → Prop} (k : ∀ b x, P (ε ⟨b, x⟩)) : ∀ u, P u := ε.surjective.forall.2 fun x => k x.1 x.2
  { first_eq := fun {u v} same => by
      obtain ⟨⟨b, y⟩, rfl⟩ := ε.surjective v
      obtain ⟨x, -, rfl⟩ := exists_of_union_piece_eq same
      rw [diagram_first, diagram_first]
    first_act := all fun b x => by rw [diagram_act, diagram_first, diagram_first]
    first_opp := all fun b x => by rw [diagram_opp, diagram_first, diagram_first]
    piece_act := all fun b x => all fun c y => by
      rw [diagram_act, diagram_act]
      obtain rfl | ne := eq_or_ne b c
      · simp only [union_piece_eq_iff, (valid b).pieceOf_act, (B b).next.apply_eq_iff_eq]
      · exact iff_of_false (mt eq_of_union_piece_eq ne) (mt eq_of_union_piece_eq ne)
    isLeast_period := all fun b x => by
      rw [diagram_period]
      convert (B b).isLeast_period ((B b).pieceOf x) using 4
      rw [diagram_act_pow, ← (valid b).pieceOf_act_pow]
      exact union_piece_eq_iff
    opp_opp := all fun b x => by rw [diagram_opp (x := x), diagram_opp, (valid b).opp_opp]
    opp_act := all fun b x => by rw [diagram_act, diagram_opp, diagram_opp, diagram_act, (valid b).opp_act]
    screw_opp := all fun b x => by rw [diagram_opp, diagram_screw, diagram_screw, (valid b).screw_opp]
    screw_act := all fun b x => by rw [diagram_act, diagram_screw, diagram_screw, (valid b).screw_act]
    connected := all fun b x => all fun c y same => by
      obtain rfl : b = c := by rwa [diagram_first, diagram_first] at same
      exact diagram_connected (valid b) x y
    iso_of_mem := fun rigid mem => iso.2 (ends.iso_of_mem_cosets rigid mem)
    iso_of_piece_eq := fun same k => iso.2 ((ends.iso_congr same (k.bijOn.mapsTo same)).2 (iso.1 k))
    iso_act := all fun b y => iso.2 <| (union_iso_iff h fun _ => diagram_act).2 <| (valid b).pieceOf_act y ▸
      ⟨_, (valid b).conjugates_map _, fun x same => same ▸ ⟨(valid b).pieceOf_act x, (valid b).puncture_act x⟩⟩
    iso_comp := fun k k' => iso.2 ((iso.1 k).trans (iso.1 k'))
    iso_inv := fun {y _} k =>
      let ⟨ω', back, inverse⟩ := ends.iso_inv (iso.1 k)
      ⟨ω', iso.2 (by rwa [inverse y rfl]), inverse⟩ }

/-- The conditions of Lemma 7.7 are the same in the new numbering. -/
theorem isMatching_iff_fits {ω : Fin n → Fin n} {η : Fin (B true).ends ≃ Fin (B false).ends}
    (agree : ∀ x, ω (ε ⟨true, x⟩) = ε ⟨false, η x⟩) :
    (B true).IsMatching (B false) η ↔ ∀ x, (diagram ε).Fits ω (ε ⟨true, x⟩) := by
  have iso (x) := (diagram_describes h).iso_iff.trans (union_iso_iff (y := x) h agree)
  refine ⟨fun m x => ⟨?_, ?_, ?_, (iso x).2 ?_⟩, fun fits => ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun i => ?_⟩⟩
  · rw [diagram_act, agree, agree, diagram_act, m.act]
  · rw [diagram_opp, agree, agree, diagram_opp, m.opp]
  · rw [agree, diagram_screw, diagram_screw, m.screw]
  · obtain ⟨j, ψ, conj, induces⟩ := m.iso ((B true).pieceOf x)
    exact (induces x rfl).1 ▸ ⟨ψ, conj, induces⟩
  · have := (fits x).act
    rw [diagram_act, agree, agree, diagram_act] at this
    simpa using this
  · have := (fits x).opp
    rw [diagram_opp, agree, agree, diagram_opp] at this
    simpa using this
  · have := (fits x).screw
    rwa [agree, diagram_screw, diagram_screw] at this
  · obtain ⟨x, rfl⟩ := (h true).choose_spec.toValid.pieceOf_surjective i
    exact ⟨_, (iso x).1 (fits x).iso⟩

/-- The two dissections match if and only if the two halves of their diagram do. -/
theorem diagram_matches_iff : (B true).Matches (B false) ↔ (diagram ε).Matches := by
  have side (b : Bool) : {u | (diagram ε).first u = b} = Set.range fun x => ε ⟨b, x⟩ := by
    refine Set.ext fun u => ⟨?_, fun ⟨x, eq⟩ => eq ▸ diagram_first⟩
    rintro rfl
    exact ⟨(ε.symm u).2, ε.apply_symm_apply u⟩
  have bijOn {ω : Fin n → Fin n} {η : Fin (B true).ends → Fin (B false).ends}
      (agree : ∀ x, ω (ε ⟨true, x⟩) = ε ⟨false, η x⟩) :
      Set.BijOn ω {u | (diagram ε).first u = true} {u | (diagram ε).first u = false} ↔ η.Bijective := by
    rw [side, side]
    simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn, Set.subset_def, Function.Bijective, Function.Injective,
      Function.Surjective, agree]
  refine ⟨fun ⟨η, matching⟩ => ?_, fun ⟨ω, bij, fits⟩ => ?_⟩
  · obtain ⟨ω, agree⟩ : ∃ ω : Fin n → Fin n, ∀ x, ω (ε ⟨true, x⟩) = ε ⟨false, η x⟩ :=
      ⟨fun u => match ε.symm u with | ⟨true, x⟩ => ε ⟨false, η x⟩ | ⟨false, _⟩ => u, by simp⟩
    refine ⟨ω, (bijOn agree).2 η.bijective, fun u first => ?_⟩
    obtain ⟨x, rfl⟩ := (side true).subset first
    exact (isMatching_iff_fits h agree).1 matching x
  · choose η agree using fun x => (side false).subset (bij.mapsTo (x := ε ⟨true, x⟩) diagram_first)
    replace agree (x) := (agree x).symm
    exact ⟨.ofBijective η ((bijOn agree).1 bij), (isMatching_iff_fits h agree).2 fun x => fits _ diagram_first⟩

end Dissection

/-- The types and the cosets of a diagram can be computed from its pieces. -/
private theorem ptime_diagram {A : Type} {e : A → Tree} {n : A → ℕ} {E : ∀ a, Ends (n a)}
    {first : ∀ a, Fin (n a) → Bool} {period : ∀ a, Fin (n a) → ℕ} {act : ∀ a, Perm (Fin (n a))}
    {opp : ∀ a, Fin (n a) → Fin (n a)} {screw : ∀ a, Fin (n a) → Binary ℚ} (hn : PTime e n) (hE : PTime e E)
    (hfirst : PTime e first) (hperiod : PTime e period) (hact : PTime e act) (hopp : PTime e opp)
    (hscrew : PTime e screw) : PTime e fun a =>
      Diagram.mk (n a) (first a) (E a).piece (period a) (act a) (opp a) (screw a) (E a).type (E a).cosets := by
  have piece : PTime e fun a => (E a).piece := by polytime
  have found : PTime e fun a => ((E a).type, (E a).cosets) := by polytime
  exact (hn.pair <| hfirst.pair <| piece.pair <| hperiod.pair <| hact.pair <| hopp.pair <| hscrew.pair found :)

open Dissection in
/-- The diagram of two dissections can be computed. -/
theorem canFind_diagram :
    CanFind (fun ((D, D') : Dissection × Dissection) => (∃ g, D.IsCanonical g) ∧ ∃ g, D'.IsCanonical g)
      fun (D, D') (Δ : Diagram) => Δ.Valid ∧ (D.Matches D' ↔ Δ.Matches) ∧ ∀ g, D.IsCanonical g → Δ.BettiLE g := by
  obtain ⟨ε, there, back⟩ :=
    Listed.exists_equivFin (e := enc) (ι := fun B : Bool → Dissection => Σ b, Fin (B b).ends) (by polytime)
  -- The action is written down as its table.
  have act : PTime enc fun B u => ε B ⟨((ε B).symm u).1, (B ((ε B).symm u).1).act ((ε B).symm u).2⟩ := by polytime
  have fast : PolyTime fun B => diagram (ε B) := PTime.polyTime <|
    ptime_diagram (E := fun B => union (ε B)) (by polytime) (by polytime) (by polytime) (by polytime) act (by polytime)
      (by polytime)
  refine ⟨_, (fast.call (x := fun (p : Dissection × Dissection) b => if b then p.1 else p.2) (by polytime)).polyTime,
    fun (D, D') ⟨first, second⟩ => ?_⟩
  have h : ∀ b : Bool, ∃ g, (if b then D else D').IsCanonical g := Bool.forall_bool.2 ⟨second, first⟩
  exact ⟨diagram_valid h, diagram_matches_iff h, fun _ => diagram_bettiLE (B := fun b => if b then D else D')⟩

end MappingClasses

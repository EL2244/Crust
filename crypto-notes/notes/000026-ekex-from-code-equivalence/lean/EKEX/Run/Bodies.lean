import EKEX.Run.Chart
import EKEX.Run.Answer

/-! # A uniform header and body give a uniform code

So a new code of Alice's is like a relayed one: it is uniform, and its body is drawn from it. -/

noncomputable section
namespace EKEX.Schedule
open Run Chart
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p]

/-- Entry `k` of a padded body. -/
def entry (β : S.Body r p) (k : ℕ) : ZMod p :=
  if h : k / 2 < S.bodyLength r then (if k % 2 = 0 then (β ⟨k / 2, h⟩).1 else (β ⟨k / 2, h⟩).2) else 0

theorem entry_add (β γ : S.Body r p) (k : ℕ) : S.entry r (β + γ) k = S.entry r β k + S.entry r γ k := by
  unfold entry; split_ifs <;> simp

/-- A body without its padding. -/
def unpad : S.Body r p →+ (Slot (S.headerLength r) (S.hullDim r - 24) → ZMod p) :=
  AddMonoidHom.mk' (fun β s => S.entry r β (Slot.place s)) fun β γ => funext fun _ => S.entry_add r β γ _

def pad (c : Slot (S.headerLength r) (S.hullDim r - 24) → ZMod p) : S.Body r p :=
  fun k => (Function.extend Slot.place c 0 (2 * k), Function.extend Slot.place c 0 (2 * k + 1))

theorem unpad_pad (c : Slot _ _ → ZMod p) : S.unpad r (S.pad r c) = c := by
  ext s
  have := s.place_lt s.1.1.2
  refine Eq.trans ((dite_eq_left (by unfold bodyLength; omega)).trans ?_) (Slot.place_injective.extend_apply c 0 s)
  split_ifs <;> exact congrArg (Function.extend Slot.place c 0) (by dsimp only; omega)

variable {S r} (sized : S.Sized r)
include sized

theorem Sized.card : Fintype.card (S.Coord r) = S.headerLength r + 2 * (S.hullDim r - 24) := by
  have := sized.2.1
  simp only [Fintype.card_sum, Fintype.card_fin, headerLength, hullDim, length] at this ⊢
  omega

/-- The hull of a code, with its last coordinates arranged in pairs. -/
def Sized.hull (C : Code p (S.Coord r)) : Code p ((Fin (S.hullDim r - 24) × Bool) ⊕ Fin (S.headerLength r)) :=
  (ofHull (S.excess r) C).restrict (split sized.card).symm

theorem Sized.decode_eq (Z) (β : S.Body r p) :
    S.decode r Z β = ofHull (S.excess r) ((lift Z (matrices Z (S.entry r β) _)).restrict (split sized.card)) :=
  congrArg (ofHull (S.excess r)) (code_eq Z (S.entry r β) sized.card)

theorem Sized.hull_decode (Z) (β : S.Body r p) : sized.hull (S.decode r Z β) = lift Z (matrices Z (S.entry r β) _) := by
  rw [sized.decode_eq, Sized.hull, ofHull_ofHull, restrict_symm]

theorem Sized.header_long : 2 * 24 ≤ Fintype.card (Fin (S.headerLength r)) := by
  have := sized.2.1
  rw [Fintype.card_fin]
  simp only [headerLength, hullDim] at this ⊢
  omega

theorem Sized.close_decode :
    Close slip ((randomCode p (Fin (S.headerLength r)) 24).bind fun Z => law (S.decode r Z)) (codeLaw p (S.Coord r) (S.excess r)) := by
  have large := sized.2.1
  have close := close_lift (g := S.hullDim r - 24) (fun Z (β : S.Body r p) => matrices Z (S.entry r β) _) le_rfl
    sized.header_long (by omega) (fun _ _ => reduced_matrices ..) fun Z t hZ ht =>
      (Law.pr_congr _ fun β => matrices_eq_iff hZ.2 ht).trans <|
        (pr_unif_comp (law_of_surjective (S.unpad r) fun c => ⟨_, S.unpad_pad r c⟩) (· = entries Z t)).trans (mass_unif' _)
  have := (close.map fun X => X.restrict (split sized.card)).map (ofHull (S.excess r))
  rw [randomCode_restrict, show 24 + (S.hullDim r - 24) = (Fintype.card (S.Coord r) - (S.excess r).natAbs) / 2 by
    simp only [Fintype.card_sum, Fintype.card_fin, hullDim, length] at large ⊢; omega] at this
  simpa only [Law.bind_map, law_map, ← sized.decode_eq, codeLaw] using this

/-- **A new code is uniform, and its body is the body of that code.** -/
theorem Sized.close_fresh :
    Close slip ((unif (S.Body r p)).bind fun β => (randomCode p _ 24).map fun Z => (β, S.decode r Z β))
      ((codeLaw p (S.Coord r) (S.excess r)).bind fun C => (S.bodyOf r C).map fun β => (β, C)) := by
  refine Eq.subst (motive := fun μ => Close slip μ _) ?_ (sized.close_decode.bind_left _)
  obtain ⟨Z₀, h₀⟩ := exists_code (p := p) sized.header_long
  have both : (randomCode p (Fin (S.headerLength r)) 24).prod (unif (S.Body r p)) = uniformOn fun x => SelfOrthogonal 24 x.1 ∧ True := by
    rw [← uniformOn_of_all (P := fun _ => True) fun _ => trivial]
    exact uniformOn_prod ⟨Z₀, h₀⟩ ⟨0, trivial⟩
  rw [show ((unif (S.Body r p)).bind fun β => (randomCode p _ 24).map fun Z => (β, S.decode r Z β)) =
    ((randomCode p _ 24).prod (unif _)).map fun x => (x.2, S.decode r x.1 x.2) from Law.bind_comm ..]
  show (((randomCode p _ 24).prod (unif _)).map fun x => S.decode r x.1 x.2).bind _ = _
  rw [both]
  conv_rhs => rw [uniformOn_fibers ⟨(Z₀, 0), h₀, trivial⟩ fun x => S.decode r x.1 x.2, Law.bind_map]
  refine Law.bind_congr_support _ fun C hC => ?_
  have some : ∃ x : _ × S.Body r p, (SelfOrthogonal 24 x.1 ∧ True) ∧ S.decode r x.1 x.2 = C :=
    (Law.mem_support_map.1 hC).imp fun x h => ⟨(mem_support_uniformOn ⟨(Z₀, 0), h₀, trivial⟩).1 h.1, h.2⟩
  rw [bodyOf, ← uniformOn_map (f := Prod.snd) some (by simp) fun x y hx hy e => Prod.ext ?_ e, Law.map_map]
  · exact Law.map_congr_support _ fun x hx => by rw [((mem_support_uniformOn some).1 hx).2]
  · simpa [sized.hull_decode] using congrArg (fun C => reduce (sized.hull C)) (hx.2.trans hy.2.symm)

open Classical in
/-- How the body of a code is computed. It takes its padding from `β`. -/
def Sized.body (C : Code p (S.Coord r)) (β : S.Body r p) : S.Body r p :=
  let Z := reduce (sized.hull C)
  let γ := β + S.pad r (entries Z (matricesOf (sized.hull C)) - S.unpad r β)
  if SelfOrthogonal 24 Z ∧ S.decode r Z γ = C then γ else 0

theorem Sized.bodyOf_eq (C : Code p (S.Coord r)) : S.bodyOf r C = law (sized.body C) := by
  by_cases some : ∃ β Z, SelfOrthogonal 24 Z ∧ S.decode r Z β = C
  swap
  · exact (uniformOn_of_not some).trans ((law_congr fun β => ite_eq_right fun h => some ⟨_, _, h⟩).trans (law_const _)).symm
  obtain ⟨β₀, Z, hZ, rfl⟩ := some
  have ht := reduced_matrices (g := S.hullDim r - 24) Z (S.entry r β₀)
  have read : S.unpad r β₀ = entries Z (matrices Z (S.entry r β₀) _) := (matrices_eq_iff hZ.2 ht).1 rfl
  have same (β) (h : S.unpad r β = S.unpad r β₀) : S.decode r Z β = S.decode r Z β₀ := by
    rw [sized.decode_eq, sized.decode_eq, (matrices_eq_iff (body := S.entry r β) hZ.2 ht).2 (h.trans read)]
  have only (β Z') (h : S.decode r Z' β = S.decode r Z β₀) : S.unpad r β = S.unpad r β₀ := by
    have e := congrArg sized.hull h
    rw [sized.hull_decode, sized.hull_decode] at e
    obtain rfl : Z' = Z := by simpa using congrArg reduce e
    exact ((matrices_eq_iff hZ.2 ht).1 (lift_injective hZ (reduced_matrices ..) ht e)).trans read.symm
  have fits (β) := same (β + S.pad r (S.unpad r β₀ - S.unpad r β)) (by rw [map_add, unpad_pad, add_sub_cancel])
  have body (β) : sized.body (S.decode r Z β₀) β = β + S.pad r (S.unpad r β₀ - S.unpad r β) := by
    simp only [Sized.body, sized.hull_decode, reduce_lift, matricesOf_lift hZ ht, ← read, fits, hZ, and_self, ite_true]
  rw [law_congr body]
  refine (eq_uniformOn (fun γ h => ?_) fun γ γ' ⟨_, _, h⟩ ⟨_, _, h'⟩ => ?_).symm
  · obtain ⟨β, rfl⟩ := mem_support_law.1 h
    exact ⟨Z, hZ, fits β⟩
  · rw [Law.mass_def, Law.mass_def, pr_law, pr_law, ← pr_unif_comp (law_add_left (γ - γ'))]
    refine Law.pr_congr _ fun β => ?_
    rw [map_add, map_sub, only _ _ h, only _ _ h', sub_self, zero_add, add_assoc, sub_add, sub_eq_self, sub_eq_zero, eq_comm]

end EKEX.Schedule

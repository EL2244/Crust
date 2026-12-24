import KeysThatCompose.Background.Groups

/-!
# The hypotheses on groups can be met

The one-time pad is a cipher whose keys commute. It has everything but the hardness that Corollary 7.4 asks of a
solvable group, and that Corollary 6.3 asks of a nilpotent one.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

/-- A pad says, for each bit, whether to flip it. -/
abbrev Pad (n : ℕ) : Type := Fin n → Equiv.Perm F2

def oneTimePad (n : ℕ) : Cipher (Pad n) where
  length := n
  blocks := .univ
  action := { smul g x := ⟨fun i => g i (x.1 i), trivial⟩, one_smul _ := rfl, mul_smul _ _ _ := rfl }

theorem isEfficient_oneTimePad : Cipher.IsEfficient oneTimePad where
  length := PTime.self.polyTime
  encrypt := efficient_iff.2 <|
    show PTime (ext enc fun n => Pad n × {x : Str n // x ∈ Set.univ}) fun p i => p.2.1 i (p.2.2.1 i) by ptime

theorem efficientGroups_pad : EfficientGroups Pad :=
  have h : PGroup enc Pad := .pi (by ptime) (.perm (.const F2))
  ⟨Protocol.short_iff_bounded.2 h.bounded, efficient_iff.2 h.mul, efficient_iff.2 h.inv⟩

theorem pads_commute (n : ℕ) : derivedSeries (Pad n) 1 = ⊥ ∧ (⊤ : Subgroup (Pad n)).lowerCentralSeries 1 = ⊥ := by
  have bits : ∀ g h : Equiv.Perm F2, g * h = h * g := by decide
  exact and_self_iff.2 <| le_bot_iff.1 <| Subgroup.commutator_le.2 fun g _ h _ =>
    commutatorElement_eq_one_iff_mul_comm.2 (funext fun i => bits (g i) (h i))

theorem drawable_pad : Drawable fun n => unif (Pad n) :=
  drawable_iff.2 <| PApprox.congr (ν := fun n => Law.pi fun _ : Fin n => unif (Equiv.Perm F2)) (by ptime) fun _ =>
    unif_pi _

theorem drawableMasks_pad : DrawableMasks fun n => derivedSeries (Pad n) := by
  have := drawable_pad.papprox
  have := efficientGroups_pad.pgroup this
  refine drawable_iff.2 <| PApprox.congr
    (ν := fun p : ℕ × ℕ => if p.2 = 0 then unif (Pad p.1) else .pure 1) (by ptime) ?_
  rintro ⟨n, _ | i⟩
  · exact law_equiv Subgroup.topEquiv.toEquiv id
  · have one (h : derivedSeries (Pad n) (i + 1)) : (h : Pad n) = 1 :=
      (pads_commute n).1.le (derivedSeries_antitone _ (Nat.le_add_left 1 i) h.2)
    simp only [one, law_const, i.succ_ne_zero, ite_false]

end KeysThatCompose

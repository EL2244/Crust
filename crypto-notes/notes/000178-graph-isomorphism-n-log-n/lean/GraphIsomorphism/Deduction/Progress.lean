import GraphIsomorphism.Deduction.SixPins
import GraphIsomorphism.Groups.Height

/-!
# The signs of progress can be trusted

Either the obstruction is halved, or the group that acts on it has a quotient `A₅`, namely its action on five pins, and
loses this quotient while the obstruction stays in one piece. In both cases `Λ = log |O| + λ` falls.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Equiv Finset MulAction PermGroups Pointwise

/-- The action of `Y` on five points, if it can be read off an orbit of its kernel, gives a transitive pair. -/
theorem exists_transitivePair {A Ω X : Type} [Group A] [MulAction A Ω] [MulAction A X] [DecidableEq X] [Fintype Ω]
    {B Y : Subgroup A} {σ : Finset X} {p : Ω} (all : Induces Y σ σ) (five : #σ = 5) (permutes : Invariant Y σ)
    (le : B ≤ fixing Y σ) (inv : Invariant Y (orb B p)) (reveals : ∀ g ∈ fixing Y (orb B p), ∀ z ∈ σ, g • z = z) :
    ∃ H ≤ Y, ∃ N, TransitivePair p H N ∧ B ≤ N := by
  let name : {z // z ∈ σ} ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa)
  let f : Y →* Perm (Fin 5) := name.permCongrHom.toMonoidHom.comp permutes.toPermHom
  have value (g : Y) (τ : Perm {z // z ∈ σ}) (eq : ∀ z, (τ z).1 = g.1 • z.1) : f g = name.permCongrHom τ :=
    congrArg name.permCongrHom ((permutes.restrictTo_eq_iff g.2).2 eq)
  have trivial (g : Y) (fixes : ∀ z ∈ σ, g.1 • z = z) : f g = 1 :=
    (value g 1 fun z => (fixes z z.2).symm).trans (map_one _)
  let H := ((alternatingGroup (Fin 5)).comap f).map Y.subtype
  have sub : H ≤ Y := Subgroup.map_subtype_le _
  let ψ : H →* alternatingGroup (Fin 5) := (f.comp (Subgroup.inclusion sub)).codRestrict _ <| by
    rintro ⟨_, g, even, rfl⟩
    exact even
  have kernel (b) (hb : b ∈ B) : f ⟨b, fixing_le (le hb)⟩ = 1 := trivial _ (mem_fixing.1 (le hb)).2
  have leH : B ≤ H := fun b hb => ⟨⟨b, fixing_le (le hb)⟩, Subgroup.mem_comap.2 (kernel b hb ▸ one_mem _), rfl⟩
  have killed (b) (hb : b ∈ B) : ψ ⟨b, leH hb⟩ = 1 := Subtype.ext (kernel b hb)
  refine ⟨H, sub, _, ⟨ψ, rfl, fun t => ?_, fun h still => ?_⟩, fun b hb => ⟨⟨b, leH hb⟩, killed b hb, rfl⟩⟩
  · obtain ⟨τ, hτ⟩ := name.permCongr.surjective t.1
    obtain ⟨g, hg, eq⟩ := induces_iff_alternatingGroup_le.1 all
      (Perm.mem_alternatingGroup.2 ((Perm.sign_permCongr name τ).symm.trans (hτ ▸ Perm.mem_alternatingGroup.1 t.2)))
    have image : f ⟨g, hg⟩ = t := (value ⟨g, hg⟩ τ eq).trans hτ
    obtain ⟨b, hb, back⟩ := mem_orb.1 (mem_orb_symm (inv g hg p mem_orb_self))
    refine ⟨⟨b, leH hb⟩ * ⟨g, ⟨g, hg⟩, Subgroup.mem_comap.2 (image ▸ t.2), rfl⟩, (mul_smul ..).trans back, ?_⟩
    rw [map_mul, killed b hb, one_mul]
    exact Subtype.ext image
  · refine Subtype.ext (trivial ⟨h, sub h.2⟩ (reveals h (mem_fixing.2 ⟨sub h.2, fun q hq => ?_⟩)))
    obtain ⟨b, hb, rfl⟩ := mem_orb.1 hq
    exact still b (leH hb)

variable {V Ω X L : Type} [Fintype V] [DecidableEq V] [MulAction (Perm V) Ω] [MulAction (Perm V) X] [DecidableEq X]
  [DecidableEq Ω] [Fintype Ω] {I : Instance V Ω L} {parts : Finset (Finset X)} {P P' : Pattern V Ω X} {N : Finset X}
  {p q : Ω}

/-- **Lemma 7.8, second half.** A sign of progress lowers `Λ`. -/
theorem Trial.height_lt (h : Trial I parts P (orb P.group p) N P')
    (stopped : Stopped I parts (orb P.group p) P' (some q))
    (all : P'.Everywhere parts) (progress : P'.Progress parts (orb P.group p) N q) :
    height P'.group q < height P.group q := by
  have same := orb_eq (mem_sdiff.1 stopped.1).1
  by_cases half : 2 * #(orb P'.group q) ≤ #(orb P.group p)
  · exact height_lt_of_halved h.group_le (same ▸ half)
  refine Nat.add_lt_add_of_le_of_lt (Nat.log_mono_right (card_le_card (orb_mono h.group_le))) ?_
  obtain ⟨b, -, Δ, hΔ, inside, five, reveals⟩ := progress.resolve_left half
  have one : P'.LeavesOne (orb P.group p) := fun r hr => by have := stopped.2.2 r hr; omega
  have sub := erase_subset b N
  have unread := h.orb_eq_unread one stopped.1
  obtain ⟨H, le, K, pair, kernel⟩ := exists_transitivePair (p := q) (h.induces_shufflers one sub all hΔ inside) five
    (fun _ hg _ hz => mem_stabilizer_finset'.1 hg.2 hz) (h.le_shufflers sub) (unread ▸ h.invariant_unread)
    (unread ▸ (h.reveals_iff one sub).1 reveals)
  exact (copies_mono kernel).trans_lt (pair.copies_lt.trans_le (copies_mono (le.trans Trial.shufflers_le)))

end GraphIsomorphism.Deduction

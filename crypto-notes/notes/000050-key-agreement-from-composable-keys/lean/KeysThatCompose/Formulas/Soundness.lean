import KeysThatCompose.Formulas.Shapes

/-!
# The rules are sound

A rule that has a gadget is sound. If its premises are true, then the same points hold them with either value, so one
request is both a dummy and real. As a dummy it has a hiding commitment, and as a real request it has, under that
commitment, the two sides of a conclusion. That conclusion is true.
-/

namespace KeysThatCompose
open Complexity

variable {G X S : Type} [Group G] [MulAction G X] {x : X}

namespace Derivations
variable {P Q : Literal G}

/-- Some point is a masked copy of both sides. -/
def Literal.IsTrue (P : Literal G) (x : X) : Prop := ∃ y, ∀ b, P.HasType x y b

theorem Inference.Valid.sound {I : Inference G X S} {R : S → Literal G} (h : I.Valid x P Q R) (hP : P.IsTrue x)
    (hQ : Q.IsTrue x) : ∃ τ ∈ I.slots, (R τ).IsTrue x := by
  obtain ⟨y, hy⟩ := hP
  obtain ⟨z, hz⟩ := hQ
  obtain ⟨g, hg, eq⟩ := hz 1
  obtain ⟨σ, hσ, k, hk, hidden⟩ := h.dummy 0 (fun _ => rfl) (fun _ => y) (fun _ => z) (fun _ => hy _) fun _ => hz _
  obtain ⟨τ, hτ, rfl⟩ := (h.permutes g hg).2.2 hσ
  have real := h.real 1 (fun _ => rfl) (fun _ => y) (fun _ => z) (fun _ => hy _) (fun _ => hz _) g hg eq τ hτ
  obtain ⟨k', hk', same⟩ := h.mask.masked_self (I.pair (fun _ => y) (fun _ => z) (I.slot g τ) 1)
  refine ⟨τ, hτ, I.undo g • I.pair (fun _ => y) (fun _ => z) (I.slot g τ) 1, fun b => ?_⟩
  rcases F2.eq_zero_or_one b with rfl | rfl
  · rw [hidden]
    exact real k hk 0
  · rw [same]
    exact real k' hk' 1

end Derivations

namespace Logic
open Derivations Formula
variable [Finite G] {H : ℕ → Subgroup G} {A B : Formula G} {P : Literal G} {r : ℕ}

theorem isTrue_meaning : (meaning (S := S) H P).IsTrue (point (S := S) x) ↔ IsTrue H x P := by
  obtain ⟨i, z₀, z₁⟩ := P
  constructor
  · rintro ⟨y, both⟩
    have held := heldBy_onBlocks (p := fun _ => y) (v := 0) fun _ => both _
    obtain ⟨h₀, mem₀, eq₀ : y none 0 = h₀ • z₀ • x⟩ := held 0
    obtain ⟨h₁, mem₁, eq₁ : y none 0 = h₁ • z₁ • x⟩ := held 1
    exact ⟨h₁⁻¹ * h₀, mul_mem (inv_mem (mem_support_uniformIn.1 mem₁)) (mem_support_uniformIn.1 mem₀),
      by rw [mul_smul, ← eq₀, eq₁, inv_smul_smul]⟩
  · rintro ⟨h, mem, eq⟩
    refine ⟨point (z₁ • x), fun b => masked_point (y := (onBlocks H (i, z₀, z₁)).side b • x) ?_⟩
    rcases F2.eq_zero_or_one b with rfl | rfl
    exacts [⟨h, mem_support_uniformIn.2 mem, eq.symm⟩, (isMask_uniformIn _).masked_self _]

theorem Move.Valid.sound {m : Move S G X} (h : m.Valid H x P) (hP : IsTrue H x P) :
    m.result.IsTrue (point (S := S) x) :=
  let ⟨y, both⟩ := (isTrue_meaning (S := S)).2 hP
  ⟨m.run (fun _ => y) 0, fun b => add_zero b ▸ h.held (p := fun _ => y) (v := b) (fun _ => both _) 0⟩

/-- Truth passes from the premises of a gadget through all of its rounds. -/
theorem Gadget.Valid.sound {g : Gadget S G X} {P Q} {conclusions : List (Literal G)} (h : g.Valid H x r P Q conclusions)
    (hP : P.IsTrue (point (S := S) x)) (hQ : Q.IsTrue (point (S := S) x)) : ∃ C ∈ conclusions, IsTrue H x C := by
  classical
  obtain ⟨R, valid, label⟩ := h.infers
  obtain ⟨τ, hτ, first⟩ := valid.sound hP hQ
  obtain ⟨C, hC, rfl⟩ : ∃ C ∈ conclusions, g.slot C = τ := by
    by_contra! unused
    have total := h.divides fun σ => if σ = τ then 1 else 0
    simp [hτ, List.map_congr_left fun C hC => ite_eq_right (unused C hC)] at total
  have later (k : ℕ) : (g.label C k).IsTrue (point (S := S) x) := by
    induction k with
    | zero => exact (label C hC).2 ▸ first
    | succ k ih =>
      obtain ⟨-, slots, R, valid, eq⟩ := h.next C hC k
      simpa [slots, eq] using valid.sound ih ih
  exact ⟨C, hC, isTrue_meaning.1 (h.arrives C r r.le_succ ▸ later r)⟩

omit [Finite G] in
theorem Formula.IsClause.holds {T : Literal G → Prop} (h : A.IsClause) (some : ∃ P ∈ A.literals, T P) : A.Holds T := by
  induction A with
  | lit => simpa only [Holds, literals_lit, List.mem_singleton, exists_eq_left] using some
  | and => exact h.elim
  | or A B left right =>
    simp only [literals_or, List.mem_append, or_and_right, exists_or] at some
    exact some.imp (left h.1) (right h.2)

omit [Group G] [Finite G] in
theorem Formula.holds_iff_disjuncts {T : Literal G → Prop} : A.Holds T ↔ ∃ B ∈ A.disjuncts, B.Holds T := by
  induction A with
  | or A B left right => simp only [Holds, disjuncts, left, right, List.mem_append, or_and_right, exists_or]
  | _ => simp [disjuncts]

omit [Finite G] in
theorem Shape.Fits.sound {T : Literal G → Prop} {s : Shape} (fits : s.Fits r A B)
    (reflexive : ∀ i z, T (i, z, z)) (holds : A.Holds T) : B.Holds T := by
  obtain ⟨common, -, _, -, _, -, filled⟩ := fits
  cases s with
  | distribute =>
    obtain ⟨rfl, disjuncts, -⟩ := filled
    obtain ⟨C, mem, case⟩ := holds_iff_disjuncts.1 holds.2
    exact holds_iff_disjuncts.2 ⟨common ⋏ C, disjuncts ▸ List.mem_map_of_mem mem, holds.1, case⟩
  | _ => grind [Holds, Shape.Matches]

theorem Rule.sound (h : Rule H r A B) (holds : A.Holds (IsTrue H x)) : B.Holds (IsTrue H x) := by
  classical
  rcases h.fits_or_choiceWorks le_rfl (fun _ => List.mem_toFinset.2) x with ⟨_, fits⟩ | ⟨clause, move, gadget⟩ | gadget
  · exact fits.sound (fun _ _ => ⟨1, one_mem _, one_smul ..⟩) holds
  · exact clause.holds (gadget.sound (move.sound holds) (move.sound holds))
  · exact IsClause.holds trivial (gadget.sound (isTrue_meaning.2 holds.1) (isTrue_meaning.2 holds.2))

theorem Step.sound (h : Step H r A B) (holds : A.Holds (IsTrue H x)) : B.Holds (IsTrue H x) := by
  induction h with
  | rule rule => exact rule.sound holds
  | inAnd _ _ left right => exact And.imp left right holds
  | inOr _ _ left right => exact Or.imp left right holds

theorem Derives.sound {lines} (h : Derives H A lines B) (holds : A.Holds (IsTrue H x)) : B.Holds (IsTrue H x) := by
  induction lines generalizing A with
  | nil => exact (show A = B from h) ▸ holds
  | cons line lines ih => exact ih h.2 (h.1.sound holds)

end Logic
end KeysThatCompose

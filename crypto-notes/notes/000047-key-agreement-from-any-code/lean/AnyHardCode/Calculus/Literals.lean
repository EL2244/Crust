import AnyHardCode.Basic.Masking
import AnyHardCode.Calculus.Gadgets

/-! # Literals

A literal claims that two objects lie in one orbit of a group of masks. As a line, it is an alphabet: its two letters are
masked copies of the two objects, and a field element is written with them in unary. If the claim is true, the letters
look alike and the line hides its secret.

All the rules about literals have one form. Bob sends a letter, and Alice makes new alphabets from it. If it was letter 0,
enough of her alphabets are hiding. If it was letter 1, then Bob, who knows its mask, can translate her alphabets into
those of the conclusion. -/

noncomputable section
namespace AnyHardCode
open Complexity MulAction

section
variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree} {G : α → Type} [∀ a, Group (G a)] [∀ a, Finite (G a)]
  [∀ a, Coded (G a)]

/-- Uniform masks can be drawn in polynomial time. -/
structure Masking.Efficient (e : α → Tree) (H : ∀ a, Masking (G a)) : Prop where
  draw : PApprox e fun a => Masking.draw (H a)

attribute [ptime] Masking.Efficient.draw

theorem Masking.Efficient.pull {H : ∀ a, Masking (G a)} (h : Masking.Efficient e H) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : Masking.Efficient e' fun a => H (φ a) := ⟨h.draw.pull φ hφ⟩

theorem Masking.Efficient.of_uniform {H : ∀ a, Masking (G a)} (h : PUniform e fun a => H a) : Masking.Efficient e H :=
  ⟨.law h (.subtypeVal .var)⟩

@[ptime] theorem Masking.Efficient.top (h : PUniform e G) : Masking.Efficient e fun a => (⊤ : Subgroup (G a)) :=
  .of_uniform <| h.of_bijective (f := fun _ g => ⟨g, Subgroup.mem_top g⟩) (.subtypeMk .var) fun _ =>
    Subgroup.topEquiv.symm.bijective

end

variable {F : Type} [Field F] [Fintype F] [Coded F] {G G' X X' : Type} [Group G] [Finite G] [Coded G] [Group G']
  [Finite G'] [Coded G'] [MulAction G X] [Finite X] [Coded X] [MulAction G' X'] [Finite X'] [Coded X']

open Classical in
/-- The literal that claims `y₀` and `y₁` to lie in one orbit of `H`. To write `v`, put letter 1 at the place `v` of a table,
and letter 0 everywhere else. -/
def literal {G X : Type} [Group G] [Finite G] [Coded G] [MulAction G X] [Finite X] [Coded X] (F : Type) [Field F] [Fintype F]
    [Coded F] (H : Masking G) (y₀ y₁ : X) : Line F where
  Data := Tuple fun _ : F => X
  write v := (Law.pi fun β => masked H (if β = v then y₁ else y₀)).map fun d => ⟨d⟩
  rewrite a b d :=
    (Law.pi fun β => masked H (if a = 0 then if β = b then y₁ else y₀ else d.get (a⁻¹ * (β - b)))).map fun d => ⟨d⟩
  rewrite_eq {v _} h a b := by
    simp only [Law.mem_support_map, Law.mem_support_pi, mem_masked] at h
    obtain ⟨d, copies, rfl⟩ := h
    congr 2 with β : 1
    by_cases ha : a = 0
    · simp [ha]
    · rw [ite_eq_right ha, masked_eq (copies _)]
      simp only [inv_mul_eq_iff_eq_mul₀ ha, sub_eq_iff_eq_add]

efficient literal by constructor <;> by_parts

variable {H : Masking G} {y₀ y₁ : X}

/-- A table of letters, as a writing. -/
def ofLetters (H : Masking G) (y₀ y₁ : X) (d : F → X) : (literal F H y₀ y₁).Data := ⟨d⟩

/-- The letter at the place `β`. -/
def letter (d : (literal F H y₀ y₁).Data) (β : F) : X := d.get β

efficient ofLetters by exact Tuple.ptime_mk (D := fun a _ => X a) hd
efficient letter by exact PTime.app _ _ (Tuple.ptime_get (D := fun a _ => X a) fieldF.listed hd) hβ

@[simp] theorem letter_ofLetters (d : F → X) : letter (ofLetters H y₀ y₁ d) = d := rfl

open Classical in
theorem holds_literal {v : F} {d : (literal F H y₀ y₁).Data} :
    (literal F H y₀ y₁).Holds v d ↔ ∀ β, letter d β ∈ orbit H (if β = v then y₁ else y₀) := by
  refine Law.mem_support_map.trans ⟨?_, fun h => ⟨d.get, Law.mem_support_pi.2 fun β => mem_masked.2 (h β), rfl⟩⟩
  rintro ⟨d, h, rfl⟩ β
  exact mem_masked.1 (Law.mem_support_pi.1 h β)

/-- A true literal hides its secret perfectly. -/
theorem literal_write_eq (copy : y₁ ∈ orbit H y₀) (v : F) : (literal F H y₀ y₁).write v = (literal F H y₀ y₁).write 0 := by
  simp only [literal, apply_ite (masked H), masked_eq copy, ite_self]

/-! ## Inferences that Bob makes by himself -/

/-- A true literal follows from anything. -/
@[efficient] def trueLiteral (Γ : Line F) (H : Masking G) (y₀ y₁ : X) (copy : y₁ ∈ orbit H y₀) : Γ ⊢ literal F H y₀ y₁ :=
  .convert _ _ (fun _ => (literal F H y₀ y₁).write 0) fun v _ _ _ h => by rwa [Line.Holds, literal_write_eq copy]

open Classical in
/-- A false literal can be read by anybody who can tell its two letters apart. -/
@[efficient] def readLiteral (F : Type) [Field F] [Fintype F] [Coded F] (H : Masking G) (y₀ y₁ : X) (test : X → Prop)
    (accepts : ∀ h ∈ H, test (h • y₀)) (rejects : ∀ h ∈ H, ¬test (h • y₁)) : literal F H y₀ y₁ ⊢ .clear F :=
  .convert _ _ (fun d => (.pure (∑ β, if test (letter d β) then 0 else β) : Law F)) fun v d h => by
    have read (β : F) : (if test (letter d β) then 0 else β) = if β = v then β else 0 := by
      obtain ⟨⟨g, hg⟩, eq⟩ := holds_literal.1 h β
      rw [← eq]
      by_cases place : β = v <;> simp [place, accepts g hg, rejects g hg]
    simp only [read, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact fun _ h => h

/-- Translating two literals, letter by letter, into one. -/
@[efficient] def combine (H H' : Masking G) (y₀ y₁ y₀' y₁' : X) (K : Masking G') (z₀ z₁ : X') (φ : X → X → X')
    (zero : ∀ h ∈ H, ∀ h' ∈ H', φ (h • y₀) (h' • y₀') ∈ orbit K z₀)
    (one : ∀ h ∈ H, ∀ h' ∈ H', φ (h • y₁) (h' • y₁') ∈ orbit K z₁) :
    literal F H y₀ y₁ ⋏ literal F H' y₀' y₁' ⊢ literal F K z₀ z₁ :=
  convertPair _ _ _ (fun d d' => ofLetters K z₀ z₁ fun β => φ (letter d β) (letter d' β)) fun v d d' h h' =>
    holds_literal.2 fun β => by
      obtain ⟨⟨g, hg⟩, eq⟩ := holds_literal.1 h β
      obtain ⟨⟨g', hg'⟩, eq'⟩ := holds_literal.1 h' β
      rw [letter_ofLetters, ← eq, ← eq']
      split_ifs
      exacts [one g hg g' hg', zero g hg g' hg']

/-! ## Inferences that need Alice -/

variable {R τ : Type} [Coded R] [Finite R] [Fintype τ] [Coded τ]

open Classical in
/-- A gadget in which Bob sends one letter: letter 0 is the empty request, and letter 1 the real one. -/
@[efficient] def ofLetterGadget (H : Masking G) (y₀ y₁ : X) (B : Line F) (reply : F → X → Law R) (read : G → R → B.Data)
    (hide : ∀ h ∈ H, ∀ σ, reply σ (h • y₀) = reply 0 (h • y₀))
    (hold : ∀ h ∈ H, ∀ σ, ∀ r ∈ (reply σ (h • y₁)).support, B.Holds σ (read h r)) : literal F H y₀ y₁ ⊢ B :=
  ofGadget _ B
    (fun u => (Law.pi fun _ : F => H.draw).map fun h => ((u, h u), ofLetters H y₀ y₁ fun β => h β • if β = u then y₁ else y₀))
    (fun d => (literal F H y₀ y₁).rewrite 1 0 d)
    (fun σ q => (Law.pi fun β : F => reply (if β = 0 then 0 else σ) (letter q β)).map fun r => Tuple.mk r)
    (fun m r => .pure (read m.2 (r.get m.1)))
    { hide z asked σ := by
        simp only [Law.mem_support_map, Law.mem_support_pi, Masking.mem_draw] at asked
        obtain ⟨h, mem, rfl⟩ := asked
        congr 2 with β : 1
        by_cases hβ : β = 0 <;> simp [hβ, hide _ (mem β) σ]
      hold u real z asked σ _ replied _ hd := by
        simp only [Law.mem_support_map, Law.mem_support_pi, Masking.mem_draw, Law.support_pure, Finset.mem_singleton]
          at asked replied hd
        obtain ⟨h, mem, rfl⟩ := asked
        obtain ⟨r, hr, rfl⟩ := replied
        exact hd ▸ hold _ (mem u) σ _ (by simpa [real] using hr u)
      relay u d h := by
        rw [Line.rewrite_eq _ h, one_mul, add_zero]
        exact congrArg (Law.map · Tuple.mk) (Law.pi_map (fun _ : F => H.draw) fun β h => h • if β = u then y₁ else y₀) }

/-- **Refine**, in general form. From Bob's letter `y`, Alice forms the gate `Λ y` on the alphabets `(φ₀ y t, φ₁ y t)`, and
writes her secret behind it. Bob, who masked his letter by `h`, finds input `t` of the conclusion at her input `π h t`, and
applies `back h` to its letters. -/
@[efficient] def refine (H : Masking G) (y₀ y₁ : X) (K : Masking G') (Λ : X → Gate F τ) (φ₀ φ₁ : X → τ → X') (Ξ : Gate F τ)
    (K' : τ → Masking G') (z₀ z₁ : τ → X') (π : G → τ → τ) (back : G → G')
    (privacy : ∀ h ∈ H, ∃ c, (Λ (h • y₀)).Shares 1 c ∧ ∀ t, c t ≠ 0 → φ₁ (h • y₀) t ∈ orbit K (φ₀ (h • y₀) t))
    (shares : ∀ h ∈ H, ∀ s c, (Λ (h • y₁)).Shares s c → Ξ.Shares s fun t => c (π h t))
    (letters : ∀ h ∈ H, ∀ t, ∀ k ∈ K, back h • k • φ₀ (h • y₁) (π h t) ∈ orbit (K' t) (z₀ t) ∧
      back h • k • φ₁ (h • y₁) (π h t) ∈ orbit (K' t) (z₁ t)) :
    literal F H y₀ y₁ ⊢ gate Ξ fun t => literal F (K' t) (z₀ t) (z₁ t) :=
  ofLetterGadget H y₀ y₁ _
    (fun σ y => ((gate (Λ y) fun t => literal F K (φ₀ y t) (φ₁ y t)).write σ).map fun d =>
      (inClear d, Tuple.mk fun t => Tuple.mk fun β => letter (part d t) β))
    (fun h r => join Ξ _ r.1 fun t => ofLetters (K' t) (z₀ t) (z₁ t) fun β => back h • (r.2.get (π h t)).get β)
    (fun h mem σ => by
      obtain ⟨c, witness, hidden⟩ := privacy h mem
      rw [gate_write_eq witness fun t used => literal_write_eq (hidden t used)])
    (fun h mem σ r hr => by
      obtain ⟨d, hd, rfl⟩ := Law.mem_support_map.1 hr
      obtain ⟨c, sharing, holds⟩ := holds_parts hd
      refine holds_join (shares h mem _ _ sharing) fun t => holds_literal.2 fun β => ?_
      obtain ⟨⟨k, hk⟩, eq⟩ := holds_literal.1 (holds (π h t)) β
      simp only [letter_ofLetters, ← eq]
      split_ifs
      exacts [(letters h mem t k hk).2, (letters h mem t k hk).1])

/-- The case of one alphabet. -/
@[efficient] def infer (H : Masking G) (y₀ y₁ : X) (K : Masking G') (φ₀ φ₁ : X → X') (K' : Masking G') (z₀ z₁ : X')
    (back : G → G') (privacy : ∀ h ∈ H, φ₁ (h • y₀) ∈ orbit K (φ₀ (h • y₀)))
    (letters : ∀ h ∈ H, ∀ k ∈ K, back h • k • φ₀ (h • y₁) ∈ orbit K' z₀ ∧ back h • k • φ₁ (h • y₁) ∈ orbit K' z₁) :
    literal F H y₀ y₁ ⊢ literal F K' z₀ z₁ :=
  refine H y₀ y₁ K (fun _ => .all F Unit) (fun y _ => φ₀ y) (fun y _ => φ₁ y) (.all F Unit) (fun _ => K') (fun _ => z₀)
    (fun _ => z₁) (fun _ t => t) back (fun h mem => ⟨fun _ => 1, by simp, fun _ _ => privacy h mem⟩) (fun _ _ _ _ h => h)
    (fun h mem _ => letters h mem) ≫ conjunct (fun _ : Unit => literal F K' z₀ z₁) ()

end AnyHardCode

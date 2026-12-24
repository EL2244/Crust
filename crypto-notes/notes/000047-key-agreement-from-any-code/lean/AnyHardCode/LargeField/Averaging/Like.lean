import AnyHardCode.Calculus.Pairs

/-! # Claims about marked codes

In Part II all the masks are drawn from one group `H`, and the marks travel with the code. The literal of two marked codes
claims that some mask takes the first to the second. If both are markings of one code, that mask is a symmetry of the
code. Here are the rules for such claims. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity

@[ptime] theorem paction_prod {α : Type} {e : α → Tree} {G Y Z : α → Type} [∀ a, Group (G a)] [∀ a, Coded (G a)]
    [∀ a, Coded (Y a)] [∀ a, Coded (Z a)] [∀ a, MulAction (G a) (Y a)] [∀ a, MulAction (G a) (Z a)] (h : PAction e G Y)
    (h' : PAction e G Z) : PAction e G fun a => Y a × Z a :=
  ⟨show PTime _ fun p : Σ a, G a × Y a × Z a => (p.2.1 • p.2.2.1, p.2.1 • p.2.2.2) by polytime⟩

variable {F : Type} [Field F] [Fintype F] [Coded F] {G Y Z ι : Type} [Group G] [Finite G] [Coded G] [MulAction G Y] [Finite Y]
  [Coded Y] [MulAction G Z] [Finite Z] [Coded Z] [Fintype ι] [Coded ι] {H : Masking G} {a b c : Y}

/-- Marks may be forgotten. -/
@[efficient] def forget (a b : Y × Z) : literal F H a b ⊢ literal F H a.1 b.1 :=
  infer H a b H (fun _ => a.1) (fun y => y.1) H a.1 b.1 (fun _ => 1) (fun h mem => ⟨⟨h, mem⟩, rfl⟩) fun h mem k mem' =>
    ⟨⟨⟨k, mem'⟩, (one_smul G _).symm⟩, ⟨k * h, H.mul_mem mem' mem⟩, by simp [mul_smul]⟩

/-- Symmetry. -/
@[efficient] def reverse : literal F H a b ⊢ literal F H b a :=
  infer H a b H (fun y => y) (fun _ => a) H b a (fun _ => 1) (fun h mem => ⟨⟨h⁻¹, H.inv_mem mem⟩, inv_smul_smul h a⟩)
    fun h mem k mem' => ⟨⟨⟨k * h, H.mul_mem mem' mem⟩, by simp [mul_smul]⟩, ⟨k, mem'⟩, (one_smul G _).symm⟩

/-- **Transitivity**, as in Figure 3. Bob relays one letter of each premise, and Alice writes with these two letters. -/
@[efficient] def throughMiddle : literal F H c a ⋏ literal F H c b ⊢ literal F H a b :=
  pairLiterals H H c a c b ≫ infer (H.prod H) _ _ H (fun y => y.1) (fun y => y.2) H a b (fun _ => 1)
    (fun h mem => ⟨⟨h.2 * h.1⁻¹, H.mul_mem mem.2 (H.inv_mem mem.1)⟩, by simp [mul_smul]⟩)
    fun h mem k mem' => ⟨⟨⟨k * h.1, H.mul_mem mem' mem.1⟩, by simp [mul_smul]⟩,
      ⟨k * h.2, H.mul_mem mem' mem.2⟩, by simp [mul_smul]⟩

/-- Two claims in a row. -/
@[efficient] def transitive : literal F H a b ⋏ literal F H b c ⊢ literal F H a c :=
  inAnd reverse (.refl _) ≫ throughMiddle

/-- **Refine.** A mask that takes `a` to `b` takes each way of adding a mark to `a` to a way of adding one to `b`. The new
shares form a matrix that records this correspondence. It may be required to lie in any gate `Λ b` that Alice can write
down from a masked copy of `b`. -/
@[efficient] def addMark [DecidableEq ι] (H : Masking G) (a b : Y) (mark : Y → ι → Z) (σ : G → ι → ι) (Λ : Y → Gate F (ι × ι))
    (injective : ∀ g, Function.Injective (σ g)) (travels : ∀ g i, g • mark a i = mark (g • a) (σ g i))
    (travels' : ∀ g i, g • mark b i = mark (g • b) (σ g i))
    (diagonal : ∃ w : F, (Λ a).Shares 1 fun p => if p.1 = p.2 then w else 0)
    (covariant : ∀ g y s M, (Λ (g • y)).Shares s M ↔ (Λ y).Shares s fun p => M (p.1, σ g p.2)) :
    literal F H a b ⊢ gate (Λ b) fun p => literal F H (mark a p.1) (mark b p.2) :=
  refine H a b H Λ (fun _ p => mark a p.1) (fun y p => mark y p.2) (Λ b) (fun _ => H) (fun p => mark a p.1)
    (fun p => mark b p.2) (fun g p => (p.1, σ g p.2)) (fun _ => 1)
    (fun h mem => diagonal.elim fun w shares => ⟨fun p => if σ h p.1 = p.2 then w else 0,
      (covariant ..).2 (shares.congr rfl fun p => by simp only [(injective h).eq_iff]),
      fun p used => ⟨⟨h, mem⟩, (travels h p.1).trans (congrArg _ (not_not.1 fun ne => used (ite_eq_right ne)))⟩⟩)
    (fun h _ s M => (covariant h b s M).1)
    fun h mem p k mem' => ⟨⟨⟨k, mem'⟩, (one_smul G _).symm⟩, ⟨k * h, H.mul_mem mem' mem⟩, by simp [mul_smul, ← travels']⟩

end AnyHardCode.LargeField

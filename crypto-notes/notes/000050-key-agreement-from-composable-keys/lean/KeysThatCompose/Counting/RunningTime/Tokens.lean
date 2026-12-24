import KeysThatCompose.Counting.RunningTime.Sums
import KeysThatCompose.Counting.Tokens

/-! # Threshold lines, and the rounds between them, are written down in polynomial time -/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity Cryptography Derivations Finset

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {ι F G X S : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (F a)]
  [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Coded (S a)]

/-! ## Reweighing -/

structure PReweighing (e : α → Tree) (ρ : ∀ a, Reweighing (ι a) (F a)) : Prop where
  form : PTime (ext e ι) fun p => (ρ p.1).form p.2
  value : PTime (ext e fun a => (ι a × ι a) × Summary (F a)) fun p => (ρ p.1).value p.2.1 p.2.2

theorem PReweighing.optionElim {o : ∀ a, Option (S a)} {ρ : ∀ a, Reweighing (ι a) (F a)}
    {σ : ∀ a, S a → Reweighing (ι a) (F a)} (ho : PTime e o) (hρ : PReweighing e ρ)
    (hσ : PReweighing (ext e S) fun p => σ p.1 p.2) : PReweighing e fun a => (o a).elim (ρ a) (σ a) where
  form := PTime.optionCases (f := fun (p : Σ a, ι a) (o : Option (S p.1)) => (o.elim (ρ p.1) (σ p.1)).form p.2)
    ho.weaken hρ.form (hσ.form.pull (fun q : Σ p : Σ a, ι a, S p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) ptree_ext_swap)
  value := PTime.optionCases (f := fun (p : Σ a, (ι a × ι a) × Summary (F a)) (o : Option (S p.1)) =>
      (o.elim (ρ p.1) (σ p.1)).value p.2.1 p.2.2) ho.weaken hρ.value
    (hσ.value.pull (fun q : Σ p : Σ a, (ι a × ι a) × Summary (F a), S p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) ptree_ext_swap)

variable [∀ a, Field (F a)]

theorem PReweighing.same [∀ a, DecidableEq (ι a)] (hF : PField e F) :
    PReweighing e fun a => Reweighing.same (ι := ι a) (F := F a) := by
  have add := hF.add
  constructor <;> dsimp only [Reweighing.same] <;> ptime

theorem ptime_smul_summary {y : ∀ a, F a} {m : ∀ a, Summary (F a)} (mul : PMul e F) (hy : PTime e y) (hm : PTime e m) :
    PTime e fun a => y a • m a :=
  show PTime e fun a => ((y a * (m a).1.1, y a * (m a).1.2.1, y a * (m a).1.2.2), y a * (m a).2.1, y a * (m a).2.2) by
    ptime

variable [∀ a, Fintype (F a)] [∀ a, Fintype (ι a)] {color : ∀ a, ι a → F a} {θ : ∀ a, F a →+ F2}

theorem PReweighing.recolor [∀ a, DecidableEq (ι a)] [∀ a, DecidableEq (F a)] {i : ∀ a, ι a} {b : ∀ a, F a}
    (listed : Listed e F) (hF : PField e F) (hcolor : PTime e color) (hi : PTime e i) (hb : PTime e b) :
    PReweighing e fun a => Reweighing.recolor (color a) (i a) (b a) := by
  have add := hF.add
  have mul := hF.mul
  constructor <;> dsimp only [Reweighing.recolor] <;> ptime

/-! ## Lines -/

/-- An equation `y = 0` over the field amounts to the equations `θ (z * y) = 0` over bits. -/
theorem pscheme_threshold [∀ a, Algebra F2 (F a)] {k : α → ℕ} (listed : Listed e F) (hF : PField e F)
    (one : ∀ a, θ a 1 = 1) (hθ : PTime (ext e F) fun p => θ p.1 p.2) (hk : PTime e k) (hcolor : PTime e color) :
    PScheme e fun a => thresholdScheme (k a) (color a) := by
  have add := hF.add
  have mul := hF.mul
  have hι := hcolor.listed
  refine .of_forms (E := fun a => ι a × F a ⊕ Fin (k a) × F a) (fun a i q => i.elim
    (fun i => q.2 (i.1, i.2, false) + q.2 (i.1, i.2, true))
    fun i => θ a (i.2 * (moment (color a) (total q.2) i.1 - if i.1.val = 0 then q.1 • 1 else 0)))
    (by ptime) (by ptime) (by dsimp only [moment, total]; ptime) (fun a i q q' => ?_) fun a q => ?_
  · obtain i | i := i
    · exact add_add_add_comm ..
    · refine Eq.trans (congrArg (θ a) ?_) (map_add ..)
      simp only [moment_total, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]
      split_ifs <;> ring
  · have field (y : F a) : (∀ z, θ a (z * y) = 0) ↔ y = 0 :=
      ⟨fun h => by_contra fun ne => by simpa [ne, one] using h y⁻¹, fun h => by simp [h]⟩
    simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, CharTwo.add_eq_zero, Fin.forall_iff]
    exact and_congr_right' (forall₂_congr fun _ _ => ((field _).trans sub_eq_zero).symm)

theorem pline_threshold [∀ a, Algebra F2 (F a)] {k : α → ℕ} {label : ∀ a, ι a → Bool → Literal (G a)}
    (listed : Listed e F) (hF : PField e F) (one : ∀ a, θ a 1 = 1) (hθ : PTime (ext e F) fun p => θ p.1 p.2)
    (hk : PTime e k) (hcolor : PTime e color)
    (hlabel : PLiteral (ext e fun a => ι a × Bool) fun p => label p.1 p.2.1 p.2.2) :
    PLine e fun a => thresholdLine (k a) (color a) (label a) :=
  ⟨by dsimp only [thresholdLine]; ptime, pscheme_threshold listed hF one hθ hk hcolor⟩

/-! ## Rounds -/

variable [∀ a, DecidableEq (ι a)] [∀ a, DecidableEq (F a)] [∀ a, DecidableEq (S a)]

omit [∀ a, Fintype (ι a)] in
theorem pwide_reweigh [∀ a, Group (G a)] [∀ a, MulAction (G a) (X a)] {x : ∀ a, X a}
    {literal : ∀ a, ι a → Literal (G a)} {ρ : ∀ a, Reweighing (ι a) (F a)} (hG : PGroup e G) (hX : PAction e G X)
    (listed : Listed e F) (hF : PField e F) (hθ : PTime (ext e F) fun p => θ p.1 p.2) (hx : PTime e x)
    (hliteral : PLiteral (ext e ι) fun p => literal p.1 p.2) (hρ : PReweighing e ρ) :
    PWideRound e fun a => reweigh (S := S a) (θ a) (x a) (literal a) (ρ a) := by
  have add := hF.add
  have mul := hF.mul
  obtain ⟨form, value⟩ := hρ
  constructor <;> dsimp only [reweigh, member] <;> ptime [ptime_smul_summary]

omit [∀ a, Fintype (F a)] in
theorem pwide_rewrite [∀ a, Fintype (S a)] {inference : ∀ a, ι a → Inference (G a) (X a) (Option (S a))}
    {target : ∀ a, ι a → Option (S a) → ι a} (hS : Listed e S) (hF : PField e F) (hcolor : PTime e color)
    (hinference : PInference (ext e ι) fun p => inference p.1 p.2) (htarget : PTime e target) :
    PWideRound e fun a => rewrite (color a) (inference a) (target a) := by
  have add := hF.add
  have hι := hcolor.listed
  constructor <;> dsimp only [rewrite] <;> ptime

end KeysThatCompose.Counting

import KeysThatCompose.Derivations.Rounds

/-!
# The rules that take one round (Lemma 7.2)

Each rule of Table 2 about literals is carried out by an `Inference`. A rule with one conclusion uses the slot `none`,
and a rule with one premise is given the same share twice.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity

variable {G X S : Type} [Group G] [MulAction G X] {x : X} {P P' Q : Literal G}

namespace Inference

/-! ## Rules with one commitment -/

/-- Alice commits under the pair `(first, second)`. -/
def single (either : F2) (mask : Law G) (first second : (F2 → X) → (F2 → X) → X) (undo : G → G) :
    Inference G X (Option S) where
  either := either
  slots := {none}
  mask := mask
  pair p q _ j := if j = 0 then first p q else second p q
  slot _ τ := τ
  undo := undo

/-- From a conjunction, make two points that are copies of each other if its value is 0, and that Bob can turn into the
two sides of the conclusion if its value is 1. -/
theorem valid_single {R : Literal G} {mask : Law G} {first second : (F2 → X) → (F2 → X) → X} {undo : G → G}
    (isMask : IsMask mask) (dummy : ∀ p q, P.HeldBy x p 0 → Q.HeldBy x q 0 → Masked mask (first p q) (second p q))
    (real : ∀ p q, P.HeldBy x p 1 → Q.HeldBy x q 1 → ∀ h ∈ Q.mask.support, q 0 = h • Q.side 1 • x → ∀ k ∈ mask.support,
      R.HasType x (undo h • k • first p q) 0 ∧ R.HasType x (undo h • k • second p q) 1) :
    (single 0 mask first second undo : Inference G X (Option S)).Valid x P Q fun _ => R where
  mask := isMask
  nonempty := Finset.singleton_nonempty _
  permutes _ _ := Set.bijOn_id _
  dummy u hu p q hp hq := by
    obtain rfl := hu rfl
    exact ⟨none, Finset.mem_singleton_self _, dummy p q hp hq⟩
  real u hu p q hp hq h hh eq _ _ k hk j := by
    obtain rfl := hu rfl
    rcases F2.eq_zero_or_one j with rfl | rfl
    exacts [(real p q hp hq h hh eq k hk).1, (real p q hp hq h hh eq k hk).2]

/-- The same when the two points are made of the same `middle` if the value is 0, and there is nothing to undo. -/
theorem valid_through {R : Literal G} {first second : (F2 → X) → (F2 → X) → X} (isMask : IsMask R.mask) (middle : X)
    (dummy : ∀ p q, P.HeldBy x p 0 → Q.HeldBy x q 0 →
      Masked R.mask middle (first p q) ∧ Masked R.mask middle (second p q))
    (real : ∀ p q, P.HeldBy x p 1 → Q.HeldBy x q 1 → R.HasType x (first p q) 0 ∧ R.HasType x (second p q) 1) :
    (single 0 R.mask first second (fun _ => 1) : Inference G X (Option S)).Valid x P Q fun _ => R :=
  valid_single isMask (fun p q hp hq => (isMask.masked_iff (dummy p q hp hq).1).2 (dummy p q hp hq).2)
    fun p q hp hq _ _ _ k hk => ⟨(isMask.masked_iff (real p q hp hq).1).1 ⟨k, hk, one_smul ..⟩,
      (isMask.masked_iff (real p q hp hq).2).1 ⟨k, hk, one_smul ..⟩⟩

/-- From `P` infer `P`. -/
def keep (x : X) (P : Literal G) : Inference G X (Option S) :=
  single 0 P.mask (fun _ _ => P.side 0 • x) (fun p _ => p 0) fun _ => 1

theorem valid_keep (isMask : IsMask P.mask) : (keep x P : Inference G X (Option S)).Valid x P Q fun _ => P :=
  valid_through isMask (P.side 0 • x) (fun _ _ hp _ => ⟨isMask.masked_self _, hp 0⟩)
    fun _ _ hp _ => ⟨isMask.masked_self _, hp 0⟩

/-- **Contract:** from "`P` or `P`" infer `P`. -/
def contract (mask : Law G) : Inference G X (Option S) := single 1 mask (fun p _ => p 0) (fun _ q => q 0) fun _ => 1

theorem valid_contract (isMask : IsMask P.mask) :
    (contract P.mask : Inference G X (Option S)).Valid x P P fun _ => P where
  mask := isMask
  nonempty := Finset.singleton_nonempty _
  permutes _ _ := Set.bijOn_id _
  dummy _ _ _ _ hp hq := ⟨none, Finset.mem_singleton_self _, (isMask.masked_iff (hp 0)).2 (hq 0)⟩
  real u _ p q hp hq _ _ _ _ _ k hk j := by
    rcases F2.eq_zero_or_one j with rfl | rfl
    · exact (isMask.masked_iff (hp 0)).1 ⟨k, hk, one_smul ..⟩
    · rw [add_assoc]
      exact (isMask.masked_iff (hq 0)).1 ⟨k, hk, one_smul ..⟩

/-- **Chain:** from `z₁ ∼ z₂` and `z₀ ∼ z₁` infer `z₀ ∼ z₂`. Alice takes the middle two of the four points (Figure
2). -/
def chain (mask : Law G) : Inference G X (Option S) := single 0 mask (fun _ q => q 1) (fun p _ => p 0) fun _ => 1

theorem valid_chain [Finite G] (H : Subgroup G) (z₀ z₁ z₂ : G) :
    (chain (uniformIn H) : Inference G X (Option S)).Valid x (.of H z₁ z₂) (.of H z₀ z₁) fun _ => .of H z₀ z₂ :=
  valid_through (R := .of H z₀ z₂) (isMask_uniformIn H) (z₁ • x) (fun _ _ hp hq => ⟨hq 1, hp 0⟩)
    fun _ _ hp hq => ⟨hq 1, hp 0⟩

/-! ## Splitting into cases -/

open Classical in
/-- **Refine:** a coset of `H` is split into cosets of a smaller subgroup `H'`, with representatives `t`. Bob's mask
permutes these cosets, and he works out which is where. -/
def refine [Finite G] [DecidableEq S] (x : X) (H' : Subgroup G) (cases : List S) (t : S → G) : Inference G X S where
  either := 0
  slots := cases.toFinset
  mask := uniformIn H'
  pair _ q τ j := if j = 0 then x else t τ • q 0
  slot h τ := (cases.find? fun σ => t σ * h * (t τ)⁻¹ ∈ H').getD τ
  undo _ := 1

section
variable [Finite G] [DecidableEq S] {H H' : Subgroup G} {cases : List S} {t : S → G}
  (cover : ∀ h, h ∈ H ↔ ∃ τ ∈ cases, h * (t τ)⁻¹ ∈ H')
include cover

theorem slot_refine {h : G} (hh : h ∈ H) {τ : S} (hτ : τ ∈ cases) :
    (refine x H' cases t).slot h τ ∈ cases ∧ t ((refine x H' cases t).slot h τ) * h * (t τ)⁻¹ ∈ H' := by
  classical
  obtain ⟨σ, hσ, mem⟩ := (cover _).1 (H.mul_mem ((cover (t τ)).2 ⟨τ, hτ, by simp⟩) (H.inv_mem hh))
  obtain ⟨σ', found⟩ := Option.isSome_iff_exists.1 <| (List.find?_isSome (p := fun σ => t σ * h * (t τ)⁻¹ ∈ H')).2
    ⟨σ, hσ, by simpa [mul_assoc] using H'.inv_mem mem⟩
  simp only [refine, found, Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

theorem valid_refine (distinct : ∀ τ ∈ cases, ∀ σ ∈ cases, t τ * (t σ)⁻¹ ∈ H' → τ = σ) (z : G) :
    (refine x H' cases t).Valid x P (.of H 1 z) fun τ => .of H' 1 (t τ * z) where
  mask := isMask_uniformIn H'
  nonempty := ((cover 1).1 H.one_mem).imp fun _ h => List.mem_toFinset.2 h.1
  permutes h hh := by
    replace hh : h ∈ H := mem_support_uniformIn.1 hh
    have spec {τ} (hτ : τ ∈ cases.toFinset) := slot_refine (x := x) cover hh (List.mem_toFinset.1 hτ)
    refine ⟨fun τ hτ => List.mem_toFinset.2 (spec hτ).1, fun τ hτ σ hσ eq => ?_, fun σ hσ => ?_⟩
    · refine distinct τ (List.mem_toFinset.1 hτ) σ (List.mem_toFinset.1 hσ) ?_
      simpa [eq, mul_assoc] using H'.mul_mem (H'.inv_mem (spec hτ).2) (spec hσ).2
    · replace hσ : σ ∈ cases := List.mem_toFinset.1 hσ
      obtain ⟨τ, hτ, mem⟩ := (cover _).1 (H.mul_mem ((cover (t σ)).2 ⟨σ, hσ, by simp⟩) hh)
      replace hτ := List.mem_toFinset.2 hτ
      exact ⟨τ, hτ, distinct _ (spec hτ).1 σ hσ (by simpa [mul_assoc] using H'.mul_mem (spec hτ).2 (H'.inv_mem mem))⟩
  dummy u hu _ q _ hq := by
    obtain rfl := hu rfl
    obtain ⟨h, hh, eq⟩ := hq 0
    obtain ⟨τ, hτ, mem⟩ := (cover _).1 (H.inv_mem (mem_support_uniformIn.1 hh))
    exact ⟨τ, List.mem_toFinset.2 hτ, t τ * h, by simpa [refine] using H'.inv_mem mem,
      by simp [refine, eq, Literal.of, mul_smul]⟩
  real u hu _ q _ _ h hh eq τ hτ k hk j := by
    obtain rfl := hu rfl
    rcases F2.eq_zero_or_one j with rfl | rfl
    · exact ⟨k, hk, show (1 : G) • k • x = k • (1 : G) • x by simp⟩
    · have mem := (slot_refine (x := x) cover (mem_support_uniformIn.1 hh) (List.mem_toFinset.1 hτ)).2
      generalize (refine x H' cases t).slot h τ = σ at mem
      refine ⟨_, mem_support_uniformIn.2 (H'.mul_mem (mem_support_uniformIn.1 hk) mem), ?_⟩
      show (1 : G) • k • t σ • q 0 = _ • (t τ * z) • x
      simp [eq, Literal.of, mul_smul]

end
end Inference

/-! ## Swap and shift, which cost no round of their own -/

/-- The key `g` takes masked sides of `P` to masked sides of `P'`, in reverse order if `flip = 1`. -/
def Literal.ShiftsTo (P P' : Literal G) (g : G) (flip : F2) : Prop :=
  ∀ h ∈ P.mask.support, ∀ b, ∃ h' ∈ P'.mask.support, g * h * P.side (b + flip) = h' * P'.side b

theorem Literal.ShiftsTo.heldBy {g : G} {flip v : F2} {p : F2 → X} (shift : P.ShiftsTo P' g flip)
    (hp : P.HeldBy x p v) : P'.HeldBy x (fun j => g • p (j + flip)) v := fun j => by
  obtain ⟨k, hk, eq⟩ := hp (j + flip)
  obtain ⟨k', hk', eq'⟩ := shift k hk (v + j)
  exact ⟨k', hk', by simp only [eq, smul_smul, ← add_assoc, ← mul_assoc, eq']⟩

section
variable [Finite G] {H H' : Subgroup G} {g z₀ z₁ z₀' z₁' : G}

/-- **Shift.** -/
theorem Literal.shiftsTo_of (le : ∀ h ∈ H, g * h * g⁻¹ ∈ H') (h₀ : z₀' * (g * z₀)⁻¹ ∈ H') (h₁ : z₁' * (g * z₁)⁻¹ ∈ H') :
    (of H z₀ z₁).ShiftsTo (of H' z₀' z₁') g 0 := by
  intro h hh b
  have side {z z' : G} (hz : z' * (g * z)⁻¹ ∈ H') : ∃ h' ∈ (uniformIn H').support, g * h * z = h' * z' :=
    ⟨_, mem_support_uniformIn.2 (H'.mul_mem (le h (mem_support_uniformIn.1 hh)) (H'.inv_mem hz)), by simp [mul_assoc]⟩
  rcases F2.eq_zero_or_one b with rfl | rfl
  exacts [side h₀, side h₁]

/-- **Swap.** -/
theorem Literal.ShiftsTo.swap (h : (of H z₁ z₀).ShiftsTo P' g 0) : (of H z₀ z₁).ShiftsTo P' g 1 := by
  intro k hk b
  rcases F2.eq_zero_or_one b with rfl | rfl
  exacts [h k hk 0, h k hk 1]

end

/-- Shift the first premise, and then apply the inference. -/
def Inference.shifted (I : Inference G X S) (g : G) (flip : F2) : Inference G X S :=
  { I with pair := fun p => I.pair fun j => g • p (j + flip) }

theorem Inference.Valid.shifted {I : Inference G X S} {R : S → Literal G} {g : G} {flip : F2} (h : I.Valid x P' Q R)
    (shift : P.ShiftsTo P' g flip) : (I.shifted g flip).Valid x P Q R :=
  ⟨h.mask, h.nonempty, h.permutes, fun u hu _ q hp => h.dummy u hu _ q (shift.heldBy hp),
    fun u hu _ q hp => h.real u hu _ q (shift.heldBy hp)⟩

end KeysThatCompose.Derivations

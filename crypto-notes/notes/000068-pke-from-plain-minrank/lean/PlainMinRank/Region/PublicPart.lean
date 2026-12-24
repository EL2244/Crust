import PlainMinRank.Region.Draw
import PlainMinRank.Rules.Monotone

/-!
# Public parts (Definition 6.3)

In Part III the noise of a pad depends on its public elements. Both are functions of a *public part* `σ`, which many samples
share. The paper asks that these functions be efficient. Here they are affine in a *view* of the public part, and we call them
*known*. When two independent public parts are joined, the view includes all products of one entry from each. That is harmless,
since a hybrid step only has one of the two in its challenge.
-/

noncomputable section
namespace PlainMinRank
open Complexity Matrix

/-- A random object, and what the attacker is shown of it. -/
structure PublicPart where
  (Ω View : Type)
  [group : AddCommGroup View]
  dist : Law Ω
  view : Ω → View

attribute [instance] PublicPart.group

variable {Ω Ω' ι V W : Type} [Fintype ι] [AddCommGroup V] [AddCommGroup W] {𝒟 : Tests} {ε ε' δ : ℝ} {π π' : PublicPart}

/-- Coins can be fixed, except for a few. -/
theorem Tests.Near.bind_mostly (coins : Law Ω) {μ ν : Ω → Law V} {good : Ω → Prop} (hε : 0 ≤ ε)
    (rare : (coins.pr fun ω => ¬good ω) ≤ δ) (h : ∀ ω, good ω → 𝒟.Near ε (μ ω) (ν ω)) :
    𝒟.Near (ε + δ) (coins.bind μ) (coins.bind ν) := fun D hD a ha => by
  rw [Law.ex_bind, Law.ex_bind, ← Law.ex_sub]
  have nonneg (ρ : Law V) := ρ.const_le_ex fun x => (𝒟.bounded D hD (a x)).1
  have le_one (ρ : Law V) := ρ.ex_le_const fun x => (𝒟.bounded D hD (a x)).2
  refine (coins.abs_ex_le _).trans ((coins.ex_le_add_pr (bad := fun ω => ¬good ω) hε (fun ω => ?_)
    fun ω g => h ω (not_not.1 g) D hD a ha).trans (by linarith))
  exact abs_sub_le_of_nonneg_of_le (nonneg _) (le_one _) (nonneg _) (le_one _)

namespace PublicPart

/-- The bits that are affine in each of two public parts. -/
def Biaffine (π π' : PublicPart) : Type := {f : π.Ω × π'.Ω → F2 //
  (∀ x', AffineIn π.view fun x => f (x, x')) ∧ ∀ x, AffineIn π'.view fun x' => f (x, x')}

/-- The view of two public parts consists of all these bits. -/
def jointView (π π' : PublicPart) (x : π.Ω × π'.Ω) (f : Biaffine π π') : F2 := f.1 x

/-- Two independent public parts, taken as one. -/
abbrev prod (π π' : PublicPart) : PublicPart := ⟨π.Ω × π'.Ω, Biaffine π π' → F2, π.dist.prod π'.dist, jointView π π'⟩

/-- A uniform element that is shown in full. -/
abbrev uniform (A : Type) [AddCommGroup A] [Finite A] : PublicPart := ⟨A, A, unif A, fun x => x⟩

/-- A public part, together with an independent uniform element that is shown in full. -/
abbrev withUniform (π : PublicPart) (A : Type) [AddCommGroup A] [Finite A] : PublicPart :=
  ⟨π.Ω × A, π.View × A, π.dist.prod (unif A), fun y => (π.view y.1, y.2)⟩

/-- What is affine in each of two public parts is affine in their joint view. -/
theorem known_prod [Module F2 V] [Finite V] {f : π.Ω × π'.Ω → V} (left : ∀ x', AffineIn π.view fun x => f (x, x'))
    (right : ∀ x, AffineIn π'.view fun x' => f (x, x')) : AffineIn (π.prod π').view f := by
  let e := (Module.finBasis F2 V).equivFun
  have : AffineIn (jointView π π') fun x => e (f x) := .pi fun i =>
    (AffineIn.refl (jointView π π')).additive (fun y : Biaffine π π' → F2 => y ⟨fun x => e (f x) i,
      fun x' => (left x').additive (e · i) (by simp), fun x => (right x).additive (e · i) (by simp)⟩) fun _ _ => rfl
  exact (this.additive e.symm (map_add _)).congr fun x => (e.symm_apply_apply _).symm

end PublicPart

/-- Proves that a formula is affine in two joined public parts, one at a time. -/
macro "biaffine" : tactic => `(tactic| (apply PublicPart.known_prod <;> (try dsimp only) <;> affine))

/-- The code of a public list, as a function of the public part. -/
abbrev codes [Module F2 V] (P : Ω → ι → V) (x : Ω) : Set V := code (P x)

/-- `T` is a function of the public part and of independent coins, and it looks uniform given the public part. -/
def Tests.Fools [Finite V] (𝒟 : Tests) (ε : ℝ) (π : PublicPart) (μ : Law Ω) (T : π.Ω → Ω → V) : Prop :=
  𝒟.Pseudorandom ε (π.dist.prod μ) (fun p => π.view p.1) fun p => T p.1 p.2

/-- The elements whose parts all lie in a public code form a public code. -/
theorem exists_code_of_parts {G : Type} [Fintype G] [Module F2 V] [Module F2 W] {P : π.Ω → ι → V} (hP : AffineIn π.view P)
    (parts : W ≃+ (G → V)) : ∃ P' : π.Ω → G × ι → W, AffineIn π.view P' ∧
      ∀ x y, y ∈ code (P' x) ↔ ∀ g, parts y g ∈ code (P x) := by
  classical
  refine ⟨fun x k => parts.symm fun g => if g = k.1 then P x k.2 else 0, by affine, fun x y => ?_⟩
  have eq (s g) : parts (codeword (fun k : G × ι => parts.symm fun g => if g = k.1 then P x k.2 else 0) s) g =
      codeword (P x) fun k => s (g, k) := by
    rw [show parts (codeword _ s) = _ from map_codeword parts.toAddMonoidHom _ s]
    simp [codeword, Finset.sum_apply, Fintype.sum_prod_type_right]
  refine ⟨fun ⟨s, hs⟩ g => hs ▸ ⟨_, (eq s g).symm⟩, fun h => ?_⟩
  choose s hs using fun g => mem_code.1 (h g)
  exact ⟨fun k => s k.1 k.2, parts.injective (funext fun g => (eq _ g).trans (hs g))⟩

namespace Tests.Fools
variable [Finite V] [Finite W] {μ : Law Ω} {μ' : Law Ω'} {T : π.Ω → Ω → V}

theorem mono (h : 𝒟.Fools ε π μ T) (le : ε ≤ ε') : 𝒟.Fools ε' π μ T := Pseudorandom.mono h le

theorem image (h : 𝒟.Fools ε π μ T) (φ : V → W) (onto : Function.Surjective φ)
    (additive : ∀ x y, φ (x + y) = φ x + φ y := by intros; rfl) : 𝒟.Fools ε π μ fun x ω => φ (T x ω) :=
  Pseudorandom.image h (.mk' φ additive) onto

/-- The rule (Masking), with fresh coins. -/
theorem add_known (h : 𝒟.Fools ε π μ T) (μ' : Law Ω') (f : π.Ω → Ω' → V)
    (known : ∀ ω', AffineIn π.view fun x => f x ω' := by affine) : 𝒟.Fools ε π (μ.prod μ') fun x p => T x p.1 + f x p.2 := by
  have : 𝒟.Pseudorandom ε ((π.dist.prod μ).prod μ') (fun p => π.view p.1.1) fun p => T p.1.1 p.1.2 + f p.1.1 p.2 :=
    .fix_right fun ω' _ => Pseudorandom.add h (fun p => f p.1 ω') (fun _ => rfl) ((known ω').comap _) (.refl _)
  exact this

/-- The rule (Uniform-secret). -/
theorem fresh [Module F2 V] (h : 𝒟.Fools ε π μ T) (Λ : π.Ω → W →+ V) (E : π.Ω → Ω → V)
    (known : ∀ U, AffineIn π.view fun x => Λ x U) (eq : ∀ x ω, ∃ U, Λ x U = T x ω + E x ω) :
    𝒟.Fools ε π (μ.prod (unif W)) fun x p => Λ x p.2 + E x p.1 := by
  choose U eq using eq
  refine Pseudorandom.of_eq (h.add_known (unif W) (fun x U => Λ x U) known) ?_
  to_expectations
  match_sample x
  match_sample ω
  draw U' from (unif W) adding U x ω
  rw [map_add, eq, show Λ x U' + (T x ω + E x ω) + E x ω = T x ω + Λ x U' by cancel_pairs]

/-- The same for a public list. -/
theorem fresh_secret [Module F2 V] (h : 𝒟.Fools ε π μ T) {P : π.Ω → ι → V} {E : π.Ω → Ω → V} (hP : AffineIn π.view P)
    (mem : ∀ x ω, T x ω + E x ω ∈ code (P x)) :
    𝒟.Fools ε π ((unif (ι → F2)).prod μ) fun x p => codeword (P x) p.1 + E x p.2 :=
  have fresh : 𝒟.Fools ε π (μ.prod (unif (ι → F2))) fun x p => codeword (P x) p.2 + E x p.1 :=
    h.fresh (fun x => (Fintype.linearCombination F2 (P x)).toAddMonoidHom) E
      (fun s => show AffineIn π.view fun x => codeword (P x) s by affine) mem
  Pseudorandom.of_eq fresh (by same_law)

/-- The rule (Substitution). -/
theorem subst {T : π.Ω → Ω × W → V} {T' : π'.Ω → Ω' → W} (h : 𝒟.Fools ε π (μ.prod (unif W)) T) (h' : 𝒟.Fools ε' π' μ' T')
    (hT : ∀ x ω, Affine fun U => T x (ω, U) := by dsimp only; affine) :
    𝒟.Fools (ε' + ε) (π.prod π') (μ.prod μ') fun x ω => T x.1 (ω.1, T' x.2 ω.2) := by
  refine (Pseudorandom.subst (μ := π.dist.prod μ) (σ := fun p => π.view p.1) (fun p U => T p.1 (p.2, U))
    (fun p p' => PublicPart.jointView π π' (p.1, p'.1)) h h' (fun p => hT p.1 p.2)
    (fun p' => .pi fun f => (f.2.1 p'.1).comap Prod.fst) fun p => .pi fun f => (f.2.2 p.1).comap Prod.fst).of_eq ?_
  same_law

end Tests.Fools

end PlainMinRank

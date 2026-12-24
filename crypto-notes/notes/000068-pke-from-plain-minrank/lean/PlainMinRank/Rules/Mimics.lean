import PlainMinRank.Rules.Pads

/-!
# Imitating a law inside a set

A design need not be samplable, and its secrets need only exist. So most designed objects are described completely by two things:
the law that they cannot be told from, and a set in which they always lie.
-/

noncomputable section
namespace PlainMinRank.Tests
open Complexity

variable {Ω U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

/-- Some random element that is indistinguishable from `ρ` always lies in `S`. -/
def Mimics (𝒟 : Tests) (ε : ℝ) (ρ : Law V) (S : Set V) : Prop := ∃ P : Law V, 𝒟.Near ε P ρ ∧ ∀ x ∈ P.support, x ∈ S

/-- Some pseudorandom element always lies in `S`. -/
abbrev PseudorandomIn [Finite V] (𝒟 : Tests) (ε : ℝ) (S : Set V) : Prop := 𝒟.Mimics ε (unif V) S

namespace Mimics
variable {𝒟 : Tests} {ε ε' δ : ℝ} {ρ ρ' : Law V} {S S' : Set V}

theorem of_support (hε : 0 ≤ ε) (h : ∀ x ∈ ρ.support, x ∈ S) : 𝒟.Mimics ε ρ S := ⟨ρ, .of_eq hε rfl, h⟩

theorem mono (h : 𝒟.Mimics ε ρ S) (le : ε ≤ ε') : 𝒟.Mimics ε' ρ S := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem weaken (h : 𝒟.Mimics ε ρ S) (sub : ∀ x ∈ S, x ∈ S') : 𝒟.Mimics ε ρ S' :=
  h.imp fun _ h => ⟨h.1, fun x hx => sub x (h.2 x hx)⟩

theorem congr (h : 𝒟.Mimics ε ρ S) (eq : ρ = ρ') : 𝒟.Mimics ε ρ' S := eq ▸ h

theorem trans (h : 𝒟.Mimics ε ρ S) (near : 𝒟.Near ε' ρ ρ') : 𝒟.Mimics (ε + ε') ρ' S :=
  h.imp fun _ h => ⟨h.1.trans near, h.2⟩

theorem map {T : Set W} (h : 𝒟.Mimics ε ρ S) (f : V → W) (maps : ∀ x ∈ S, f x ∈ T) (hf : Affine f := by affine) :
    𝒟.Mimics ε (ρ.map f) T := by
  obtain ⟨P, near, inside⟩ := h
  refine ⟨P.map f, near.map f hf, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hy
  exact maps x (inside x hx)

/-- The imitation may depend on the coins in any way. -/
theorem bind (coins : Law Ω) {ρ : Ω → Law V} (h : ∀ ω ∈ coins.support, 𝒟.Mimics ε (ρ ω) S) : 𝒟.Mimics ε (coins.bind ρ) S := by
  have (ω : Ω) : ∃ P : Law V, ω ∈ coins.support → 𝒟.Near ε P (ρ ω) ∧ ∀ x ∈ P.support, x ∈ S := by
    by_cases hω : ω ∈ coins.support
    exacts [(h ω hω).imp fun _ h _ => h, ⟨ρ ω, fun h => (hω h).elim⟩]
  choose P hP using this
  refine ⟨coins.bind P, .bind coins fun ω hω => (hP ω hω).1, fun x hx => ?_⟩
  obtain ⟨ω, hω, hx⟩ := Law.mem_support_bind.1 hx
  exact (hP ω hω).2 x hx

/-- Two imitations in a row, of which the second depends on the first. The second is replaced first. -/
theorem combine {ρ' : Law W} {T : Set U} (h : 𝒟.Mimics ε ρ S) (f : V → W → U)
    (next : ∀ x ∈ S, 𝒟.Mimics ε' ρ' {y | f x y ∈ T}) (left : ∀ y, Affine fun x => f x y := by affine)
    (right : ∀ x, Affine fun y => f x y := by affine) : 𝒟.Mimics (ε' + ε) (ρ.bind fun x => ρ'.map (f x)) T := by
  obtain ⟨P, near, inside⟩ := h
  exact (bind P fun x hx => (next x (inside x hx)).map (f x) (fun _ h => h) (right x)).trans (near.process' ρ' f left)

/-- Independent copies. -/
theorem iid (h : 𝒟.Mimics ε ρ S) (ι : Type) [Fintype ι] : 𝒟.Mimics (Fintype.card ι * ε) (ρ.iid ι) {x | ∀ i, x i ∈ S} := by
  obtain ⟨P, near, inside⟩ := h
  exact ⟨P.iid ι, Near.pi fun _ => near, fun x hx i => inside _ (Law.mem_support_pi.1 hx i)⟩

/-- A rare failure can be mended. -/
theorem of_mostly {x₀ : V} (mem : x₀ ∈ S) (bad : ρ.pr (· ∉ S) ≤ δ) : 𝒟.Mimics δ ρ S := by
  classical
  refine ⟨ρ.map fun x => if x ∈ S then x else x₀, ?_, fun y hy => ?_⟩
  · exact Near.of_agree (P := ρ) (Y := fun x => x) ((ρ.pr_mono fun x ne good => ne (ite_eq_left good)).trans bad)
  · obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 hy
    split_ifs with good
    exacts [good, mem]

/-- A random affine map that almost always lands in `T`. -/
theorem process {T : Set W} {y₀ : W} (h : 𝒟.Mimics ε ρ S) (coins : Law Ω) (f : V → Ω → W) (mem : y₀ ∈ T)
    (bad : ∀ x ∈ S, (coins.pr fun ω => f x ω ∉ T) ≤ δ) (hf : ∀ ω, Affine fun x => f x ω := by affine) :
    𝒟.Mimics (δ + ε) (coins.bind fun ω => ρ.map fun x => f x ω) T := by
  obtain ⟨P, near, inside⟩ := h
  exact ((bind P (ρ := fun x => coins.map (f x)) fun x hx => of_mostly mem (bad x (inside x hx))).trans
    (near.process' coins f hf)).congr (by same_law)

variable [Finite V] [Finite W]

theorem image {T : Set W} (h : 𝒟.PseudorandomIn ε S) (π : V →+ W) (onto : Function.Surjective π) (maps : ∀ x ∈ S, π x ∈ T) :
    𝒟.PseudorandomIn ε T := (h.map π maps).congr (law_of_surjective π onto)

/-- A pseudorandom element can be planted as any linear image of a larger one. -/
theorem lift [Module F2 V] [Module F2 W] (h : 𝒟.PseudorandomIn ε S) (π : W →+ V) (onto : Function.Surjective π) :
    𝒟.PseudorandomIn ε {y | π y ∈ S} := by
  obtain ⟨s, inverse⟩ := (π.toZModLinearMap 2).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  have section_ (x : V) : π (s x) = x := LinearMap.congr_fun inverse x
  refine (bind (unif W) fun y _ => h.map (fun x => y + s (π y + x)) fun x hx => ?_).congr ?_
  · rwa [Set.mem_ofPred_eq, map_add, section_, add_add_cancel_left]
  calc _ = (unif W).bind fun y => law fun x => y + s x :=
        Law.bind_congr _ fun y => law_comp (law_add_left (π y)) fun x => y + s x
    _ = (unif V).bind fun x => law fun y => y + s x := by same_law
    _ = _ := by simp only [law_add_right, Law.bind_const]

end Mimics
end PlainMinRank.Tests

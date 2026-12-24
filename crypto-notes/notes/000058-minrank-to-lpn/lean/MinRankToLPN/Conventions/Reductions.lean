import MinRankToLPN.Conventions

/-!
# Randomized affine reductions

A reduction is given by the law `κ v` of its output on the input `v`. For fixed coins it is an affine map, and it sends the uniform law
to the uniform law. Therefore it sends pseudorandom laws to pseudorandom laws.
-/

noncomputable section
namespace MinRankToLPN.Conditioning
open PlainMinRank

variable {C J V W X : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] {𝒟 : Tests} {ε : ℝ}

theorem near_of_close {μ ν : Law V} (h : Close ε μ ν) : 𝒟.Near ε μ ν := fun D hD _ _ =>
  h.abs_ex_sub_le (fun _ => (𝒟.bounded D hD _).1) fun _ => (𝒟.bounded D hD _).2

/-- `κ v` is the law of `f v`, for a random affine map `f`. -/
def RandomAffine (κ : V → Law W) : Prop := ∃ F : Law {f : V → W // Affine f}, κ = fun v => F.map fun f => f.1 v

namespace RandomAffine
variable {κ : V → Law W}

theorem of_coins (coins : Law C) (f : V → C → W) (hf : ∀ c, Affine fun v => f v c) : RandomAffine fun v => coins.map (f v) :=
  ⟨coins.map fun c => ⟨_, hf c⟩, rfl⟩

theorem near (h : RandomAffine κ) {μ ν : Law V} (near : 𝒟.Near ε μ ν) : 𝒟.Near ε (μ.bind κ) (ν.bind κ) := by
  obtain ⟨F, rfl⟩ := h
  exact near.process' F _ fun f => f.2

theorem comp {κ' : W → Law X} (h : RandomAffine κ) (h' : RandomAffine κ') : RandomAffine fun v => (κ v).bind κ' := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, rfl⟩ := h'
  exact of_coins (F.prod G) (fun v p => p.2.1 (p.1.1 v)) fun p => p.1.2.map p.2.2

theorem after (h : RandomAffine κ) (f : X → V) (add : ∀ x y, f (x + y) = f x + f y) : RandomAffine fun x => κ (f x) :=
  (of_coins (.pure ()) (fun x _ => f x) fun _ => (AffineIn.refl _).additive f add).comp h

theorem map (h : RandomAffine κ) (f : W → X) (add : ∀ x y, f (x + y) = f x + f y) : RandomAffine fun v => (κ v).map f :=
  h.comp (of_coins (.pure ()) (fun x _ => f x) fun _ => (AffineIn.refl _).additive f add)

theorem bind (coins : Law C) {κ : C → V → Law W} (h : ∀ c, RandomAffine (κ c)) :
    RandomAffine fun v => coins.bind fun c => κ c v := by
  choose F h using h
  obtain rfl := funext h
  exact ⟨coins.bind F, rfl⟩

theorem prod {κ' : V → Law X} (h : RandomAffine κ) (h' : RandomAffine κ') : RandomAffine fun v => (κ v).prod (κ' v) := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, rfl⟩ := h'
  exact of_coins (F.prod G) (fun v p => (p.1.1 v, p.2.1 v)) fun p => p.1.2.pair p.2.2

theorem pi [Finite J] {κ : J → V → Law W} (h : ∀ j, RandomAffine (κ j)) : RandomAffine fun v => Law.pi fun j => κ j v := by
  choose F h using h
  simp only [h, Law.pi_map]
  exact of_coins (Law.pi F) (fun v f j => (f j).1 v) fun f => .pi fun j => (f j).2

end RandomAffine

variable [Finite V] [Finite W] [Finite X]

/-- A random affine map that preserves the uniform law. -/
structure IsReduction (κ : V → Law W) : Prop where
  affine : RandomAffine κ
  uniform : (unif V).bind κ = unif W

namespace IsReduction
variable {κ : V → Law W}

theorem near (h : IsReduction κ) {μ : Law V} (near : 𝒟.Near ε μ (unif V)) : 𝒟.Near ε (μ.bind κ) (unif W) :=
  h.uniform ▸ h.affine.near near

theorem comp {κ' : W → Law X} (h : IsReduction κ) (h' : IsReduction κ') : IsReduction fun v => (κ v).bind κ' :=
  ⟨h.affine.comp h'.affine, by rw [← Law.bind_bind, h.uniform, h'.uniform]⟩

theorem prod_bind_prod {α β : Type} (μ : Law α) (κ : α → Law β) :
    ((μ.prod μ).bind fun p => (κ p.1).prod (κ p.2)) = (μ.bind κ).prod (μ.bind κ) :=
  μ.bind_congr fun a => Law.bind_comm μ (κ a) fun b x => (κ b).map fun y => (x, y)

/-- Run the reduction on two inputs, with independent coins. -/
theorem both (h : IsReduction κ) : IsReduction fun p : V × V => (κ p.1).prod (κ p.2) :=
  ⟨(h.affine.after Prod.fst fun _ _ => rfl).prod (h.affine.after Prod.snd fun _ _ => rfl),
    by rw [← unif_prod_unif, prod_bind_prod, h.uniform, unif_prod_unif]⟩

end IsReduction
end MinRankToLPN.Conditioning

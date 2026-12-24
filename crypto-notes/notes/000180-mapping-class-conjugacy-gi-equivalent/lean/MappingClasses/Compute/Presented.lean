import MappingClasses.Compute.Cusps

/-!
# Comparing maps of the cusps

A map `f` of the cusps *keeps* a member of the modular group if it conjugates it to another member. A lift keeps a
subgroup of finite index, since it keeps the deck group. The *shape* that `f` gives to a Farey triangle is the triple of
the images of its corners, which matters only up to the modular group. Triangles in one orbit of the kept subgroup get
the same shape, and the shapes determine `f` up to the modular group (`exists_eq_of_congruent`).

We call `f` *presented* if an algorithm can apply it to cusps, and can colour the edges with polynomially many colours
so that edges of the same colour lie in one such orbit. A composition of presented maps is presented. To decide whether
two presented maps are equal, we compare them on one triangle for each pair of colours.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Compressed

section Subgroups

variable {f g : Cusp → Cusp} {H K : Subgroup (Perm Cusp)} {γ δ : Perm Cusp} {n m : ℕ} {c d : Chord → ℕ}

/-- The members of the modular group that `f` conjugates into `K`. -/
def pullback (f : Cusp → Cusp) (K : Subgroup (Perm Cusp)) : Subgroup (Perm Cusp) where
  carrier := {γ | γ ∈ modular ∧ ∃ μ ∈ K, ∀ x, f (γ x) = μ (f x)}
  one_mem' := ⟨one_mem _, 1, one_mem _, fun _ => rfl⟩
  mul_mem' := fun ⟨hγ, μ, hμ, eq⟩ ⟨hδ, ν, hν, eq'⟩ => ⟨mul_mem hγ hδ, μ * ν, mul_mem hμ hν, by simp [eq, eq']⟩
  inv_mem' := fun ⟨hγ, μ, hμ, eq⟩ => ⟨inv_mem hγ, μ⁻¹, inv_mem hμ, fun x => μ.injective (by rw [← eq]; simp)⟩

/-- The members of the modular group that `f` conjugates into the modular group. -/
abbrev keeps (f : Cusp → Cusp) : Subgroup (Perm Cusp) := pullback f modular

theorem Colors.mono (h : Colors H n c) (le : H ≤ K) : Colors K n c :=
  ⟨h.lt, fun γ hγ δ hδ eq => le (h.mem γ hγ δ hδ eq)⟩

private theorem pair_lt {i j : ℕ} (hi : i < n) (hj : j < m) : i * m + j < n * m := by nlinarith

private theorem pair_inj {i j i' j' : ℕ} (hj : j < m) (hj' : j' < m) (eq : i * m + j = i' * m + j') :
    i = i' ∧ j = j' := by
  obtain rfl : i = i' := by nlinarith
  omega

/-- For an intersection we use pairs of colours. -/
theorem Colors.inf (h : Colors H n c) (h' : Colors K m d) : Colors (H ⊓ K) (n * m) fun E => c E * m + d E :=
  ⟨fun E => pair_lt (h.lt E) (h'.lt E), fun γ hγ δ hδ eq =>
    (pair_inj (h'.lt _) (h'.lt _) eq).imp (h.mem γ hγ δ hδ) (h'.mem γ hγ δ hδ)⟩

/-- For a pullback, an edge also gets the colour of the edge at which its image begins. -/
theorem Colors.pullback (h : Colors (keeps f) n c) (injective : Function.Injective f) (h' : Colors K m d) :
    Colors (pullback f K) (n * m) fun E => c E * m + d (edgeOf (ofChord (f E.1, f E.2))) := by
  refine ⟨fun E => pair_lt (h.lt E) (h'.lt _), fun γ hγ δ hδ eq => ?_⟩
  obtain ⟨first, second⟩ := pair_inj (h'.lt _) (h'.lt _) eq
  obtain ⟨mem, μ, hμ, carries⟩ := h.mem γ hγ δ hδ first
  have moved (x : Cusp) : f (γ x) = μ (f (δ x)) := by simpa using carries (δ x)
  have := h'.mem _ (ofChord_mem _) _ (ofChord_mem _) second
  simp only [moved, modular.ofChord_apply hμ (injective.ne (farey_base.map hδ).ne), mul_inv_cancel_right] at this
  exact ⟨mem, μ, this, carries⟩

/-- The image under `f` of the triangle to which `γ` takes the base triangle. -/
def shape (f : Cusp → Cusp) (γ : Perm Cusp) : Cusp × Cusp × Cusp := (f (γ ⊤), f (γ 0), f (γ 1))

/-- The modular group takes one triple to the other. -/
def Congruent (s t : Cusp × Cusp × Cusp) : Prop := ∃ μ ∈ modular, μ s.1 = t.1 ∧ μ s.2.1 = t.2.1 ∧ μ s.2.2 = t.2.2

theorem Congruent.refl (s : Cusp × Cusp × Cusp) : Congruent s s := ⟨1, one_mem _, rfl, rfl, rfl⟩

theorem Congruent.symm {s t : Cusp × Cusp × Cusp} : Congruent s t → Congruent t s :=
  fun ⟨μ, hμ, h₁, h₂, h₃⟩ => ⟨μ⁻¹, inv_mem hμ, by simp [← h₁, ← h₂, ← h₃]⟩

theorem Congruent.trans {s t u : Cusp × Cusp × Cusp} : Congruent s t → Congruent t u → Congruent s u :=
  fun ⟨μ, hμ, h⟩ ⟨ν, hν, h'⟩ => ⟨ν * μ, mul_mem hν hμ, by simp [h, h']⟩

theorem congruent_shape (h : γ * δ⁻¹ ∈ keeps f) : Congruent (shape f δ) (shape f γ) :=
  let ⟨_, μ, hμ, eq⟩ := h
  ⟨μ, hμ, by simp [shape, ← eq]⟩

/-- **Rigidity.** Two maps that give every triangle the same shape differ by a member of the modular group. -/
theorem exists_eq_of_congruent (injective : Function.Injective f)
    (same : ∀ γ ∈ modular, Congruent (shape f γ) (shape g γ)) : ∃ μ ∈ modular, ∀ x, μ (f x) = g x := by
  obtain ⟨μ, hμ, h₁, h₂, -⟩ := same 1 (one_mem _)
  refine ⟨μ, hμ, fun x => ?_⟩
  obtain ⟨y, edge⟩ := exists_farey x
  refine (farey_base.induction (P := fun x y => μ (f x) = g x ∧ μ (f y) = g y) ⟨h₁, h₂⟩ (fun _ _ _ => .symm)
    (fun x y z t h => ⟨h.2, ?_⟩) edge).1
  obtain ⟨ν, hν, moves⟩ := same _ (ofEdge_mem x y)
  simp only [shape, ← apex_edgeOf (ofEdge_mem x y), t.farey.ofEdge_top, t.farey.ofEdge_zero, t.apex_eq] at moves
  rw [modular.ext hμ hν (injective.ne t.farey.ne) (h.1.trans moves.1.symm) (h.2.trans moves.2.1.symm), moves.2.2]

end Subgroups

variable {A B : Type} {e : A → Tree} {e' : B → Tree} {f g : A → Cusp → Cusp} {γ : A → Perm Cusp} {x : A → Cusp}

/-- An algorithm can apply the injective map `f a`, and can colour the edges so that those of the same colour lie in one
orbit of the subgroup that it keeps. -/
structure Presented (e : A → Tree) (f : A → Cusp → Cusp) : Prop where
  injective : ∀ a, Function.Injective (f a)
  ptime : PTime (ext e fun _ => Cusp) fun p => f p.1 p.2
  colors : ∃ (n : A → ℕ) (c : A → Chord → ℕ), PTime e n ∧ PTime (ext e fun _ => Chord) (fun p => c p.1 p.2) ∧
    ∀ a, Colors (keeps (f a)) (n a) (c a)

namespace Presented

theorem pull (h : Presented e f) (b : B → A) (hb : PTree e' fun a => e (b a)) : Presented e' fun a => f (b a) :=
  let ⟨n, c, hn, hc, colors⟩ := h.colors
  ⟨fun _ => h.injective _, h.ptime.pull (fun p : Σ _, Cusp => ⟨b p.1, p.2⟩) (hb.ext_map fun _ => Cusp),
    fun a => n (b a), fun a => c (b a), hn.pull b hb,
    hc.pull (fun p : Σ _, Chord => ⟨b p.1, p.2⟩) (hb.ext_map fun _ => Chord), fun _ => colors _⟩

theorem apply (h : Presented e f) (hx : PTime e x) : PTime e fun a => f a (x a) := h.ptime.subst (f := f) hx

theorem _root_.MappingClasses.Compressed.Spelled.presented (h : Spelled e γ) : Presented e fun a => γ a :=
  ⟨fun a => (γ a).injective, h.weaken.apply .var, fun _ => 1, fun _ _ => 0, .const 1, .const 0, fun a =>
    ⟨fun _ => Nat.one_pos, fun δ hδ δ' hδ' _ =>
      have mem := mul_mem hδ (inv_mem hδ')
      ⟨mem, _, mul_mem (mul_mem (h.mem a) mem) (inv_mem (h.mem a)), by simp⟩⟩⟩

/-- A composition of presented maps is presented. -/
theorem comp (hf : Presented e f) (hg : Presented e g) : Presented e fun a => f a ∘ g a := by
  obtain ⟨n, c, hn, hc, colors⟩ := hf.colors
  obtain ⟨m, d, hm, hd, colors'⟩ := hg.colors
  have applyF := hf.ptime
  have applyG := hg.ptime
  exact ⟨fun a => (hf.injective a).comp (hg.injective a), by polytime, fun a => m a * n a,
    fun a E => d a E * n a + c a (edgeOf (ofChord (g a E.1, g a E.2))), by polytime, by polytime [Spelled.apply],
      fun a => ((colors' a).pullback (hg.injective a) (colors a)).mono fun γ ⟨hγ, μ, ⟨_, ν, hν, eq'⟩, eq⟩ =>
        ⟨hγ, ν, hν, by simp [eq, eq']⟩⟩

/-- One can decide whether two presented maps are equal. -/
theorem pdec_eq (hf : Presented e f) (hg : Presented e g) : PDec e fun a => f a = g a := by
  obtain ⟨W, hW, covers⟩ : ∃ W : A → List (List Bool), PTime e W ∧
      ∀ a, ∀ γ ∈ modular, ∃ u ∈ W a, γ * (spell u)⁻¹ ∈ keeps (f a) ⊓ keeps (g a) := by
    obtain ⟨n, c, hn, hc, colors⟩ := hf.colors
    obtain ⟨m, d, hm, hd, colors'⟩ := hg.colors
    have both (a : A) := (colors a).inf (colors' a)
    let color (a : A) (u : List Bool) := c a (edgeOf (spell u)) * m a + d a (edgeOf (spell u))
    exact ⟨fun a => [] :: transversal (fun u v => color a u = color a v) (n a * m a), by polytime [Spelled.apply],
      fun a _ => exists_representative (fresh_transversal (c := color a) (fun _ => (both a).lt _) fun _ _ => id)
        fun u v => (both a).mem _ (spell_mem u) _ (spell_mem v)⟩
  have applyF := hf.ptime
  have applyG := hg.ptime
  refine .congr (p := fun a => ∀ u ∈ [] :: W a, shape (f a) (spell u) = shape (g a) (spell u))
    (by polytime [Spelled.apply]) fun a => ⟨fun eq _ _ => by rw [eq], fun same => ?_⟩
  obtain ⟨μ, hμ, eq⟩ := exists_eq_of_congruent (g := g a) (hf.injective a) fun γ hγ =>
    let ⟨u, hu, mem⟩ := covers a γ hγ
    (congruent_shape mem.1).symm.trans (same u (.tail _ hu) ▸ congruent_shape mem.2)
  obtain ⟨h₁, h₂, -⟩ : f a ⊤ = g a ⊤ ∧ f a 0 = g a 0 ∧ f a 1 = g a 1 := by simpa [shape] using same [] (by simp)
  rw [modular.eq_one hμ ((hf.injective a).ne farey_base.ne) (by rw [eq, h₁]) (by rw [eq, h₂])] at eq
  exact funext eq

/-- One can decide whether a presented map keeps `γ`, because there is only one candidate for the conjugate. -/
theorem pdec_mem_keeps (hf : Presented e f) (hγ : Spelled e γ) : PDec e fun a => γ a ∈ keeps (f a) := by
  have applyF := hf.ptime
  have hμ : Spelled e fun a => carry (f a ⊤, f a 0) (f a (γ a ⊤), f a (γ a 0)) := by polytime [Spelled.apply]
  refine ((hf.comp hγ.presented).pdec_eq (hμ.presented.comp hf)).congr fun a =>
    ⟨fun ⟨_, μ, hμ, eq⟩ => ?_, fun eq => ⟨hγ.mem a, _, hμ.mem a, congrFun eq⟩⟩
  rw [carry_eq hμ ((hf.injective a).ne farey_base.ne) (eq _).symm (eq _).symm]
  exact funext eq

end Presented

end Compressed

end MappingClasses

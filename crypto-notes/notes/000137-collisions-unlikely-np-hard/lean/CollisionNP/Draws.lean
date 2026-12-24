import CollisionNP.Entropy

/-!
# What the proof needs to know about Sam

Sam answers in two stages: a uniform `x`, and then a uniform member of a set of `P(x)` choices. Membership in that set is
easy to check, and Merlin can prove upper bounds on the mean of `log P(x)`. Nothing else about Sam is used.

Independent draws of this kind form one larger draw of this kind. So a batch of queries counts as a single query, which
spares us from building algorithms that run one subroutine after another.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-- A draw in two stages: a uniform `x : X`, and then a uniform member of `choices x`. -/
structure Draw : Type 1 where
  (X Y : Type)
  [codedX : Coded X]
  [codedY : Coded Y]
  [fintypeX : Fintype X]
  [nonemptyX : Nonempty X]
  choices : X → Finset Y
  nonempty : ∀ x, (choices x).Nonempty

attribute [instance] Draw.codedX Draw.codedY Draw.fintypeX Draw.nonemptyX

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree}

/-- Independent uniform members of some sets are a uniform member of their product. -/
theorem pi_unifOn {k : ℕ} {Y : Fin k → Type} (s : ∀ i, Finset (Y i)) (h : ∀ i, (s i).Nonempty) :
    (Law.pi fun i => unifOn (s i) (h i)) = unifOn (Fintype.piFinset s) (Fintype.piFinset_nonempty.2 h) := by
  classical
  refine Law.ext_mass fun y => ?_
  simp only [Law.mass_pi, mass_unifOn, Fintype.mem_piFinset]
  split_ifs with all
  · simp [all, Fintype.card_piFinset]
  · obtain ⟨i, hi⟩ := not_forall.1 all
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem logb_card_piFinset {k : ℕ} {Y : Fin k → Type} (s : ∀ i, Finset (Y i)) (h : ∀ i, (s i).Nonempty) :
    Real.logb 2 #(Fintype.piFinset s) = ∑ i, Real.logb 2 #(s i) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  exact Real.logb_prod _ _ fun i _ => Nat.cast_ne_zero.2 (card_pos.2 (h i)).ne'

namespace Draw

/-- The law of the two stages together. -/
protected def law (Δ : Draw) : Law (Δ.X × Δ.Y) :=
  (unif Δ.X).bind fun x => (unifOn (Δ.choices x) (Δ.nonempty x)).map fun y => (x, y)

/-- The paper's `log P(x)`. -/
def logChoices (Δ : Draw) (x : Δ.X) : ℝ := Real.logb 2 #(Δ.choices x)

/-- The paper's `μ`: the entropy of the second stage, given the first. -/
def entropy (Δ : Draw) : ℝ := (unif Δ.X).ex Δ.logChoices

/-- Both stages give short data, Arthur knows the size of `X` and can check a choice, and Merlin can prove upper bounds on
the entropy of the second stage. -/
structure Tame (e : α → Tree) (Δ : α → Draw) : Prop where
  domain : Domain e fun a => (Δ a).X
  short : Bounded e fun a => (Δ a).Y
  read : Recognized e fun a => (Δ a).Y
  check : PDec (ext (ext e fun a => (Δ a).X) fun x => (Δ x.1).Y) fun y => y.2 ∈ (Δ y.1.1).choices y.1.2
  entropy : ProvableAbove e fun a => (Δ a).entropy

theorem Tame.pull {Δ : α → Draw} (h : Tame e Δ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Tame e' fun a => Δ (φ a) :=
  ⟨h.domain.pull φ hφ, h.short.pull φ hφ, h.read.pull φ hφ,
    h.check.pull _ ((hφ.ext_map fun a => (Δ a).X).ext_map fun x => (Δ x.1).Y), h.entropy.pull φ hφ⟩

/-- Independent draws, as one draw. -/
protected abbrev pi {k : ℕ} (Δ : Fin k → Draw) : Draw where
  X := ∀ i, (Δ i).X
  Y := ∀ i, (Δ i).Y
  choices x := Fintype.piFinset fun i => (Δ i).choices (x i)
  nonempty x := Fintype.piFinset_nonempty.2 fun i => (Δ i).nonempty (x i)

theorem pi_law {k : ℕ} (Δ : Fin k → Draw) :
    (Law.pi fun i => (Δ i).law) = (Draw.pi Δ).law.map fun z i => (z.1 i, z.2 i) := by
  simp only [Draw.law, Law.pi_bind, Law.pi_map, pi_unifOn, ← unif_pi]
  rfl

theorem entropy_pi {k : ℕ} (Δ : Fin k → Draw) : (Draw.pi Δ).entropy = ∑ i, (Δ i).entropy := calc
  _ = (unif (∀ i, (Δ i).X)).ex fun x => ∑ i, (Δ i).logChoices (x i) :=
    Law.ex_congr _ fun x => logb_card_piFinset _ fun i => (Δ i).nonempty (x i)
  _ = _ := by
    rw [unif_pi fun i => (Δ i).X]
    exact Law.ex_pi_sum (fun i => unif (Δ i).X) univ fun i => (Δ i).logChoices

theorem Tame.pi {k : α → ℕ} {Δ : (Σ a, Fin (k a)) → Draw} (h : Tame (ext e fun a => Fin (k a)) Δ) (hk : PTime e k) :
    Tame e fun a => Draw.pi fun i => Δ ⟨a, i⟩ where
  domain := ⟨Bounded.pi (δ := fun a i => (Δ ⟨a, i⟩).X) (.fin hk) h.domain.short,
    Recognized.pi (δ := fun a i => (Δ ⟨a, i⟩).X) (.fin hk) h.domain.read,
    (BTime.prodNat (f := fun a i => Fintype.card (Δ ⟨a, i⟩).X) (.univ (.fin hk)) h.domain.card).congr
      fun _ => Fintype.card_pi⟩
  short := Bounded.pi (δ := fun a i => (Δ ⟨a, i⟩).Y) (.fin hk) h.short
  read := Recognized.pi (δ := fun a i => (Δ ⟨a, i⟩).Y) (.fin hk) h.read
  check := by
    refine (PDec.all (ι := fun y => Fin (k y.1.1)) (p := fun y i => y.2 i ∈ (Δ ⟨y.1.1, i⟩).choices (y.1.2 i))
      (e := ext (ext e fun a => ∀ i, (Δ ⟨a, i⟩).X) fun x => ∀ i, (Δ ⟨x.1, i⟩).Y) (by ptime) ?_).congr
      fun _ => Fintype.mem_piFinset
    have := h.check
    polytime
  entropy := (ProvableBelow.sum (F := fun a i => -(Δ ⟨a, i⟩).entropy) h.entropy (.fin hk)).congr fun a => by
    rw [sum_neg_distrib, ← entropy_pi]

end Draw

variable {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]

/-- A sample from `μ a` can be computed in polynomial time from one tame draw. -/
def Drawable (e : α → Tree) (μ : ∀ a, Law (β a)) : Prop :=
  ∃ (Δ : α → Draw) (out : ∀ a, (Δ a).X × (Δ a).Y → β a), Draw.Tame e Δ ∧
    PTime (ext e fun a => (Δ a).X × (Δ a).Y) (fun z => out z.1 z.2) ∧ ∀ a, μ a = (Δ a).law.map (out a)

namespace Drawable

variable {μ ν : ∀ a, Law (β a)}

theorem congr (h : Drawable e μ) (eq : ∀ a, ν a = μ a) : Drawable e ν := (funext eq : ν = μ) ▸ h

theorem pull (h : Drawable e μ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Drawable e' fun a => μ (φ a) :=
  let ⟨Δ, out, tame, hout, eq⟩ := h
  ⟨fun a => Δ (φ a), fun a => out (φ a), tame.pull φ hφ, hout.pull _ (hφ.ext_map fun a => (Δ a).X × (Δ a).Y), fun _ => eq _⟩

theorem map {f : ∀ a, β a → γ a} (h : Drawable e μ) (hf : PTime (ext e β) fun x => f x.1 x.2) :
    Drawable e fun a => (μ a).map (f a) :=
  let ⟨Δ, out, tame, hout, eq⟩ := h
  ⟨Δ, fun a z => f a (out a z), tame, hf.substAlong _ ptree_ext hout, fun a => congrArg (·.map (f a)) (eq a)⟩

/-- A batch of independent draws. -/
theorem pi {k : α → ℕ} {μ : ∀ a, Fin (k a) → Law (β a)} (h : Drawable (ext e fun a => Fin (k a)) fun x => μ x.1 x.2)
    (hk : PTime e k) : Drawable e fun a => Law.pi (μ a) := by
  obtain ⟨Δ, out, tame, hout, eq⟩ := h
  refine ⟨fun a => .pi fun i => Δ ⟨a, i⟩, fun a z i => out ⟨a, i⟩ (z.1 i, z.2 i), tame.pi hk, ?_, fun a => ?_⟩
  · show PTime (ext e fun a => (∀ i, (Δ ⟨a, i⟩).X) × ∀ i, (Δ ⟨a, i⟩).Y) fun z i => out ⟨z.1, i⟩ (z.2.1 i, z.2.2 i)
    polytime
  · show Law.pi (μ a) = _
    rw [show μ a = _ from funext fun i => eq ⟨a, i⟩, Law.pi_map, Draw.pi_law]
    rfl

/-- The samples are short. -/
theorem short (h : Drawable e μ) : ∃ b, PBound e b ∧ ∀ a, ∀ y ∈ (μ a).support, codeLength y ≤ b a := by
  obtain ⟨Δ, out, tame, hout, eq⟩ := h
  obtain ⟨b, hb, le⟩ := hout.codeLength.pbound.exists_forall_le (tame.domain.short.prod tame.short)
  refine ⟨b, hb, fun a y hy => ?_⟩
  obtain ⟨z, -, rfl⟩ := Law.mem_support_map.1 (eq a ▸ hy)
  exact le ⟨a, z⟩

end Drawable

/-- Sam's draw for the functions `f i`: the choices for `x` are the tuples with one member from each fiber of `x`. -/
abbrev Draw.ofFibers {n m w : ℕ} (f : Fin w → Str n → Str m) : Draw where
  X := Str n
  Y := Fin w → Str n
  choices x := Fintype.piFinset fun i => {x' | f i x' = f i x}
  nonempty x := Fintype.piFinset_nonempty.2 fun _ => ⟨x, by simp⟩

theorem Draw.tame_ofFibers {n m w : α → ℕ} {f : ∀ a, Fin (w a) → Str (n a) → Str (m a)} (hn : PTime e n) (hm : PTime e m)
    (hw : PTime e w) (hf : PTime (ext (ext e fun a => Fin (w a)) fun i => Str (n i.1)) fun x => f x.1.1 x.1.2 x.2) :
    Draw.Tame e fun a => .ofFibers (f a) where
  domain := .strings F2 hn
  short := show Bounded e fun a => Fin (w a) → Str (n a) by ptime
  read := show Recognized e fun a => Fin (w a) → Str (n a) by ptime
  check := (show PDec (ext (ext e fun a => Str (n a)) fun x => Fin (w x.1) → Str (n x.1))
    fun y => ∀ i, f y.1.1 i (y.2 i) = f y.1.1 i y.1.2 by polytime).congr fun _ => by simp
  entropy := by
    refine (ProvableBelow.sum (F := fun a i => -(unif (Str (n a))).ex fun x => Real.logb 2 #{x' | f a i x' = f a i x})
      (provableAbove_meanLogFiber (f := fun i : Σ a, Fin (w a) => f i.1 i.2) hn.weaken hm.weaken hf) (.fin hw)).congr
      fun a => ?_
    rw [sum_neg_distrib, ← Law.ex_sum]
    exact congrArg _ (Law.ex_congr _ fun x => logb_card_piFinset _ fun _ => ⟨x, by simp⟩)

/-- Sam's answer comes from a tame draw. -/
theorem drawable_sam {q : α → Query} (hq : PTime e q) : Drawable e fun a => Sam (q a) := by
  refine Drawable.pull (e := enc) (μ := Sam) ⟨fun q => .ofFibers fun i => (q.2.2.2 i).run,
    fun q z => answer (z.1 :: List.ofFn z.2), Draw.tame_ofFibers (by polytime) (by polytime) (by polytime) (by polytime),
    ?_, fun ⟨n, m, w, C⟩ => ?_⟩ q hq
  · show PTime (ext enc fun q : Query => Str q.1 × (Fin q.2.2.1 → Str q.1)) fun z => answer (z.2.1 :: List.ofFn z.2.2)
    polytime
  · exact (unif (Str n)).bind_congr fun x => congrArg (Law.map · fun xs => answer (x :: List.ofFn xs))
      (pi_unifOn (fun i => {x' | (C i).run x' = (C i).run x}) fun _ => ⟨x, by simp⟩)

end CollisionNP

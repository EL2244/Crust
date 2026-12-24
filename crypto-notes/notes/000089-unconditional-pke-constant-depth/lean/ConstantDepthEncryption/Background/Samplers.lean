import ConstantDepthEncryption.Background.Circuits
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # Formulas of constant depth that toss coins -/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography

variable {X Y Z : Type} [Bits X] [Bits Y] [Bits Z] {w w' d d' e : ℕ} {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)]

/-- The elements of `X` are all the strings of their length, so that a uniform element is a supply of unbiased coins. -/
class AllStrings (X : Type) [Bits X] : Prop extends Faithful X where
  exists_bits (string : Idx X → F2) : ∃ x : X, ∀ i, bit i x = string i

instance : AllStrings F2 := ⟨fun string => ⟨string (), fun _ => rfl⟩⟩

instance : AllStrings Bool := ⟨fun string =>
  ⟨string () = 1, fun _ => (by decide : ∀ c : F2, (if decide (c = 1) then 1 else 0) = c) (string ())⟩⟩

instance [AllStrings X] [AllStrings Y] : AllStrings (X × Y) where
  exists_bits string :=
    let ⟨x, hx⟩ := AllStrings.exists_bits fun i : Idx X => string (.inl i)
    let ⟨y, hy⟩ := AllStrings.exists_bits fun i : Idx Y => string (.inr i)
    ⟨(x, y), Sum.rec hx hy⟩

instance [∀ i, AllStrings (A i)] : AllStrings (∀ i, A i) where
  exists_bits string := by
    choose x hx using fun i => AllStrings.exists_bits fun j : Idx (A i) => string ⟨i, j⟩
    exact ⟨x, fun j => hx j.1 j.2⟩

instance {κ : Type} [Finite κ] [AllStrings X] : AllStrings (Matrix ι κ X) := inferInstanceAs (AllStrings (ι → κ → X))

/-- Given `x` and unbiased coins, formulas of depth `d` and fan-in `w` draw exactly from the law `f x`. -/
inductive ShallowRandom (w d : ℕ) (f : X → Law Y) : Prop
  | intro {Ω : Type} [Finite Ω] [Nonempty Ω] [Bits Ω] [AllStrings Ω] (g : X × Ω → Y) (shallow : ShallowMap w d g)
      (eq : ∀ x, f x = law fun coins => g (x, coins))

/-- The same without an input. -/
abbrev ShallowLaw (w d : ℕ) (μ : Law Y) : Prop := ShallowRandom w d fun _ : Unit => μ

namespace ShallowRandom

variable {f : X → Law Y}

theorem congr {g : X → Law Y} (h : ShallowRandom w d f) (eq : ∀ x, g x = f x) : ShallowRandom w d g := (funext eq : g = f) ▸ h

theorem mono (h : ShallowRandom w d f) (wider : w ≤ w') (deeper : d ≤ d') : ShallowRandom w' d' f := by
  obtain ⟨g, shallow, eq⟩ := h
  exact ⟨g, shallow.mono wider deeper, eq⟩

theorem deeper (h : ShallowRandom w d f) (le : d ≤ d' := by omega) : ShallowRandom w d' f := h.mono le_rfl le

protected theorem pure {g : X → Y} (h : ShallowMap w d g) : ShallowRandom w d fun x => Law.pure (g x) :=
  ⟨fun z : X × Bool => g z.1, h.comp_wiring _, by simp⟩

protected theorem unif [Finite Y] [Nonempty Y] [AllStrings Y] : ShallowRandom w d fun _ : X => unif Y :=
  ⟨Prod.snd, .wiring, by simp⟩

theorem comp_wiring (h : ShallowRandom w d f) (φ : Z → X) (hφ : IsProj φ := by fun_prop) :
    ShallowRandom w d fun z => f (φ z) := by
  obtain ⟨g, shallow, eq⟩ := h
  exact ⟨_, shallow.comp_wiring fun z : Z × _ => (φ z.1, z.2), fun z => eq (φ z)⟩

/-- One draw after another: the depths add. -/
protected theorem bind {g : X → Y → Law Z} (hf : ShallowRandom w d f) (hg : ShallowRandom w e fun z : X × Y => g z.1 z.2) :
    ShallowRandom w (d + e) fun x => (f x).bind (g x) := by
  obtain @⟨Ω, _, _, _, _, F, hF, eqF⟩ := hf
  obtain @⟨Ω', _, _, _, _, G, hG, eqG⟩ := hg
  refine ⟨fun z : X × Ω × Ω' => G ((z.1, F (z.1, z.2.1)), z.2.2),
    hG.comp (.prodMk (.prodMk .wiring (hF.comp_wiring _)) .wiring), fun x => ?_⟩
  rw [law_prod, eqF, law_bind]
  exact Law.bind_congr _ fun coins => eqG (x, _)

protected theorem map {g : X → Y → Z} (hf : ShallowRandom w d f) (hg : ShallowMap w e fun z : X × Y => g z.1 z.2) :
    ShallowRandom w (d + e) fun x => (f x).map (g x) := hf.bind (.pure hg)

/-- Independent draws are made side by side. -/
protected theorem prod {g : X → Law Z} (hf : ShallowRandom w d f) (hg : ShallowRandom w d g) :
    ShallowRandom w d fun x => (f x).prod (g x) := by
  obtain @⟨Ω, _, _, _, _, F, hF, eqF⟩ := hf
  obtain @⟨Ω', _, _, _, _, G, hG, eqG⟩ := hg
  refine ⟨fun z : X × Ω × Ω' => (F (z.1, z.2.1), G (z.1, z.2.2)), .prodMk (hF.comp_wiring _) (hG.comp_wiring _), fun x => ?_⟩
  rw [eqF, eqG, ← law_pair]

protected theorem pi {f : ∀ i, X → Law (A i)} (h : ∀ i, ShallowRandom w d (f i)) :
    ShallowRandom w d fun x => Law.pi fun i => f i x := by
  have each (i : ι) : ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (_ : Bits Ω) (_ : AllStrings Ω) (g : X × Ω → A i),
      ShallowMap w d g ∧ ∀ x, f i x = law fun coins => g (x, coins) := by
    obtain @⟨Ω, a, b, c, d, g, shallow, eq⟩ := h i
    exact ⟨Ω, a, b, c, d, g, shallow, eq⟩
  choose Ω _ _ _ _ g shallow eq using each
  refine ⟨fun (z : X × ∀ i, Ω i) i => g i (z.1, z.2 i), .pi fun i => (shallow i).comp_wiring _, fun x => ?_⟩
  simp only [eq]
  exact (law_pi_eq_pi fun i coins => g i (x, coins)).symm

/-- The formulas are a circuit, and the coins that they never read can be left out. -/
theorem inAC0 [Faithful Y] (h : ShallowRandom w d f) (two : 2 ≤ w) (deep : 0 < d) :
    RandomInAC0 f (len Y * (w + 1) ^ (d + 1)) d := by
  classical
  obtain @⟨Ω, _, _, _, _, g, shallow, eq⟩ := h
  choose S small reads using fun j => (shallow j).exists_bits_read two
  choose spell spelled using AllStrings.exists_bits (X := Ω)
  let used : Finset (Idx Ω) := Finset.univ.filter fun i => ∃ j, (Sum.inr i : Idx (X × Ω)) ∈ S j
  have few : used.card ≤ len Y * (w + 1) ^ (d + 1) :=
    calc used.card ≤ (Finset.univ.biUnion S).card :=
          Finset.card_le_card_of_injOn Sum.inr (fun i hi => let ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
            Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hj⟩) fun _ _ _ _ eq => Sum.inr_injective eq
      _ ≤ ∑ _j : Idx Y, (w + 1) ^ (d + 1) := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
          (small j).trans ((Nat.pow_le_pow_left w.le_succ d).trans (Nat.pow_le_pow_right w.succ_pos d.le_succ)))
      _ = _ := by simp [card_idx]
  let keep (coins : Ω) : Str used.card := fun k => bit (used.equivFin.symm k).1 coins
  let fill (coins : Str used.card) : Ω := spell fun i => if h : i ∈ used then coins (used.equivFin ⟨i, h⟩) else 0
  have wiring : IsProj fill := fun i => by
    by_cases h : i ∈ used <;> simp only [fill, spelled, h, dite_true, dite_false]
    exacts [.inl ⟨⟨used.equivFin ⟨i, h⟩, ()⟩, rfl⟩, const_mem_inputs 0]
  have uniform : law keep = unif _ :=
    (law_comp (law_bijective ⟨Faithful.inj, fun string => ⟨spell string, funext (spelled string)⟩⟩) _).trans
      (law_restrict (Subtype.val_injective.comp used.equivFin.symm.injective))
  refine ⟨_, few, _, (shallow.comp_wiring fun z : X × _ => (z.1, fill z.2)).inAC0 two deep, fun x => ?_⟩
  rw [eq, ← law_comp uniform]
  refine law_congr fun coins => Faithful.inj (funext fun j => ?_)
  refine (by decide : ∀ a b : F2, (a = 1 ↔ b = 1) → a = b) _ _ (reads j _ _ ?_)
  rintro (i | i) read
  · rfl
  · have : i ∈ used := Finset.mem_filter.2 ⟨Finset.mem_univ i, j, read⟩
    change bit i coins = bit i (fill (keep coins))
    simp [fill, spelled, this, keep]

end ShallowRandom

theorem ShallowLaw.image {μ : Law Y} {g : Y → Z} (h : ShallowLaw w d μ) (hg : ShallowMap w e g) :
    ShallowLaw w (d + e) (μ.map g) := ShallowRandom.map h (g := fun _ => g) (hg.comp_wiring _)

theorem ShallowLaw.ignoring {μ : Law Y} (h : ShallowLaw w d μ) : ShallowRandom w d fun _ : X => μ := h.comp_wiring fun _ => ()

end ConstantDepthEncryption

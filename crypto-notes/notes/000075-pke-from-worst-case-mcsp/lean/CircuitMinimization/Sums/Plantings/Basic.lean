import CircuitMinimization.Sums.Defs
import Foundations.Bits.Renaming

/-! # Garbling under planted labels

Once the labels of hidden bits x are known to be planted, the reduction can use them to send the decoder a function of x, although it
does not know x. That is the lemma Garbling.deliver. The rest of this file rearranges coins and affine maps. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

section Coins
variable {C : Cipher} {n : ℕ} {α : Type} [Bits α] {Ω Ω' Ξ Ξ' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
  [Finite Ξ] [Nonempty Ξ] [Finite Ξ'] [Nonempty Ξ']

/-- Uniform coins stay uniform when they are listed in another order. -/
theorem reorder (f : Ω' → Ω) (g : Ω → Ω') (left : ∀ ω, g (f ω) = ω := by intro _; rfl)
    (right : ∀ ω, f (g ω) = ω := by intro _; rfl) : law f = unif Ω :=
  law_bijective (Equiv.bijective ⟨f, g, left, right⟩)

/-- Both sides of a hybrid step may get their coins from elsewhere. -/
@[elab_without_expected_type]
theorem Cipher.Near.recoin {X : Ω → α} {Y : Ξ → α} (h : C.Near n (law X) (law Y)) {f : Ω' → Ω} {g : Ξ' → Ξ}
    (hf : law f = unif Ω) (hg : law g = unif Ξ) : C.Near n (law fun ω => X (f ω)) (law fun ξ => Y (g ξ)) := by
  rwa [law_comp hf X, law_comp hg Y]

end Coins

/-- An affine map is a linear combination of the constant 1 and the bits of its argument. -/
theorem affine_coefficients {X : Type} [Fintype X] {A : Str} {F : (X → F2) → A} (h : IsAffine F) :
    ∃ c : Option X → A, ∀ x, ∑ i : Option X, when (i.elim 1 x) (c i) = F x := by
  have each (j : Idx A) := isAffine_iff.1 ((IsProj.bit j IsProj.id).isAffine.comp h)
  choose c a e using each
  refine ⟨fun i => ofBits A id fun j => i.elim (c j) fun i => a j ⟨i, ()⟩, fun x => Faithful.inj (funext fun j => ?_)⟩
  have bit_when (b : F2) (v : A) : bit j (when b v) = bit j v * b := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [bit_zero]
  show bit j _ = bit j (F x)
  rw [e j x, bit_sum, Fintype.sum_option]
  simp only [bit_when, bit_ofBits]
  exact congrArg₂ (· + ·) (mul_one _)
    (Fintype.sum_equiv (⟨fun i => ⟨i, ()⟩, (·.1), fun _ => rfl, fun _ => rfl⟩ : X ≃ Idx (X → F2)) _ _ fun _ => rfl)

/-- The strings whose bits are listed in x. -/
def strings {Q : Type} (G : Str) (x : Q × Idx G → F2) (q : Q) : G := ofBits G (fun j => (q, j)) x

@[fun_prop] theorem isProj_strings {Q : Type} [Finite Q] (G : Str) : IsProj (strings (Q := Q) G) :=
  .pi fun _ => isProj_ofBits _

@[simp] theorem strings_bits {Q : Type} {G : Str} (p : Q → G) : strings G (fun i => bit i.2 (p i.1)) = p :=
  funext fun _ => Faithful.inj (funext fun _ => bit_ofBits ..)

variable {C : Cipher}

/-- Finitely many distributions can be prepared with coins of one kind. -/
theorem Prepared.together {ι Z T : Type} [Finite ι] [Bits Z] [Bits T] {n : ℕ} {μ : ι → Z → Law T} (h : ∀ i, Prepared C n (μ i)) :
    ∃ (Ω : Coins) (enc : ι → Ω → Z → T), (∀ i ω, IsAffine (enc i ω)) ∧ ∀ i z, C.Near n (law fun ω => enc i ω z) (μ i z) := by
  choose Ω enc affine near using h
  have := Fintype.ofFinite ι
  refine ⟨.of (∀ i, Ω i), fun i ω => enc i (ω i), fun i ω => affine i _, fun i z => ?_⟩
  exact (law_comp (law_apply (K := fun i => Ω i) i) fun ω => enc i ω z) ▸ near i z

/-- Suppose that a string o and labels Y look planted at x. Garble under Y a function whose coefficients may depend on o and on
further coins r, and whose value at x looks like the message M. Then the garbling looks like a simulated one for M. -/
@[elab_without_expected_type]
theorem Garbling.deliver {X ι O : Type} [Fintype X] [Fintype ι] [Bits O] {φ : (X → F2) → ι → F2} {A : Str} {n m k : ℕ}
    (Γ : Garbling C φ A n) {Ω Ξ R H : Type} [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] [Finite R] [Nonempty R]
    [Finite H] [Nonempty H] (o : Ω → O) (Y : Ω → X → F2 → C.Key) (o' : Ξ → O) (x : Ξ → X → F2) (Λ : Ξ → X → C.Key)
    (coef : R → O → ι → A) (M : Ξ → H → A) (shift : ∀ r, IsShift (coef r))
    (planted : C.Near m (law fun ω => (o ω, Y ω))
      (law fun p : Ξ × (X → F2 → C.Key) => (o' p.1, plant₂ (Λ p.1) (x p.1) p.2)))
    (message : ∀ ξ, C.Near k (law fun r => ∑ i, when (φ (x ξ) i) (coef r (o' ξ) i)) (law (M ξ))) :
    C.Near (m + n + k) (law fun p : Ω × Γ.Ω × R => (o p.1, Γ.garble p.2.1 (Y p.1, coef p.2.2 (o p.1))))
      (law fun p : Ξ × Γ.Ξ × H => (o' p.1, Γ.simulate p.2.1 (x p.1) (Λ p.1) (M p.1 p.2.2))) := by
  have plant : C.Near m (law fun p : Ω × Γ.Ω × R => (o p.1, Γ.garble p.2.1 (Y p.1, coef p.2.2 (o p.1))))
      (law fun p : (Ξ × R) × Γ.Ω × (X → F2 → C.Key) =>
        (o' p.1.1, Γ.garble p.2.1 (plant₂ (Λ p.1.1) (x p.1.1) p.2.2, coef p.1.2 (o' p.1.1)))) := by
    have := (planted.shift (fun (p : Γ.Ω × R) v => (v.1, Γ.garble p.1 (v.2, coef p.2 v.1))) fun p =>
      IsShift.id.fst.prodMk ((Γ.garble_shift p.1).comp (IsShift.id.snd.prodMk ((shift p.2).comp IsShift.id.fst)))).recoin
      (reorder (fun p : Ω × Γ.Ω × R => (p.2, p.1)) fun p => (p.2, p.1))
      (reorder (fun p : (Ξ × R) × Γ.Ω × (X → F2 → C.Key) => ((p.2.1, p.1.2), p.1.1, p.2.2))
        fun p => ((p.2.1, p.1.2), p.1.1, p.2.2))
    dsimp only at this
    exact this
  refine (plant.trans (π := law fun p : (Ξ × R) × Γ.Ξ => (o' p.1.1,
    Γ.simulate p.2 (x p.1.1) (Λ p.1.1) (∑ i, when (φ (x p.1.1) i) (coef p.1.2 (o' p.1.1) i)))) ?_).trans ?_
  · refine Indist.law_prod fun p => ?_
    simpa only [law_map] using Indist.map_proj (Γ.secure (x p.1) (Λ p.1) (coef p.2 (o' p.1)))
      (f := fun c => (o' p.1, c)) (by fun_prop)
  · rw [← law_comp (reorder (fun p : Ξ × Γ.Ξ × R => ((p.1, p.2.2), p.2.1)) fun p => (p.1.1, p.2, p.1.2))]
    refine Indist.law_prod fun ξ => ?_
    have := (message ξ).shift (fun γ a => (o' ξ, Γ.simulate γ (x ξ) (Λ ξ) a)) fun γ =>
      (IsShift.const _).prodMk (Γ.simulate_shift γ _ _)
    exact this

end CircuitMinimization.Sums

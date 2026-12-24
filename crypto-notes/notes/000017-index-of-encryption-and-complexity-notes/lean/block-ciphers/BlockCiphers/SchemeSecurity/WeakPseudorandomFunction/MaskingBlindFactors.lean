import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! The property `Sec` says that a keyed function, at public inputs that may depend on the key, looks like a uniform
table blind to a window. One level of the recursion (`sec_step`) writes a pseudorandom table as a sum of products of
blind factors and masks each factor by the function for fewer coordinates. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors

variable {X : Type} [Fintype X] [DecidableEq X] {s : ℕ} {ε δ : ℝ}

/-- Both the helper points and the pads are shifts of the key, and the pad is indistinguishable from
a uniform choice among the tables that ignore `D`. -/
def Sec {K Pt : Type} [Bits K] [Finite K] [Nonempty K] [Bits Pt] (f : K → Pt → F2) (D : Finset X) (s : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (P : Ω → K → (X → F2) → Pt), (∀ ω, IsShift (P ω)) ∧
    (∀ ω, IsShift fun k x => f k (P ω k x)) ∧
    (law fun p : Ω × K => (P p.1 p.2, fun x => f p.2 (P p.1 p.2 x))) ≈[s, ε]
      law fun p : (Ω × K) × Table X => (P p.1.1 p.1.2, fun x => p.2 (zeroOn D x))

theorem Sec.rename {K Pt K' Pt' : Type} [Bits K] [Finite K] [Nonempty K] [Bits Pt] [Bits K'] [Finite K'] [Nonempty K']
    [Bits Pt'] {f : K → Pt → F2} {D : Finset X} (h : Sec f D s ε) {a : K ≃ K'} {b : Pt ≃ Pt'} (ha : IsRenaming a)
    (hb : IsRenaming b) : Sec (fun k p => f (a.symm k) (b.symm p)) D s ε := by
  obtain ⟨Ω, _, _, P, shift, pad, sec⟩ := h
  refine ⟨Ω, inferInstance, inferInstance, fun ω k x => b (P ω (a.symm k) x),
    fun ω => .pi fun x => hb.proj.isShift.comp ((IsShift.apply x).comp ((shift ω).comp ha.proj_symm.isShift)),
    fun ω => ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact (pad ω).comp ha.proj_symm.isShift
  have := sec.map_proj (f := fun y : ((X → F2) → Pt) × Table X => (fun x => b (y.1 x), y.2))
    (.prodMk (.pi fun x => hb.proj.comp (by fun_prop)) (by fun_prop))
  rw [law_map, law_map] at this
  simp only [Equiv.symm_apply_apply]
  have e₁ : (law fun p : Ω × K' => (p.1, a.symm p.2)) = unif _ :=
    law_pair_unif law_id fun _ => law_bijective a.symm.bijective
  have e₂ : (law fun p : (Ω × K') × Table X => ((p.1.1, a.symm p.1.2), p.2)) = unif _ :=
    law_pair_unif e₁ fun _ => law_id
  have r₁ := law_comp e₁ fun p : Ω × K => (fun x => b (P p.1 p.2 x), fun x => f p.2 (P p.1 p.2 x))
  have r₂ := law_comp e₂ fun p : (Ω × K) × Table X => (fun x => b (P p.1.1 p.1.2 x), fun x => p.2 (zeroOn D x))
  exact r₁ ▸ r₂ ▸ this

theorem Sec.helped {m κ π : ℕ} {f : V κ → V π → F2} (h : Sec (X := Fin m) f ∅ s ε) : Helped (V m) f s ε := by
  obtain ⟨Ω, i, j, P, shift, -, sec⟩ := h
  refine ⟨Ω, i, j, P, shift, ?_⟩
  simpa only [zeroOn, Finset.piecewise_empty] using sec

/-- Base case: the table on the free coordinates serves as the key. -/
theorem sec_base {b : ℕ} (D : Finset X) (hD : Dᶜ.card ≤ b) :
    Sec (fun (k p : V (2 ^ b)) => ∑ a, k a * p a) D s 0 := by
  obtain ⟨e⟩ : Nonempty (({i // i ∈ Dᶜ} → F2) ↪ Fin (2 ^ b)) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card, Fintype.card_fin]
    exact Nat.pow_le_pow_right two_pos hD)
  let r (x : X → F2) : {i // i ∈ Dᶜ} → F2 := fun i => x i
  let ext (y : {i // i ∈ Dᶜ} → F2) : X → F2 := fun i => if h : i ∈ Dᶜ then y ⟨i, h⟩ else 0
  have inj : Function.Injective ext := fun y y' h => funext fun i => by
    have := congrFun h i.1
    simpa only [ext, i.2, dite_true] using this
  have zero (x) : zeroOn D x = ext (r x) := funext fun i => by
    by_cases h : i ∈ D <;> simp [zeroOn, ext, r, h, Finset.piecewise]
  let c (x : X → F2) : V (2 ^ b) := fun a => if a = e (r x) then 1 else 0
  have val (k : V (2 ^ b)) (x) : ∑ a, k a * c x a = k (e (r x)) := by simp [c]
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ => c, fun _ => .const _, fun _ => ?_, .of_eq ?_⟩
  · simp only [val]
    exact .pi fun x => .apply _
  simp only [val, zero]
  have l := law_comp (law_restrict (Ω := F2) e.injective) fun g => (c, fun x => g (r x))
  have l' := law_comp (law_restrict (Ω := F2) inj) fun g => (c, fun x => g (r x))
  exact ((law_snd (Ξ := Unit) fun k : V (2 ^ b) => (c, fun x => k (e (r x)))).trans (l.trans l'.symm)).trans
    (law_snd (Ξ := Unit × V (2 ^ b)) fun u : Table X => (c, fun x => u (ext (r x)))).symm

/-- The output of a generator shown together with a string whose law barely depends on the generator's key. -/
theorem indist_beside {Y Q R U α β : Type} [Finite Y] [Nonempty Y] [Finite Q] [Nonempty Q] [Finite R] [Nonempty R]
    [Finite U] [Nonempty U] [Bits α] [Bits β] {A : Y → Q → α} {B : R → α} {G : Y → β} {G' : U → β}
    (hA : ∀ y, law (A y) ≈[s, δ] law B) (hG : law G ≈[s, ε] law G') :
    (law fun p : Y × Q => (A p.1 p.2, G p.1)) ≈[s, δ + ε + δ] law fun p : (Y × Q) × U => (A p.1.1 p.1.2, G' p.2) := by
  have one : (law fun p : Y × Q => (A p.1 p.2, G p.1)) ≈[s, δ] law fun p : Y × R => (B p.2, G p.1) :=
    Indist.law_prod fun y => (hA y).map_proj (f := (·, G y)) (by fun_prop)
  have two : (law fun p : Y × R => (B p.2, G p.1)) ≈[s, ε] law fun p : U × R => (B p.2, G' p.1) :=
    Indist.law_prod' fun r => hG.map_proj (f := (B r, ·)) (by fun_prop)
  have three : (law fun p : (Y × U) × Q => (A p.1.1 p.2, G' p.1.2)) ≈[s, δ]
      law fun p : (Y × U) × R => (B p.2, G' p.1.2) :=
    Indist.law_prod fun y => (hA y.1).map_proj (f := (·, G' y.2)) (by fun_prop)
  have e : (law fun p : (Y × U) × R => (B p.2, G' p.1.2)) = law fun p : U × R => (B p.2, G' p.1) :=
    (law_equiv (Equiv.prodAssoc ..).symm _).symm.trans (law_snd (Ξ := Y) fun p : U × R => (B p.2, G' p.1))
  rw [law_right_comm fun p : (Y × Q) × U => (A p.1.1 p.1.2, G' p.2)]
  exact (one.trans two).trans (e ▸ three.symm)

theorem sec_step {K Pt Y J Pl : Type} [Bits K] [Finite K] [Nonempty K] [Bits Pt] [Finite Y] [Nonempty Y] [Fintype J]
    [Fintype Pl] {f : K → Pt → F2} {T : Y → Table X} (hT : Pseudorandom s ε T) {D : Finset X} {Z : Pl → Finset X}
    {h : J → Pl → Y → Table X} (blind : ∀ j v y, h j v y ∈ Bl (Z v)) (eq : ∀ y, T y = ∑ j, ∏ v, h j v y)
    (child : ∀ v, Sec f (D ∪ Z v) s δ) :
    Sec (fun (k : J × Pl → K) (p : J × Pl → Pt × F2) => ∑ j, ∏ v, ((p (j, v)).2 + f (k (j, v)) (p (j, v)).1)) D s
      (Fintype.card (J × Pl) * δ + ε + Fintype.card (J × Pl) * δ) := by
  choose Ω _ _ P shift pad sec using child
  let Φ (y : Y) (z : J × Pl → ((X → F2) → Pt) × Table X) : (X → F2) → J × Pl → Pt × F2 :=
    fun x c => ((z c).1 x, h c.1 c.2 y (zeroOn D x) + (z c).2 x)
  have hΦ (y) : IsShift (Φ y) := .pi fun x => .pi fun c => .prodMk (by fun_prop) (.const_add _ (by fun_prop))
  let real (ω : ∀ c : J × Pl, Ω c.2) (k : J × Pl → K) (c : J × Pl) : ((X → F2) → Pt) × Table X :=
    (P c.2 (ω c) (k c), fun x => f (k c) (P c.2 (ω c) (k c) x))
  have val (y ω k x) : ∑ j, ∏ v, ((Φ y (real ω k) x (j, v)).2 + f (k (j, v)) (Φ y (real ω k) x (j, v)).1) =
      T y (zeroOn D x) := by
    rw [eq]
    simp only [Φ, real, Finset.sum_apply, Finset.prod_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨Y × ∀ c : J × Pl, Ω c.2, inferInstance, inferInstance, fun ω k => Φ ω.1 (real ω.2 k),
    fun ω => (hΦ _).comp (.pi fun c => .prodMk ((shift _ _).comp (.apply c)) ((pad _ _).comp (.apply c))),
    fun ω => ?_, ?_⟩
  · simp only [val]
    exact .const _
  simp only [val]
  let ideal (q : ∀ c : J × Pl, (Ω c.2 × K) × Table X) (c : J × Pl) : ((X → F2) → Pt) × Table X :=
    (P c.2 (q c).1.1 (q c).1.2, fun x => (q c).2 (zeroOn (D ∪ Z c.2) x))
  let B (q : ∀ c : J × Pl, (Ω c.2 × K) × Table X) : (X → F2) → J × Pl → Pt × F2 :=
    fun x c => ((ideal q c).1 x, (ideal q c).2 x)
  have all := Indist.pi fun c : J × Pl => sec c.2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  have split : (law fun (q : (∀ c : J × Pl, Ω c.2) × (J × Pl → K)) c => (q.1 c, q.2 c)) = unif _ :=
    law_bijective (Equiv.bijective ⟨fun q c => (q.1 c, q.2 c), fun g => (fun c => (g c).1, fun c => (g c).2),
      fun _ => rfl, fun _ => rfl⟩)
  have hA (y : Y) : (law fun q : (∀ c : J × Pl, Ω c.2) × (J × Pl → K) => Φ y (real q.1 q.2)) ≈[s,
      Fintype.card (J × Pl) * δ] law B := by
    have := all.map_shift (hΦ y)
    rw [law_map, law_map, ← law_comp split] at this
    have move : (law fun (q : ∀ c : J × Pl, (Ω c.2 × K) × Table X) c => ((q c).1, h c.1 c.2 y + (q c).2)) = unif _ :=
      law_pi_unif (X := fun (c : J × Pl) (q : (Ω c.2 × K) × Table X) => (q.1, h c.1 c.2 y + q.2)) fun c =>
        law_pair_unif law_id fun _ => law_add_left _
    rw [← law_comp move B]
    have e : (law fun q => Φ y (ideal q)) = law fun q : ∀ c : J × Pl, (Ω c.2 × K) × Table X =>
        B fun c => ((q c).1, h c.1 c.2 y + (q c).2) := ?_
    · exact e ▸ this
    refine law_congr fun q => funext₂ fun x c => Prod.ext rfl ?_
    simp only [Φ, B, ideal, Pi.add_apply]
    congr 1
    refine blind _ _ _ _ _ fun i hi => ?_
    by_cases hD : i ∈ D <;> simp [zeroOn, Finset.piecewise, hD, hi]
  have hG := Indist.map_proj hT (f := fun (u : Table X) x => u (zeroOn D x)) (by fun_prop)
  rw [law_map, unif_map] at hG
  have main := indist_beside hA hG
  rw [← law_equiv (Equiv.prodAssoc ..) , ← law_equiv ((Equiv.prodAssoc ..).prodCongr (Equiv.refl _))
    fun p : (Y × (∀ c : J × Pl, Ω c.2) × (J × Pl → K)) × Table X => (Φ p.1.1 (real p.1.2.1 p.1.2.2), fun x => p.2 (zeroOn D x))] at main
  exact main

end Pke.WeakPrfs

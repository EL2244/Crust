import PlainMinRank.Relations.Planting
import PlainMinRank.Decomposition.Widen
import PlainMinRank.Decomposition.Independent

/-!
# Contraction with a planted solution (Lemma 11.2)

The line of index bits is divided into six modes, `x g i j k y`. The planted solution contracts the outer two. What remains is a
list, indexed by `g`, of families with members `j`, rows `k` and columns `i`. Every cut is moved to one of the five boundaries
between the modes, and that decides what becomes of its term.
-/

noncomputable section
namespace PlainMinRank.Relations
open Complexity Matrix

/-- The noise after the contraction. The first term vanishes in every combination over `g` that satisfies `c` linear equations.
The rest is then a compression family with inner dimensions `(a, w)`. Its right factor is the same combination of the `B g`. -/
def contracted {G J p m : Type} (c a w : ℕ) : Set (G → J → Matrix p m F2) :=
  {S | ∃ (C : Matrix G (Fin c) F2) (Z : Fin c → J → Matrix p m F2) (L : Matrix p (Fin a) F2) (R : G → J → Matrix (Fin a) m F2)
    (Y : J → Matrix p (Fin w) F2) (B : G → Matrix (Fin w) m F2), ∀ g, S g = codeword Z (C g) + fun j => L * R g j + Y j * B g}

variable {H : Type} {e g m b p w n r r₁ : ℕ}

/-- The values of the four modes of the middle. -/
abbrev Middle (g m b p : ℕ) : Type := Fin (2 ^ g) × Fin (2 ^ m) × Fin (2 ^ b) × Fin (2 ^ p)

/-- They are the digits of the number of a member. -/
def middle : Middle g m b p ≃ Fin (2 ^ (g + (m + (b + p)))) :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr digits).trans digits)).trans digits

theorem middle_val (t : Middle g m b p) : (middle t : ℕ) = t.1 + 2 ^ g * (t.2.1 + 2 ^ m * (t.2.2.1 + 2 ^ b * t.2.2.2)) := rfl

/-- The matrices `T (γ, i, j, k)` are sums of five products, one for each boundary, with the given inner dimensions. -/
def FiveTerms {X : Type} (outer c w a : ℕ) (T : Middle g m b p → Matrix X X F2) : Prop :=
  ∃ (L₁ : Matrix X (Fin outer) F2) (R₁ : Middle g m b p → Matrix (Fin outer) X F2)
    (L₂ : Fin (2 ^ g) → Matrix X (Fin c) F2) (R₂ : Fin (2 ^ m) → Fin (2 ^ b) → Fin (2 ^ p) → Matrix (Fin c) X F2)
    (L₃ : Fin (2 ^ g) → Fin (2 ^ m) → Matrix X (Fin w) F2) (R₃ : Fin (2 ^ b) → Fin (2 ^ p) → Matrix (Fin w) X F2)
    (L₄ : Fin (2 ^ g) → Fin (2 ^ m) → Fin (2 ^ b) → Matrix X (Fin a) F2) (R₄ : Fin (2 ^ p) → Matrix (Fin a) X F2)
    (L₅ : Middle g m b p → Matrix X (Fin outer) F2) (R₅ : Matrix (Fin outer) X F2), ∀ γ i j k,
    T (γ, i, j, k) = L₁ * R₁ (γ, i, j, k) + L₂ γ * R₂ i j k + L₃ γ i * R₃ j k + L₄ γ i j * R₄ k + L₅ (γ, i, j, k) * R₅

/-- **Steps 3 and 5: sorting the cuts.** From left to right, the five boundaries collect the cuts that lie within `e`, `g - e`,
`w`, `p - e` and `e` bits of them. That covers the line, by the hypotheses `columns` and `members`. -/
theorem fiveTerms {E : Fin (2 ^ (e + (g + (m + (b + p)) + e))) → Matrix H H F2}
    (h : E ∈ narrow Fin.val (e + (g + (m + (b + p)) + e)) r) (cuts : (e + (g + (m + (b + p)) + e) + 1) * r ≤ r₁) (hg : e ≤ g)
    (hp : e ≤ p) (columns : e + m ≤ g + w) (members : e + b ≤ p + w) :
    FiveTerms (2 ^ e * r₁) (2 ^ (g - e) * r₁) (2 ^ w * r₁) (2 ^ (p - e) * r₁) fun t => widen E (middle t) := by
  obtain ⟨F, rfl, rank⟩ := sort_narrow h (fun i => e + ![0, g, g + m, g + m + b, g + (m + (b + p))] i) ![e, g - e, w, p - e, e]
    fun c hc => by
      simp only [Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.exists_fin_zero, or_false]
      omega
  have term (i : Fin 5) {c reach : ℕ}
      (h : FactorsAt Fin.val (2 ^ (e + c)) (2 ^ reach * ((e + (g + (m + (b + p)) + e) + 1) * r)) (F i))
      (le : c ≤ g + (m + (b + p))) :
      FactorsAt (fun t : Middle g m b p => middle t) (2 ^ c) (2 ^ reach * r₁) fun t => widen (F i) (middle t) :=
    let ⟨κ, _, L, R, card, h⟩ := (h.widen le).mono (Nat.mul_le_mul_left _ cuts)
    ⟨κ, _, L, R, card, fun _ => h _⟩
  -- At a boundary, the left factor depends on the modes before it and the right factor on those after it.
  obtain ⟨L₁, R₁, h₁⟩ := (term 0 (c := 0) (reach := e) (rank 0) (by omega)).split (fun _ => 0) (fun t => middle t) (by simp)
    (by simp)
  obtain ⟨L₂, R₂, h₂⟩ := (term 1 (c := g) (reach := g - e) (rank 1) (by omega)).split _ _ middle_val fun t => t.1.2
  obtain ⟨L₃, R₃, h₃⟩ := (term 2 (c := g + m) (reach := w) (rank 2) (by omega)).split (fun t => t.1 + 2 ^ g * t.2.1)
    (fun t => t.2.2.1 + 2 ^ b * t.2.2.2) (fun t => by rw [middle_val]; ring) fun t => digits_lt t.1.2 t.2.1.2
  obtain ⟨L₄, R₄, h₄⟩ := (term 3 (c := g + m + b) (reach := p - e) (rank 3) (by omega)).split
    (fun t => t.1 + 2 ^ g * t.2.1 + 2 ^ (g + m) * t.2.2.1) (fun t => t.2.2.2) (fun t => by rw [middle_val]; ring)
    fun t => digits_lt (digits_lt t.1.2 t.2.1.2) t.2.2.1.2
  obtain ⟨L₅, R₅, h₅⟩ := (term 4 (reach := e) (rank 4) le_rfl).split (fun t => middle t) (fun _ => 0) (by simp)
    fun t => (middle t).2
  refine ⟨L₁ 0, fun t => R₁ (middle t),
    fun γ => L₂ γ, fun i j k => R₂ (i + 2 ^ m * (j + 2 ^ b * k)),
    fun γ i => L₃ (γ + 2 ^ g * i), fun j k => R₃ (j + 2 ^ b * k),
    fun γ i j => L₄ (γ + 2 ^ g * i + 2 ^ (g + m) * j), fun k => R₄ k,
    fun t => L₅ (middle t), R₅ 0, fun γ i j k => ?_⟩
  simp only [Fin.sum_univ_five, map_add, Pi.add_apply, h₁, h₂, h₃, h₄, h₅]

/-- **Steps 4 and 5: contracting.** The two outer terms vanish, and the rank of the solution multiplies those of the others. -/
theorem FiveTerms.contract {X : Type} [Fintype X] {outer c a : ℕ} {T : Middle g m b p → Matrix X X F2}
    (h : FiveTerms outer c w a T) (r : ℕ) :
    ∃ L L' : Matrix X (Fin outer) F2, ∀ u v : Matrix (Fin r) X F2, u * L = 0 → v * L' = 0 →
      (fun γ j => Matrix.of fun k i => against (uᵀ * v) (T (γ, i, j, k))) ∈ contracted (r * c) (r * a) (r * w) := by
  obtain ⟨L₁, R₁, L₂, R₂, L₃, R₃, L₄, R₄, L₅, R₅, h⟩ := h
  refine ⟨L₁, R₅ᵀ, fun u v hu hv => ?_⟩
  have pairs (k : ℕ) : ∃ (left : Matrix X (Fin k) F2 → Fin (r * k) → F2) (right : Matrix (Fin k) X F2 → Fin (r * k) → F2),
      ∀ L R, against (uᵀ * v) (L * R) = ∑ t, left L t * right R t :=
    ⟨_, _, fun L R => (against_mul L R u v).trans (finProdFinEquiv.symm.sum_comp _).symm⟩
  choose left right pairs using pairs
  refine ⟨.of fun γ => left c (L₂ γ), fun t j => .of fun k i => right c (R₂ i j k) t, .of fun k => right a (R₄ k),
    fun γ j => .of fun t i => left a (L₄ γ i j) t, fun j => .of fun k => right w (R₃ j k),
    fun γ => .of fun t i => left w (L₃ γ i) t, fun γ => ?_⟩
  ext j k i
  simp only [Matrix.of_apply, h, map_add]
  rw [against_mul L₁, against_mul _ R₅, hu, hv]
  simp only [pairs, codeword, Pi.add_apply, Matrix.add_apply, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, mul_comm (right _ _ _)]
  ring

variable {𝒟 : Tests} {ε ε' : ℝ} {D K : ℕ}

/-- **Step 2.** When `e` bits join the rows and `e` bits join the columns of a decomposition, it can be given one fresh uniform
matrix of the new size for each old one and each value of these bits. -/
theorem exists_widened (family : 𝒟.Decomposition ε (e + (n + e)) D K r) :
    ∃ (Ω Q : Type) (_ : Fintype Q) (μ : Law Ω) (Γ : Ω → Fin (2 ^ n) → Q → F2) (E : Ω → Fin (2 ^ (e + (n + e))) → Mat D D),
      Fintype.card Q ≤ K * (2 ^ e * 2 ^ e) ∧ (∀ ω ∈ μ.support, E ω ∈ narrow Fin.val (e + (n + e)) r) ∧
      𝒟.Near ε (μ.bind fun ω => law fun (f : Q → Matrix (Fin D × Fin (2 ^ e)) (Fin D × Fin (2 ^ e)) F2) θ =>
        codeword f (Γ ω θ) + widen (E ω) θ) (unif _) := by
  obtain ⟨ι, _, ρ, ν, card, small, family⟩ := family
  let Γ (P : Fin (2 ^ (e + (n + e))) → ι → F2) (θ : Fin (2 ^ n)) (k : ι × Fin (2 ^ e) × Fin (2 ^ e)) :=
    P (digits (k.2.1, digits (θ, k.2.2))) k.1
  have wide := (family.image widen widen_surjective).given (σ' := fun x => Γ x.1.1) (by simp only [Γ]; affine)
  have fresh := wide.fresh_elements (fun s => widen s.1.2) fun s => by
    refine ⟨fun k => .of fun x y => if k.2 = (x.2, y.2) then s.2 k.1 x.1 y.1 else 0, fun θ => ?_⟩
    ext x y
    simp only [widen_apply, Matrix.add_apply, codeword, Matrix.sum_apply, Γ]
    rw [Fintype.sum_prod_type]
    simp
  exact ⟨_, _, inferInstance, (ρ.prod ν).prod (unif (ι → Mat D D)), fun s => Γ s.1.1, fun s => s.1.2,
    by simpa using Nat.mul_le_mul_right (2 ^ e * 2 ^ e) card,
    fun s hs => small _ (Law.mem_support_prod.1 (Law.mem_support_prod.1 hs).1).2, fresh.near_unif⟩

/-- **Lemma 11.2(a).** Widen a decomposition, plant a system in its uniform matrices, and contract with the solution. -/
theorem contraction {Q side r₀ : ℕ} (family : 𝒟.Decomposition ε (e + (g + (m + (b + p)) + e)) D K r)
    (system : 𝒟.PseudorandomIn ε' (solvable (Fin Q) side r₀)) (equations : K * (2 ^ e * 2 ^ e) ≤ Q)
    (room : side + 2 ^ e * r₁ ≤ D * 2 ^ e) (cuts : (e + (g + (m + (b + p)) + e) + 1) * r ≤ r₁) (hg : e ≤ g) (hp : e ≤ p)
    (columns : e + m ≤ g + w) (members : e + b ≤ p + w) :
    𝒟.HomogeneousRelation (V := Fin (2 ^ g) → Fin (2 ^ b) → Mat (2 ^ p) (2 ^ m)) (ε' + ε) (D * 2 ^ e * (D * 2 ^ e))
      (contracted (r₀ * (2 ^ (g - e) * r₁)) (r₀ * (2 ^ (p - e) * r₁)) (r₀ * (2 ^ w * r₁))) := by
  obtain ⟨Ω, ι, _, μ, Γ, E, few, small, wide⟩ := exists_widened family
  let arrange : (Fin (2 ^ (g + (m + (b + p)))) → F2) →+ (Fin (2 ^ g) → Fin (2 ^ b) → Mat (2 ^ p) (2 ^ m)) :=
    .mk' (fun T γ j => .of fun k i => T (middle (γ, i, j, k))) fun _ _ => rfl
  have onto : Function.Surjective arrange := fun S => by
    let entry (t : Middle g m b p) := S t.1 t.2.2.1 t.2.2.2 t.2.1
    exact ⟨fun θ => entry (middle.symm θ),
      funext fun γ => funext fun j => Matrix.ext fun k i => congrArg entry (middle.symm_apply_apply (γ, i, j, k))⟩
  have relation := plant (k := 2 ^ e * r₁) (noise := {T | arrange T ∈ contracted _ _ _}) Γ (fun ω => widen (E ω)) wide system
    (few.trans equations) (by simpa using room) fun ω hω => (fiveTerms (small ω hω) cuts hg hp columns members).contract r₀
  exact (relation.image arrange onto fun _ h => h).mono le_rfl (by simp) fun _ h => h

end PlainMinRank.Relations

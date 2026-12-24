import Shared.Algebra.MvPolynomial.Functions
import TestableCodes.Words

/-!
# Reed–Muller checks in some of the bits (Section 4.3)

What a window shows of a position `z` is described by a space `R` of linear forms `a ⬝ᵥ z`. The checks of the window are
the polynomials of degree at most `K` in these forms. This is the paper's Reed–Muller code on the punctured code `Z_W`,
regarded as a space of functions on the positions. It is spanned by the buckets of the hashes that consist of `K` forms
from `R`.
-/

noncomputable section

namespace TestableCodes
open Finset

/-! ## Monomials -/

section
variable {k X σ : Type} [Field k] (v : X → σ → k) {K : ℕ}

/-- A monomial of degree at most `K` in the coordinates `v` has `K` factors, each of them a coordinate or `1`. -/
def monomial (factors : Fin K → Option σ) (z : X) : k := ∏ i, (factors i).elim 1 (v z)

theorem monomial_mem (factors : Fin K → Option σ) : monomial v factors ∈ lowDegreeIn v K := by
  refine (HasDegreeLEIn.prod (d := fun _ => 1) fun i _ => ?_).mono (by simp)
  cases factors i
  exacts [.const 1, .coord _]

/-- The monomials span the polynomials. -/
theorem lowDegreeIn_le_span : lowDegreeIn v K ≤ .span k (.range (monomial v (K := K))) := fun f hf => by
  replace hf := mem_lowDegreeIn.1 hf
  induction hf using HasDegreeLEIn.induction with
  | const a K =>
    rw [show (fun _ => a) = a • monomial v fun _ : Fin K => none by ext z; simp [monomial]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add f g K _ _ hf hg => exact add_mem hf hg
  | mul_coord f K i _ hf =>
    refine (Submodule.mem_comap (f := LinearMap.mulRight k (v · i)) (x := f)).1 (Submodule.span_le.2 ?_ hf)
    rintro _ ⟨factors, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons (some i) factors, by ext z; simp [monomial, Fin.prod_univ_succ, mul_comm]⟩

end

/-! ## The checks -/

variable {n K K' : ℕ} {ι : Type} {R R' : Submodule F₂ (Fin n → F₂)} {p x w : Word n}

/-- The polynomials of degree at most `K` in the linear forms of `R`. -/
def reedMuller (R : Submodule F₂ (Fin n → F₂)) (K : ℕ) : LinearCode F₂ (Position n) :=
  lowDegreeIn (fun z (a : R) => a.1 ⬝ᵥ z) K

theorem form_mem_reedMuller (a : R) : (a.1 ⬝ᵥ ·) ∈ reedMuller R 1 :=
  HasDegreeLEIn.coord (v := fun z (a : R) => a.1 ⬝ᵥ z) a

theorem reedMuller_mono (hR : R ≤ R') (hK : K ≤ K') : reedMuller R K ≤ reedMuller R' K' := fun _ hp =>
  HasDegreeLEIn.comp_affine (g := id) (HasDegreeLEIn.mono hp hK) fun a => form_mem_reedMuller ⟨a.1, hR a.2⟩

theorem translationInvariant_reedMuller : TranslationInvariant (reedMuller R K) := fun t _ hp =>
  HasDegreeLEIn.comp_affine (g := (· - t)) hp fun a =>
    ((form_mem_reedMuller a).sub (.const (a.1 ⬝ᵥ t))).congr fun _ => (dotProduct_sub ..).symm

/-- There are few checks, because the monomials in a basis of `R` span them. -/
theorem dim_reedMuller_le : (reedMuller R K).dim ≤ (Module.finrank F₂ R + 1) ^ K := by
  let basis := Module.finBasis F₂ R
  have inBasis : reedMuller R K ≤ lowDegreeIn (fun z i => (basis i).1 ⬝ᵥ z) K := fun p hp =>
    HasDegreeLEIn.comp_affine (g := id) hp fun a => hasDegreeLEIn_one_iff.2 ⟨basis.repr a, 0, fun z => by
      conv_lhs => rw [← basis.sum_repr a]
      simp only [Submodule.coe_sum, sum_dotProduct, Submodule.coe_smul, smul_dotProduct, smul_eq_mul, add_zero, id]⟩
  exact (Submodule.finrank_mono (inBasis.trans (lowDegreeIn_le_span _))).trans
    ((finrank_range_le_card _).trans (by simp))

/-- A check cannot tell apart two positions on which all the forms agree. -/
theorem apply_eq_of_forms_eq (hp : p ∈ reedMuller R K) {z z' : Position n} (same : ∀ a ∈ R, a ⬝ᵥ z = a ⬝ᵥ z') :
    p z = p z' := by
  obtain ⟨P, -, hP⟩ := hp
  rw [hP, hP]
  exact congrArg (MvPolynomial.eval · P) (funext fun a => same a a.2)

/-! ## Hashes -/

/-- The hash that consists of the forms `ψ i`. -/
def hash (ψ : ι → R) (z : Position n) : ι → F₂ := fun i => (ψ i).1 ⬝ᵥ z

variable [Fintype ι]

theorem prod_eq_indicator (y y' : ι → F₂) : ∏ i, (y i + (y' i + 1)) = if y = y' then 1 else 0 := by
  simp [F₂.add_add_one, prod_boole, funext_iff]

/-- The indicator of a bucket is a product of affine functions, one for each form of the hash. -/
theorem push_hash (ψ : ι → R) (w : Word n) (y : ι → F₂) :
    push (hash ψ) w y = (fun z => ∏ i, ((ψ i).1 ⬝ᵥ z + (y i + 1))) ⬝ᵥ w := by
  simp only [push_apply, ← prod_eq_indicator, hash]

theorem prod_mem_reedMuller (few : Fintype.card ι ≤ K) (ψ : ι → R) (c : ι → F₂) :
    (fun z => ∏ i, ((ψ i).1 ⬝ᵥ z + c i)) ∈ reedMuller R K :=
  (HasDegreeLEIn.prod fun i _ => (form_mem_reedMuller (ψ i)).add (.const (c i))).mono (by simpa using few)

/-- Every bucket is a check. -/
theorem bucket_mem_reedMuller (ψ : Fin K → R) (y : Fin K → F₂) : bucket (.of fun i => ψ i) y ∈ reedMuller R K :=
  HasDegreeLEIn.congr (prod_mem_reedMuller (by simp) ψ (y · + 1)) fun z =>
    (prod_eq_indicator (hash ψ z) y).trans (by congr)

/-- Errors that explain a word make the same buckets odd, -/
theorem Explains.push_hash_eq (h : Explains (reedMuller R K) x w) (few : Fintype.card ι ≤ K) (ψ : ι → R) :
    push (hash ψ) x = push (hash ψ) w :=
  funext fun y => by rw [push_hash, push_hash, h _ (prod_mem_reedMuller few ψ _)]

/-- and conversely, because a monomial is a function of the hash that consists of its factors. -/
theorem explains_of_push_hash_eq (h : ∀ ψ : Fin K → R, push (hash ψ) x = push (hash ψ) w) :
    Explains (reedMuller R K) x w := by
  refine Explains.mono (explains_iff.2 (LinearCode.mem_dual_span.2 ?_)) (lowDegreeIn_le_span _)
  rintro _ ⟨factors, rfl⟩
  let p (y : Fin K → F₂) := ∏ i, (factors i).elim 1 fun _ => y i
  have through : monomial (fun z (a : R) => a.1 ⬝ᵥ z) factors = fun z => p (hash (fun i => (factors i).getD 0) z) :=
    funext fun z => prod_congr rfl fun i _ => by cases h : factors i <;> simp [hash, h]
  rw [through, ← dotProduct_push, push_sub, h, sub_self, dotProduct_zero]

/-- **A short explanation is unique**, as far as the forms can tell (Section 6.1). Here `φ` is any description of what
they show. The reason is that a hash can separate one error from a few others. -/
theorem Explains.push_eq {Y : Type} [Finite Y] {φ : Position n → Y}
    (shows : ∀ z z', φ z = φ z' ↔ ∀ a ∈ R, a ⬝ᵥ z = a ⬝ᵥ z') (h : Explains (reedMuller R K) x w)
    (few : hammingNorm x + hammingNorm w ≤ K) : push φ x = push φ w := by
  classical
  rw [← sub_eq_zero, ← push_sub]
  ext y
  by_contra odd
  obtain ⟨z₀, -, rfl⟩ := exists_of_push_ne_zero odd
  -- For each error `z` of `x - w`, take a form that separates it from `z₀`, if there is one.
  have separate (z) : ∃ a : R, a.1 ⬝ᵥ z = a.1 ⬝ᵥ z₀ → φ z = φ z₀ := by
    by_contra! none
    exact (none 0).2 ((shows z z₀).2 fun a ha => (none ⟨a, ha⟩).1)
  choose a ha using separate
  let ψ (z : {z // (x - w) z ≠ 0}) : R := a z
  have short : Fintype.card {z // (x - w) z ≠ 0} ≤ K :=
    (Fintype.card_subtype _).trans_le ((hammingNorm_sub_le x w).trans few)
  have same_bucket (z) (hz : (x - w) z ≠ 0) : φ z = φ z₀ ↔ hash ψ z = hash ψ z₀ :=
    ⟨fun same => funext fun i => (shows z z₀).1 same _ (ψ i).2, fun same => ha z (congrFun same ⟨z, hz⟩)⟩
  apply odd
  calc push φ (x - w) (φ z₀) = push (hash ψ) (x - w) (hash ψ z₀) := by
        rw [push_apply, push_apply]
        refine sum_congr rfl fun z _ => ?_
        by_cases hz : (x - w) z = 0
        · simp only [hz, mul_zero]
        · simp only [same_bucket z hz]
    _ = 0 := by rw [push_sub, h.push_hash_eq short, sub_self, Pi.zero_apply]

end TestableCodes

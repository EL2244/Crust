import ThreeXors.Pads.TwoPartDecomposition.PolynomialsInFunctions

/-! # What a party knows

`Via v` is the ring of the Boolean functions that are determined by the data `v` that a party sees (Section 17.2). This
file relates it to spaces of polynomials, for the proof of Lemma 17.11. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {Ω X Y ι : Type}

/-- The functions that are determined by the value of `v`, which are those that a party who sees `v` knows. -/
def Via (v : Ω → X) : Submodule F2 (Ω → F2) where
  carrier := {f | ∀ x x', v x = v x' → f x = f x'}
  add_mem' := fun hf hg x x' h => by simp only [Pi.add_apply, hf x x' h, hg x x' h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hf x x' h => by simp only [Pi.smul_apply, hf x x' h]

theorem Via.mul_mem {v : Ω → X} {f g : Ω → F2} (hf : f ∈ Via v) (hg : g ∈ Via v) : f * g ∈ Via v :=
  fun x x' h => by simp only [Pi.mul_apply, hf x x' h, hg x x' h]

theorem Via.mul_le {v : Ω → X} {A B : Submodule F2 (Ω → F2)} (hA : A ≤ Via v) (hB : B ≤ Via v) :
    A * B ≤ Via v :=
  Submodule.mul_le.2 fun _ ha _ hb => Via.mul_mem (hA ha) (hB hb)

/-- A party that sees more knows more. -/
theorem Via.le_via {v : Ω → X} {v' : Ω → Y} (h : ∀ x x', v' x = v' x' → v x = v x') : Via v ≤ Via v' :=
  fun _ hf x x' e => hf x x' (h x x' e)

theorem Via.exists_eq {v : Ω → X} {f : Ω → F2} (hf : f ∈ Via v) : ∃ Φ : X → F2, ∀ x, f x = Φ (v x) := by
  obtain ⟨Φ, h⟩ := (Function.factorsThrough_iff (f := v) f).1 fun x x' e => hf x x' e
  exact ⟨Φ, fun x => congrFun h x⟩

/-- A polynomial in known functions is known. -/
theorem Via.poly_le {v : Ω → X} {U : Submodule F2 (Ω → F2)} (hU : U ≤ Via v) (d : ℕ) : Poly d U ≤ Via v := by
  have h1 : (1 : Submodule F2 (Ω → F2)) ≤ Via v := Submodule.one_le.2 fun _ _ _ => rfl
  induction d with
  | zero => simpa [Poly] using h1
  | succ d ih => rw [Poly, pow_succ]; exact Via.mul_le ih (sup_le h1 hU)

theorem bitsOf_le_via (u : Ω → ι → F2) : bitsOf u ≤ Via u :=
  bitsOf_le fun i _ _ h => congrFun h i

/-- A function of a string with at most `d` bits is a polynomial in these bits of degree at most `d`. -/
theorem via_le_poly [Fintype ι] (u : Ω → ι → F2) {d : ℕ} (h : Fintype.card ι ≤ d) :
    Via u ≤ Poly d (bitsOf u) := by
  intro f hf
  obtain ⟨Φ, hΦ⟩ := Via.exists_eq hf
  exact funext hΦ ▸ comp_mem_poly (.of_card_le h Φ) u

/-- A family of functions of degree at most `d` is a polynomial of degree at most `d` whose coefficients are functions
of the parameter. -/
theorem family_mem_mul [Fintype ι] {d : ℕ} {f : X → (ι → F2) → F2} (hf : ∀ a, DegLE (f a) d) (p : Ω → X)
    (u : Ω → ι → F2) : (fun x => f (p x) (u x)) ∈ Via p * Poly d (bitsOf u) := by
  classical
  choose c hc0 hc using fun a => (hf a).exists_coeff
  have : (fun x => f (p x) (u x)) = ∑ E, (fun x => c (p x) E) * fun x => monom E (u x) := by
    ext x
    simp only [Pi.mul_apply, Finset.sum_apply, ← hc]
  rw [this]
  refine Submodule.sum_mem _ fun E _ => ?_
  by_cases hE : E.card ≤ d
  · exact Submodule.mul_mem_mul (fun x x' h => by simp only [h]) (monom_mem_poly u hE)
  · rw [show (fun x => c (p x) E) = 0 from funext fun x => hc0 _ E (not_le.1 hE), zero_mul]
    exact zero_mem _

/-- To show that the product of `A` with a space of polynomials lies in `G`, it suffices to test monomials. -/
theorem mul_poly_le {A G : Submodule F2 (Ω → F2)} {u : Ω → ι → F2} {d : ℕ}
    (h : ∀ a ∈ A, ∀ S : Finset ι, S.card ≤ d → (a * fun x => monom S (u x)) ∈ G) :
    A * Poly d (bitsOf u) ≤ G := by
  rw [bitsOf, Poly.span_range, ← Submodule.span_eq A, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ha, _, ⟨S, hS, rfl⟩, rfl⟩
  have : (∏ i ∈ S, fun x => u x i) = fun x => monom S (u x) := funext fun x => by simp [monom]
  simpa only [this, SetLike.mem_coe] using h a ha S hS

/-- For two spaces of polynomials, it suffices to test pairs of monomials. -/
theorem mul_poly_mul_poly_le {κ : Type} {A G : Submodule F2 (Ω → F2)} {u : Ω → ι → F2} {v : Ω → κ → F2}
    {d e : ℕ} (h : ∀ a ∈ A, ∀ S : Finset ι, S.card ≤ d → ∀ D : Finset κ, D.card ≤ e →
      ((a * fun x => monom S (u x)) * fun x => monom D (v x)) ∈ G) :
    A * Poly d (bitsOf u) * Poly e (bitsOf v) ≤ G :=
  mul_poly_le fun _ hb D hD =>
    mul_poly_le (G := G.comap (LinearMap.mulRight F2 fun x => monom D (v x)))
      (fun a ha S hS => h a ha S hS D hD) hb

/-- An output of a bilinear map is a sum of products of a bit of each argument. -/
theorem bilin_mem_mul {I J L : Type} [Fintype I] [Fintype J] (B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2))
    (t : Ω → I → F2) (u : Ω → J → F2) (l : L) : (fun x => B (t x) (u x) l) ∈ bitsOf t * bitsOf u :=
  bilin_mem B (fun i j => Submodule.mul_mem_mul (bit_mem_bitsOf t i) (bit_mem_bitsOf u j)) l

end Pke.NormalForm

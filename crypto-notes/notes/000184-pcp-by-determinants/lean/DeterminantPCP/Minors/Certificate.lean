import DeterminantPCP.Minors.Extension

/-!
# The certificate

Lemma 6.6. The cube is cut out by the equations `Z = 0`. If a combination `Φ` of products `D_I D_J` vanishes on the cube, then
`Φ = ⟨Z, G⟩` for some `G` of constant degree. We expand minors one row at a time, so that every step leaves another minor,
until `D_I D_J` has become `D_{I ∪ J}`.
-/

noncomputable section

namespace DeterminantPCP

variable {F X n ρ : Type} [Field F] [AddCommGroup X] [Module F X] [Fintype n] [DecidableEq n] [Fintype ρ]

/-- `Φ = ⟨Z, G⟩` for a function `G` of degree at most `d` along `H`. -/
def Certified (Z : X → ρ → F) (H : Set X) (d : ℕ) (Φ : X → F) : Prop :=
  ∃ G : X → ρ → F, (∀ x, Φ x = Z x ⬝ᵥ G x) ∧ ∀ h ∈ H, DegreeAlong F G d h

variable {Z : X → ρ → F} {H : Set X} {d d' r : ℕ} {Φ Ψ : X → F} {M : X → Matrix n n F}

namespace Certified

theorem congr (hΦ : Certified Z H d Φ) (same : ∀ x, Φ x = Ψ x) : Certified Z H d Ψ := funext same ▸ hΦ

theorem mono (hΦ : Certified Z H d Φ) (le : d ≤ d' := by omega) : Certified Z H d' Φ :=
  let ⟨G, eq, degree⟩ := hΦ
  ⟨G, eq, fun h hh => (degree h hh).mono le⟩

theorem zero : Certified Z H d fun _ => 0 := ⟨fun _ => 0, by simp, fun _ _ => .const _⟩

theorem coordinate [DecidableEq ρ] (k : ρ) : Certified Z H d fun x => Z x k :=
  ⟨fun _ => Pi.single k 1, by simp, fun _ _ => .const _⟩

theorem add (hΦ : Certified Z H d Φ) (hΨ : Certified Z H d Ψ) : Certified Z H d fun x => Φ x + Ψ x := by
  obtain ⟨⟨G, eq, degree⟩, G', eq', degree'⟩ := hΦ, hΨ
  exact ⟨fun x => G x + G' x, by simp [eq, eq'], fun h hh => (degree h hh).add (degree' h hh)⟩

theorem sum {ι : Type} (s : Finset ι) {Φ : ι → X → F} (hΦ : ∀ i ∈ s, Certified Z H d (Φ i)) :
    Certified Z H d fun x => ∑ i ∈ s, Φ i x := by
  simpa only [Finset.sum_fn] using Finset.sum_induction Φ (Certified Z H d) (fun _ _ => add) zero hΦ

theorem mul (hΦ : Certified Z H d Φ) (hΨ : ∀ h ∈ H, DegreeAlong F Ψ d' h) :
    Certified Z H (d + d') fun x => Φ x * Ψ x := by
  obtain ⟨G, eq, degree⟩ := hΦ
  exact ⟨fun x k => G x k * Ψ x, by simp [eq, dotProduct, Finset.sum_mul, mul_assoc],
    fun h hh => .pi fun k => ((degree h hh).apply k).mul (hΨ h hh)⟩

theorem const_mul (hΦ : Certified Z H d Φ) (c : F) : Certified Z H d fun x => c * Φ x :=
  (hΦ.mul (d' := 0) fun _ _ => .const c).congr fun _ => mul_comm _ _

end Certified

/-- The setting of Lemma 6.6: a matrix `M` whose minors have degree at most `r` along `H`, and functions `Z` that span the
equations of the cube. -/
structure CubeEquations (M : X → Matrix n n F) (Z : X → ρ → F) (H : Set X) (r : ℕ) : Prop where
  minors : ∀ I C, ∀ h ∈ H, DegreeAlong F (fun x => minor I C (M x)) r h
  entries : ∀ i, ∀ h ∈ H, DegreeAlong F (fun x => M x i i) r h
  diagonal : ∀ i, Certified Z H 0 fun x => M x i i * M x i i - M x i i
  offDiagonal : ∀ i j, i ≠ j → Certified Z H 0 fun x => M x i j

namespace CubeEquations

variable (E : CubeEquations M Z H r)
include E

/-- Claim 1. A row can be taken out of a principal minor, as a variable can be taken out of a monomial. -/
theorem remove_row {I : Finset n} {i : n} (hi : i ∈ I) :
    Certified Z H r fun x => principalMinor I (M x) - M x i i * principalMinor (I.erase i) (M x) := by
  simp only [principalMinor_expand hi, add_sub_cancel_left]
  exact .sum _ fun j hj => ((E.offDiagonal i j (Finset.ne_of_mem_erase hj).symm).mul (E.minors _ _)).mono

/-- Claim 2. A row can be put in, whether or not it is there already. -/
theorem insert_row (I : Finset n) (i : n) :
    Certified Z H (2 * r) fun x => M x i i * principalMinor I (M x) - principalMinor (insert i I) (M x) := by
  have removed := (E.remove_row (Finset.mem_insert_self i I)).mono (d' := 2 * r) |>.const_mul (-1)
  by_cases hi : i ∈ I
  · have twice := ((E.remove_row hi).mul (E.entries i)).mono (d' := 2 * r)
    have square := ((E.diagonal i).mul (E.minors (I.erase i) 1)).mono (d' := 2 * r)
    refine ((twice.add square).add removed).congr fun x => ?_
    simp only [Finset.insert_eq_of_mem hi, principalMinor]
    ring
  · exact removed.congr fun x => by rw [Finset.erase_insert hi]; ring

/-- Claim 3. Moving the rows of `J` over to `I` one by one turns `D_I D_J` into `D_{I ∪ J}`. -/
theorem merge (I J : Finset n) :
    Certified Z H (3 * r) fun x => principalMinor I (M x) * principalMinor J (M x) - principalMinor (I ∪ J) (M x) := by
  induction J using Finset.induction_on generalizing I with
  | empty => exact Certified.zero.congr (by simp)
  | insert i J hi rest =>
    have out := ((E.remove_row (Finset.mem_insert_self i J)).mul (E.minors I 1)).mono (d' := 3 * r)
    have into := ((E.insert_row I i).mul (E.minors J 1)).mono (d' := 3 * r)
    refine ((out.add into).add (rest (insert i I))).congr fun x => ?_
    simp only [Finset.erase_insert hi, Finset.insert_union, Finset.union_insert, principalMinor]
    ring

/-- **Lemma 6.6.** A combination of the products `D_I D_J` that vanishes on the cube has a certificate of degree `3 r`. -/
theorem certificate (c : Finset n × Finset n → F)
    (products : ∀ x, Φ x = ∑ p, c p * (principalMinor p.1 (M x) * principalMinor p.2 (M x)))
    (vanishes : ∀ S, ∃ x, M x = cube S ∧ Z x = 0 ∧ Φ x = 0) : Certified Z H (3 * r) Φ := by
  let merged (K : Finset n) : F := ∑ p : Finset n × Finset n, if p.1 ∪ p.2 = K then c p else 0
  have difference : Certified Z H (3 * r) fun x => Φ x - combination merged (M x) := by
    refine (Certified.sum Finset.univ fun p _ => (E.merge p.1 p.2).const_mul (c p)).congr fun x => ?_
    simp only [combination, merged, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [products, mul_sub]
  have zero : ∀ K, merged K = 0 := eq_zero_of_combination_cube fun S => by
    obtain ⟨⟨x, hM, hZ, hΦ⟩, G, eq, -⟩ := vanishes S, difference
    simpa [hM, hZ, hΦ] using eq x
  exact difference.congr (by simp [combination, zero])

end CubeEquations

end DeterminantPCP

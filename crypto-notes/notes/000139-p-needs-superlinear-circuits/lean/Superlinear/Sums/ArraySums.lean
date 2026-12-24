import Superlinear.SignedSums
import Superlinear.Sums.Sites

/-! # Array sums (Definition 8.2 and Lemma 8.3)

An *array count* has one copy of a signed circuit at each site. It multiplies the values of the copies and sums over an
array of variables. Its size is that of one copy. An *array sum* is an array count divided by a power of two, so an
array count is what the paper calls an array sum of denominator exponent 0.

All sums of Part II are built by the closure properties in this file. Part (f) of Lemma 8.3, which adds up a number from
every site, is in `Sums/Counters.lean`. The last claim of the lemma is not needed, because our invariant sums are
defined through array counts. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

variable {G K Δ Δ' α γ : Type} [AddCommGroup G] [AddCommGroup K] [Bits Δ] [Bits Δ'] [Bits α]
variable [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] [Strings γ] [Fintype γ] {s t : ℕ}

/-- `Φ` is the sum, over an array `Y` of at most `s` bits for each site, of the product over all sites `a` of a signed
circuit `σ` of size `s`. The circuit reads the data and `Y` as they are seen from `a`. -/
def IsArrayCount (A : Translations G Δ) (Φ : Δ → ℝ) (s : ℕ) : Prop :=
  ∃ (γ : Type) (_ : Strings γ) (_ : Fintype γ) (σ : Δ × (G → γ) → F2 × F2), len γ ≤ s ∧ HasCirc σ s ∧
    ∀ δ, Φ δ = ∑ Y : G → γ, ∏ a, signedValue (σ (A.act a δ, fun b => Y (b + a)))

/-- **Definition 8.2.** An array count, divided by a power of two whose exponent is at most the total size. In the
paper this exponent is a multiple of the number of sites. -/
def IsArraySum (A : Translations G Δ) (Φ : Δ → ℝ) (s : ℕ) : Prop :=
  ∃ e ≤ s * Fintype.card G, IsArrayCount A (fun δ => 2 ^ e * Φ δ) s

/-- Signed values are multiplied by an AND of their first bits and a parity of their second bits. -/
theorem signedValue_prod {ι : Type} (S : Finset ι) (x : ι → F2 × F2) :
    signedValue (∏ i ∈ S, (x i).1, ∑ i ∈ S, (x i).2) = ∏ i ∈ S, signedValue (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [prod_insert hi, prod_insert hi, sum_insert hi, ← ih, ← signedValue_mul]

/-- An array of pairs is a pair of arrays. -/
theorem sum_array_pairs {γ' : Type} [Fintype γ'] (f : (G → γ) → (G → γ') → ℝ) :
    ∑ Y : G → γ × γ', f (fun a => (Y a).1) (fun a => (Y a).2) = ∑ Y, ∑ Y', f Y Y' :=
  ((Equiv.arrowProdEquivProdArrow G (fun _ => γ) fun _ => γ').sum_comp fun p => f p.1 p.2).trans
    (Fintype.sum_prod_type _)

/-! ## Array counts -/

namespace IsArrayCount
variable {A : Translations G Δ} {Φ Ψ : Δ → ℝ}

theorem mono (h : IsArrayCount A Φ s) (le : s ≤ t) : IsArrayCount A Φ t := by
  obtain ⟨γ, _, _, σ, short, circuit, value⟩ := h
  exact ⟨γ, _, _, σ, short.trans le, circuit.mono le, value⟩

theorem congr (h : IsArrayCount A Φ s) (eq : ∀ δ, Ψ δ = Φ δ) : IsArrayCount A Ψ s := (funext eq : Ψ = Φ) ▸ h

/-- The value is an integer whose height is at most the total size. -/
theorem height (h : IsArrayCount A Φ s) (δ : Δ) : HasHeight (s * Fintype.card G) (Φ δ) := by
  obtain ⟨γ, _, _, σ, short, -, value⟩ := h
  rw [value]
  refine HasHeight.sum (h := 0) (fun Y _ => HasHeight.prod (h := 0) fun a _ => hasHeight_signedValue _) ?_
  rw [card_univ, card_strings, len_fun, Nat.mul_comm]
  exact two_pow_le (Nat.mul_le_mul_right _ short)

open Classical in
/-- **Lemma 8.3(a)**, for a test that every site has to pass. -/
theorem test (A : Translations G Δ) {P : Δ → Prop} (h : HasCirc P s) :
    IsArrayCount A (fun δ => 𝟙[∀ a, P (A.act a δ)]) s :=
  ⟨Unit, inferInstance, inferInstance, fun p => (if P p.1 then 1 else 0, 0), by simp, by gates,
    fun δ => by simp [signedValue_test, prod_ind]⟩

/-- **Lemma 8.3(a)**, for a circuit that gives every site one signed value for each `q`. -/
theorem values (A : Translations G Δ) {Q : Type} [Fintype Q] {σ : Δ → Q → F2 × F2} (h : HasCirc σ s) :
    IsArrayCount A (fun δ => ∏ a, ∏ q, signedValue (σ (A.act a δ) q)) (Fintype.card Q * 2 + s) := by
  have product : HasCirc (fun x : Q → F2 × F2 => (∏ q, (x q).1, ∑ q, (x q).2)) (Fintype.card Q * 2) := by gates
  exact ⟨Unit, inferInstance, inferInstance, _, by simp, product.comp (h.comp (Circ.fst Circ.id)),
    fun δ => by simp [signedValue_prod]⟩

/-- **Lemma 8.3(b).** A product sums over the variables of both factors. -/
theorem mul (hΦ : IsArrayCount A Φ s) (hΨ : IsArrayCount A Ψ t) :
    IsArrayCount A (fun δ => Φ δ * Ψ δ) (s + t + 2) := by
  obtain ⟨γ, _, _, σ, short, circuit, value⟩ := hΦ
  obtain ⟨γ', _, _, σ', short', circuit', value'⟩ := hΨ
  refine ⟨γ × γ', inferInstance, inferInstance,
    fun p =>
      let x := σ (p.1, fun a => (p.2 a).1)
      let y := σ' (p.1, fun a => (p.2 a).2)
      (x.1 * y.1, x.2 + y.2),
    by lengths; omega, by gates, fun δ => ?_⟩
  simp only [signedValue_mul, prod_mul_distrib]
  rw [value, value', sum_mul_sum, ← sum_array_pairs]

/-- **Lemma 8.3(c).** Summing over an array. -/
theorem sum {Φ : Δ × (G → γ) → ℝ} (h : IsArrayCount (A.withArray γ) Φ s) :
    IsArrayCount A (fun δ => ∑ Y, Φ (δ, Y)) (s + len γ) := by
  obtain ⟨γ', _, _, σ, short, circuit, value⟩ := h
  refine ⟨γ × γ', inferInstance, inferInstance, fun p => σ ((p.1, fun a => (p.2 a).1), fun a => (p.2 a).2),
    by lengths; omega, by gates, fun δ => ?_⟩
  simp only [value]
  rw [← sum_array_pairs]
  rfl

/-- Changing the data in a way that commutes with translations. Every site repeats the whole computation. -/
theorem comp {B : Translations G Δ'} {g : Δ' → Δ} (h : IsArrayCount A Φ s) (hg : HasCirc g t)
    (commutes : ∀ a δ, g (B.act a δ) = A.act a (g δ)) : IsArrayCount B (fun δ => Φ (g δ)) (s + t) := by
  obtain ⟨γ, _, _, σ, short, circuit, value⟩ := h
  exact ⟨γ, inferInstance, inferInstance, fun p => σ (g p.1, p.2), by omega, by gates,
    fun δ => by simp only [value, commutes]⟩

/-- The test that every site holds the value of `g` at that site. -/
theorem check (A : Translations G Δ) {g : Δ → γ} (hg : HasCirc g t) :
    IsArrayCount (A.withArray γ) (fun p => 𝟙[p.2 = fun a => g (A.act a p.1)]) (t + 2 * len γ) :=
  (test (A.withArray γ) (P := fun p => p.2 0 = g p.1) (by gates)).congr fun p => by simp [funext_iff]

/-- **Lemma 8.3(d).** Every site computes one entry of an array, which all sites may then read. The sum guesses the
array and checks it. -/
theorem subst {Φ : Δ × (G → γ) → ℝ} {g : Δ → γ} (h : IsArrayCount (A.withArray γ) Φ s) (hg : HasCirc g t) :
    IsArrayCount A (fun δ => Φ (δ, fun a => g (A.act a δ))) (s + t + 3 * len γ + 2) :=
  (((check A hg).mul h).sum.congr fun δ => by simp).mono (by omega)

/-- **Lemma 8.3(e).** Summing over a string that all sites have in common. Each site guesses a copy of its own and
compares it with the copies of all the others. -/
theorem sum_common {Φ : Δ × γ → ℝ} (h : IsArrayCount (A.prod (common G γ)) Φ s) :
    IsArrayCount A (fun δ => ∑ y, Φ (δ, y)) (s + Fintype.card G * (2 * len γ + 1) + len γ + 2) := by
  obtain ⟨γ', _, _, σ, short, circuit, value⟩ := h
  have ownCopy : IsArrayCount (A.withArray γ)
      (fun p => ∑ Y : G → γ', ∏ a, signedValue (σ ((A.act a p.1, p.2 a), fun b => Y (b + a)))) s :=
    ⟨γ', inferInstance, inferInstance, fun p => σ ((p.1.1, p.1.2 0), p.2), short, by gates, fun p => by simp⟩
  have compare : HasCirc (fun p : Δ × (G → γ) => ∀ b, p.2 b = p.2 0) (Fintype.card G * (2 * len γ + 1)) := by gates
  refine (((test (A.withArray γ) compare).mul ownCopy).sum.congr fun δ => ?_).mono (by omega)
  have constant (Y : G → γ) : 𝟙[∀ a b, Y (b + a) = Y (0 + a)] = ∑ y, 𝟙[Y = fun _ => y] := by
    rw [sum_eq_single (Y 0) (fun y _ hy => ind_neg fun h => hy (congrFun h 0).symm) (by simp)]
    exact ind_congr ⟨fun h => funext fun b => by simpa using h 0 b, fun h a b => by rw [h]⟩
  simp only [prod_act, arrays_act, constant, sum_mul]
  rw [sum_comm]
  simp only [sum_ind_eq, value, prod_act, common_act]

/-- Over a subgroup, one site does the work of `index` sites, one from each coset. The total size hardly changes. -/
theorem restrict (h : IsArrayCount A Φ s) {β : K →+ G} (injective : Function.Injective β) {index : ℕ}
    (sites : Fintype.card G = index * Fintype.card K) : IsArrayCount (A.restrict β) Φ (index * (s + 2)) := by
  obtain ⟨γ, _, _, σ, short, circuit, value⟩ := h
  obtain ⟨I, _, _, site, cosets⟩ := exists_cosets injective
  obtain rfl := card_cosets site sites
  have copies : HasCirc (fun (p : Δ × (K → I → γ)) i =>
      σ (A.act (site (i, 0)) p.1, fun g => byCosets site γ p.2 (g + site (i, 0)))) (Fintype.card I * s) := by
    gates [byCosets_wiring (γ := γ) site]
  have product : HasCirc (fun x : I → F2 × F2 => (∏ i, (x i).1, ∑ i, (x i).2)) (Fintype.card I * 2) := by gates
  refine ⟨I → γ, inferInstance, inferInstance, _, by lengths; gcongr; omega,
    (product.comp copies).mono (le_of_eq (by ring)), fun δ => ?_⟩
  rw [value, ← (byCosets site γ).sum_comp]
  refine sum_congr rfl fun Y _ => ?_
  rw [← site.prod_comp, Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun a _ => ?_
  simp only [signedValue_prod, byCosets_shift cosets, restrict_act, act_act, add_assoc, ← cosets, zero_add]

/-- Suppose that the data can be put together from one *column* at each site. Then an array count is a count of the
array of these columns, and `φ` may give the sites other names. -/
theorem of_columns {F : Δ → ℝ} (h : IsArrayCount A F s) (φ : K ≃+ G) {γ : Type} [Bits γ] {column : Δ → γ}
    {assemble : (G → γ) → Δ} (wiring : HasCirc assemble 0) (inverse : ∀ δ, (assemble fun a => column (A.act a δ)) = δ) :
    ∃ Φ, IsArrayCount (arrays K γ) Φ (s + 2) ∧ ∀ δ, F δ = Φ fun p => column (A.act (φ p) δ) := by
  have sites : Fintype.card G = 1 * Fintype.card K := by rw [Nat.one_mul, Fintype.card_congr φ.toEquiv]
  obtain ⟨γ', _, _, σ, short, circuit, value⟩ := h.restrict (β := φ.toAddMonoidHom) φ.injective sites
  refine ⟨_, ⟨γ', inferInstance, inferInstance, fun p => σ (assemble fun g => p.1 (φ.symm g), p.2),
    by omega, by gates, fun _ => rfl⟩, fun δ => ?_⟩
  simp only [value, arrays_act, map_add, AddEquiv.apply_symm_apply, ← A.act_act, inverse]
  rfl

theorem isArraySum (h : IsArrayCount A Φ s) : IsArraySum A Φ s := ⟨0, Nat.zero_le _, h.congr fun δ => by simp⟩

end IsArrayCount

/-! ## Array sums

They inherit the rules for array counts. In a product, the exponents of the denominators add. -/

namespace IsArraySum
variable {A : Translations G Δ} {Φ Ψ : Δ → ℝ}

theorem mono (h : IsArraySum A Φ s) (le : s ≤ t) : IsArraySum A Φ t :=
  let ⟨e, he, count⟩ := h
  ⟨e, he.trans (Nat.mul_le_mul_right _ le), count.mono le⟩

theorem congr (h : IsArraySum A Φ s) (eq : ∀ δ, Ψ δ = Φ δ) : IsArraySum A Ψ s := (funext eq : Ψ = Φ) ▸ h

/-- **Lemma 8.3(a).** The same signed sum at every site. -/
theorem product (A : Translations G Δ) {F : Δ → ℝ} (h : IsSignedSum F s) :
    IsArraySum A (fun δ => ∏ a, F (A.act a δ)) s := by
  obtain ⟨z, e, σ, he, hz, circuit, value⟩ := h
  refine ⟨e * Fintype.card G, Nat.mul_le_mul_right _ (by omega), Word z, inferInstance, inferInstance,
    fun p => σ (p.1, p.2 0), by simpa using hz, by gates, fun δ => ?_⟩
  simp only [value, zero_add]
  rw [prod_div_distrib, prod_const, card_univ, ← pow_mul, mul_div_cancel₀ _ (by positivity), Fintype.prod_sum]

@[inherit_doc IsArrayCount.mul]
theorem mul (hΦ : IsArraySum A Φ s) (hΨ : IsArraySum A Ψ t) : IsArraySum A (fun δ => Φ δ * Ψ δ) (s + t + 2) :=
  let ⟨e, he, count⟩ := hΦ
  let ⟨e', he', count'⟩ := hΨ
  ⟨e + e', by simp only [Nat.add_mul]; omega, (count.mul count').congr fun δ => by ring⟩

@[inherit_doc IsArrayCount.sum]
theorem sum {Φ : Δ × (G → γ) → ℝ} (h : IsArraySum (A.withArray γ) Φ s) :
    IsArraySum A (fun δ => ∑ Y, Φ (δ, Y)) (s + len γ) :=
  let ⟨e, he, count⟩ := h
  ⟨e, he.trans (Nat.mul_le_mul_right _ (by omega)), count.sum.congr fun _ => mul_sum ..⟩

@[inherit_doc IsArrayCount.comp]
theorem comp {B : Translations G Δ'} {g : Δ' → Δ} (h : IsArraySum A Φ s) (hg : HasCirc g t)
    (commutes : ∀ a δ, g (B.act a δ) = A.act a (g δ)) : IsArraySum B (fun δ => Φ (g δ)) (s + t) :=
  let ⟨e, he, count⟩ := h
  ⟨e, he.trans (Nat.mul_le_mul_right _ (by omega)), count.comp hg commutes⟩

@[inherit_doc IsArrayCount.subst]
theorem subst {Φ : Δ × (G → γ) → ℝ} {g : Δ → γ} (h : IsArraySum (A.withArray γ) Φ s) (hg : HasCirc g t) :
    IsArraySum A (fun δ => Φ (δ, fun a => g (A.act a δ))) (s + t + 3 * len γ + 2) :=
  let ⟨e, he, count⟩ := h
  ⟨e, he.trans (Nat.mul_le_mul_right _ (by omega)), count.subst hg⟩

@[inherit_doc IsArrayCount.restrict]
theorem restrict (h : IsArraySum A Φ s) {β : K →+ G} (injective : Function.Injective β) {index : ℕ}
    (sites : Fintype.card G = index * Fintype.card K) : IsArraySum (A.restrict β) Φ (index * (s + 2)) :=
  let ⟨e, he, count⟩ := h
  ⟨e, he.trans (by rw [sites]; linarith [Nat.zero_le (index * Fintype.card K)]), count.restrict injective sites⟩

/-- Summing over an array on a larger group `G`. Each site guesses `index` entries, one from each coset. -/
theorem sum_larger {B : Translations K Δ} {β : K →+ G} {Φ : Δ × (G → γ) → ℝ}
    (h : IsArraySum (B.prod ((arrays G γ).restrict β)) Φ s) (injective : Function.Injective β) {index : ℕ}
    (sites : Fintype.card G = index * Fintype.card K) :
    IsArraySum B (fun δ => ∑ Y, Φ (δ, Y)) (s + index * len γ) := by
  obtain ⟨I, _, _, site, cosets⟩ := exists_cosets injective
  obtain rfl := card_cosets site sites
  have grouped : IsArraySum (B.withArray (I → γ)) (fun p => Φ (p.1, byCosets site γ p.2)) (s + 0) :=
    h.comp (by gates [byCosets_wiring (γ := γ) site]) fun a p => by simp [byCosets_shift cosets]
  exact (grouped.sum.congr fun δ => ((byCosets site γ).sum_comp fun Y => Φ (δ, Y)).symm).mono (by simp)

end IsArraySum
end Superlinear

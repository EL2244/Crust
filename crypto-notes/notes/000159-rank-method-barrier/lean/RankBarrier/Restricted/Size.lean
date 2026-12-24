import RankBarrier.Circuits.Building
import RankBarrier.Restricted.Recursion

/-!
# The circuit of the recursion

We count the gates of the recursion (7.1) for all three models at once. A word may be *placed* at any position `p`, with its
letters replaced by values `x p i`, `x (p + 1) j`, … that depend on their positions. The circuit has one copy of each entry
of `Z_e` for each interval of `e` consecutive positions, so that every product joins two adjacent intervals.
-/

noncomputable section

namespace RankBarrier

open Finset
open MvPolynomial (monomialsOfDegree)

variable {F B T : Type} [Field F] [Ring B] [Algebra F B] [Grades T] {m n d L e : ℕ} (x : ℕ → Fin n → B)

/-- The word `i j …`, placed at the position `p`, is the product `x p i * x (p + 1) j * …`. -/
def placeWord : ℕ → List (Fin n) → B
  | _, [] => 1
  | p, i :: u => x p i * placeWord (p + 1) u

/-- A polynomial is placed word by word. -/
def place (p : ℕ) : NCPolynomial (Fin n) F →ₗ[F] B :=
  Finsupp.linearCombination F (fun u : FreeAddMonoid (Fin n) => placeWord x p u.toList) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap

theorem place_single (p : ℕ) (u : FreeAddMonoid (Fin n)) (c : F) :
    place x p (.single u c) = c • placeWord x p u.toList :=
  Finsupp.linearCombination_single ..

theorem place_word (p : ℕ) (u : List (Fin n)) : place (F := F) x p (word u) = placeWord x p u :=
  (place_single ..).trans (one_smul ..)

theorem placeWord_append (p : ℕ) (u v : List (Fin n)) :
    placeWord x p (u ++ v) = placeWord x p u * placeWord x (p + u.length) v := by
  induction u generalizing p with
  | nil => exact (one_mul _).symm
  | cons i u ih => simp only [List.cons_append, placeWord, ih, mul_assoc, List.length_cons, add_assoc, add_comm 1]

/-- The second factor of a product starts where the first one ends. -/
theorem place_mul (p : ℕ) {f g : NCPolynomial (Fin n) F} {e' : ℕ} (hf : f ∈ wordSpace F n e) (hg : g ∈ wordSpace F n e') :
    place x p (f * g) = place x p f * place x (p + e) g := by
  refine sub_eq_zero.1 <| wordSpace_le (S := LinearMap.ker
    (place x p ∘ₗ .mulRight F g - LinearMap.mulRight F (place x (p + e) g) ∘ₗ place x p)) (fun u hu => ?_) hf
  refine wordSpace_le (S := LinearMap.ker (place x p ∘ₗ .mulLeft F (word u) -
    LinearMap.mulLeft F (place (F := F) x p (word u)) ∘ₗ place x (p + e))) (fun v _ => ?_) hg
  simp [← word_append, place_word, placeWord_append, hu]

/-- The inputs `S` of a circuit hold the values `x p i` for the first `d` positions, and `grade p e` is the grade of an
interval of `e` positions that starts at `p`. -/
structure IsPlacement (d : ℕ) (grade : ℕ → ℕ → T) (S : Set (T × B)) : Prop where
  input : ∀ p < d, ∀ i, (grade p 1, x p i) ∈ S
  joins : ∀ p e e', Grades.Joins (grade p e) (grade (p + e) e') (grade p (e + e'))

/-- A bound on the number of gates, for tuples with `w` entries: `d` levels, each with `d` copies of `w` linear combinations,
of `n` variables or of `d w²` products. -/
def recursionSize (n d w : ℕ) : ℕ := d * (d * w * (3 * (n + d * (w * w)) + 1)) + 1

namespace Slots

variable {x} (π : Slots m d L) {grade : ℕ → ℕ → T} {S : Set (T × B)} {Z₁ : WordTuple F m n}

local notation "Y₄" => monomialsOfDegree (Fin m) 4

/-- Every entry of `Z_e` is a linear combination of products of two earlier entries. -/
theorem coeff_next_mem (Z : ℕ → WordTuple F m n) (μ : Fin m →₀ ℕ) {V : Submodule F (NCPolynomial (Fin n) F)}
    (h : ∀ l ∈ Ioo 0 e, ∀ ν ν' : Y₄, (Z l).coeff ν.1 * (Z (e - l)).coeff ν'.1 ∈ V) : (π.next Z e).coeff μ ∈ V := by
  refine (V.comap (Tuple.entry F μ)).sum_mem fun l hl => Submodule.sum_mem _ fun j _ => ?_
  rw [read, read, π.proj_apply, π.proj_apply, sum_mul_sum]
  refine Submodule.sum_mem _ fun ν _ => Submodule.sum_mem _ fun ν' _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, Submodule.mem_comap, Tuple.entry_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split
  exacts [h l hl _ _, zero_mem _]

/-- One copy of one entry, from the copies of the entries of lower degree. -/
private theorem derives_entry (placement : IsPlacement x d grade S) (hZ : Z₁ ∈ tuples m 4 (wordSpace F n 1))
    (lower : ∀ l ∈ Ioo 0 e, ∀ p, p + l ≤ d → ∀ μ ∈ Y₄, (grade p l, place x p ((π.run 1 (fun _ => Z₁) l).coeff μ)) ∈ S)
    (pos : 0 < e) {p : ℕ} (fits : p + e ≤ d) (μ : Fin m →₀ ℕ) :
    Derives F (3 * (n + d * (#Y₄ * #Y₄)) + 1) S {(grade p e, place x p ((π.run 1 (fun _ => Z₁) e).coeff μ))} := by
  obtain rfl | high := (Nat.succ_le_of_lt pos).eq_or_lt
  · rw [π.run_of_le le_rfl]
    refine (Derives.span (fun i => .of_mem (placement.input p fits i)) ?_).mono (by rw [Fintype.card_fin]; omega)
    refine wordSpace_le (S := .comap (place x p) (.span F (.range (x p)))) (fun u hu => ?_) (coeff_mem_of_mem_tuples hZ μ)
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hu
    exact Submodule.subset_span ⟨i, ((place_word x p [i]).trans (mul_one _)).symm⟩
  · let entry (l : ℕ) (ν : Y₄) := (π.run 1 (fun _ => Z₁) l).coeff ν.1
    have product (l) (hl : l ∈ Ioo 0 e) (ν ν' : Y₄) :
        Derives F 1 S {(grade p e, place x p (entry l ν * entry (e - l) ν'))} := by
      have ⟨pos, lt⟩ := mem_Ioo.1 hl
      rw [place_mul x p (coeff_mem_of_mem_tuples (π.run_one_mem hZ pos) _)
        (coeff_mem_of_mem_tuples (π.run_one_mem hZ (Nat.sub_pos_of_lt lt)) _)]
      refine (Derives.of_mem (lower l hl p (by omega) _ ν.2)).mul
        (.of_mem (lower (e - l) (mem_Ioo.2 (by omega)) (p + l) (by omega) _ ν'.2)) ?_
      simpa only [Nat.add_sub_cancel' lt.le] using placement.joins p l (e - l)
    refine (Derives.span (fun i : Ioo 0 e × Y₄ × Y₄ => product i.1 i.1.2 i.2.1 i.2.2) ?_).mono ?_
    · rw [π.run_of_lt high, ← Submodule.mem_comap]
      exact π.coeff_next_mem _ μ fun l hl ν ν' => Submodule.subset_span ⟨(⟨l, hl⟩, ν, ν'), rfl⟩
    · have := Nat.mul_le_mul_right (#Y₄ * #Y₄) (by rw [Nat.card_Ioo]; omega : #(Ioo 0 e) ≤ d)
      simp only [Fintype.card_prod, Fintype.card_coe]
      omega

/-- **Proposition 7.3, the circuit.** -/
theorem derives_output [NeZero m] (placement : IsPlacement x d grade S) (pos : 0 < d) {f : NCPolynomial (Fin n) F}
    (hf : f ∈ π.outputs F n) : Derives F (recursionSize n d #Y₄) S {(grade 0 d, place x 0 f)} := by
  obtain ⟨c, Z₁, hZ, rfl⟩ := hf
  let copy (e p : ℕ) (μ : Fin m →₀ ℕ) : T × B := (grade p e, place x p ((π.run 1 (fun _ => Z₁) e).coeff μ))
  have levels (k : ℕ) : Derives F (k * (d * #Y₄ * (3 * (n + d * (#Y₄ * #Y₄)) + 1))) S
      {y | ∃ e ∈ Ioo 0 (k + 1), ∃ p, p + e ≤ d ∧ ∃ μ ∈ Y₄, copy e p μ = y} := by
    induction k with
    | zero => exact .done fun _ ⟨e, he, _⟩ => absurd (mem_Ioo.1 he) (by omega)
    | succ k ih =>
      rw [Nat.succ_mul k]
      refine ih.andThen (((Derives.image (I := range (d - k) ×ˢ Y₄) (x := fun i => copy (k + 1) i.1 i.2) fun i hi =>
        π.derives_entry ?_ hZ ?_ k.succ_pos ?_ i.2).keep.outputs ?_).mono ?_)
      · exact ⟨fun p hp i => .inl (placement.input p hp i), placement.joins⟩
      · exact fun l hl p fits μ hμ => .inr ⟨l, hl, p, fits, μ, hμ, rfl⟩
      · have := mem_range.1 (mem_product.1 hi).1
        omega
      · rintro _ ⟨e, he, p, fits, μ, hμ, rfl⟩
        obtain rfl | lower := eq_or_ne e (k + 1)
        · exact .inr ⟨(p, μ), mem_product.2 ⟨mem_range.2 (by omega), hμ⟩, rfl⟩
        · exact .inl (.inr ⟨e, by rw [mem_Ioo] at he ⊢; omega, p, fits, μ, hμ, rfl⟩)
      · rw [card_product, card_range]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le d k))
  rw [LinearMap.map_smul]
  exact ((levels d).outputs (Set.singleton_subset_iff.2
    ⟨d, mem_Ioo.2 (by omega), 0, by omega, .single 0 4, by simp [Finsupp.single_apply], rfl⟩)).smul c

end Slots

end RankBarrier

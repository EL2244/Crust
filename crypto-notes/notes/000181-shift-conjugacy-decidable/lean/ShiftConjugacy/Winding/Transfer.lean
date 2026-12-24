import ShiftConjugacy.Winding.Words
import ShiftConjugacy.Winding.Loops
/-!
# The residues of carrying a loop

Four letters carry a loop t^d = t^a t^b to a spare vertex (Figure 3). Apart from a change of numbering, their residues
are those of turning the orbit by b steps. The first and last letters change only edges that lie on no cycle, so they
have no residue. The two in the middle multiply the generator of the loop by t^b.

The outer letters involve 1 / (1 - t^d). We cut it off, and so follow the graphs only modulo t^(k+2), which is all that
the residue modulo k sees.
-/
namespace ShiftConjugacy.Companion
open PowerSeries Matrix Finset SignGyration
noncomputable section
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable {k : ℕ} {N N' N'' M P Q : SeriesMatrix ι} {z z' : ZMod k} {i j : ι} {x : Series} {p p' : σ ↪ ι}
  {B : SeriesMatrix σ}

omit [Fintype ι] in
theorem atZero_letter : atZero (𝐞 i j x) = 𝐞 i j (C (constantCoeff x)) := letter_map _

/-- A letter has no residue if no edge enters the vertex whose row it changes. -/
theorem Carries.turn_letter (h : Carries p B N) (hB : Normal B) (hi : i ∉ Set.range p) (hj : j ∈ Set.range p)
    (hx : x ∈ polys) : turn (𝐞 i j x) N = 0 := by
  have ne : i ≠ j := fun e => hi (e ▸ hj)
  have word : Word polys (𝐞 i j x) := .letter ne hx
  have out y : p y ≠ i := fun e => hi ⟨y, e⟩
  have after : Carries p B (act (𝐞 i j x) N) := by
    refine ⟨h.toNormal.act word, fun y y' => ?_, fun l hl l' => ?_⟩ <;>
      simp only [Companion.act, letter_inv ne, atZero_letter, mul_letter_apply, letter_mul_apply, h.outside i hi]
    · simp [out, h.inside]
    · have : l ≠ j := fun e => hl (e ▸ hj)
      simp [h.outside l hl, this, this.symm]
  obtain ⟨v, hv⟩ := h.exists_residue hB
  -- Forgetting the vertex i has the same residues before and after the letter, and it forgets the letter too.
  have both := (multiplies_turn word h.toNormal).trans (h.same_residue after hB hv)
  have forgotten : inclusion p * 𝐞 i j x = (inclusion p : Matrix σ ι Series) :=
    Matrix.ext fun y l => by simp only [mul_letter_apply]; simp [inclusion, out]
  rw [forgotten] at both
  exact add_eq_left.1 (both.unique hv)

/-- Modulo t^(k+2), the word P takes N to N', and its residue modulo k is z. -/
structure Leads (k : ℕ) (P N N' : SeriesMatrix ι) (z : ZMod k) : Prop where
  word : Word polys P
  normal : Normal N
  agree : Agree (k + 2) (act P N) N'
  residue : turn P N k = z

theorem Leads.trans (h : Leads k Q N N' z) (h' : Leads k P N' N'' z') : Leads k (P * Q) N N'' (z + z') :=
  ⟨h'.word.mul h.word, h.normal, by rw [act_mul]; exact (h.agree.mul _ _).trans h'.agree, by
    rw [turn_mul h'.word h.word h.normal, Pi.add_apply, turn_congr h'.word (h.normal.act h.word) h'.normal h.agree,
      h.residue, h'.residue, add_comm]⟩

theorem Leads.symm (h : Leads k P N N' z) (hN' : Normal N') : Leads k P⁻¹ N' N (-z) := by
  have := h.trans ⟨h.word.inv, hN', .refl _, rfl⟩
  rw [h.word.inv_mul] at this
  exact ⟨h.word.inv, hN', by simpa only [act_one] using this.agree.symm,
    eq_neg_of_add_eq_zero_right (by rw [← this.residue, turn_one h.normal, Pi.zero_apply])⟩

theorem Leads.of_agree (hP : Word polys P) (hN : Normal N) (h : Agree (k + 2) (P * N) (N' * atZero P)) :
    Leads k P N N' (turn P N k) := by
  have := h.mul 1 (atZero P⁻¹)
  rw [one_mul, one_mul, mul_assoc N', ← atZero_mul, hP.mul_inv, atZero_one, mul_one] at this
  exact ⟨hP, hN, this, rfl⟩

/-! ## Carrying a loop -/

/-- A loop of length `d` at each of the vertices `p x`. -/
def placed (d : ℕ) (p : σ ↪ ι) : SeriesMatrix ι := diagonal fun l => if l ∈ Set.range p then 1 - X ^ d else 1

/-- The change of numbering between these loops and the standard ones. -/
def offset (d : ℕ) (p : σ ↪ ι) : ∀ k, ZMod k := Classical.epsilon (Multiplies (placed d p) (loops d σ) (inclusion p))

variable {d : ℕ} [NeZero d]

theorem carries_placed (d : ℕ) [NeZero d] (p : σ ↪ ι) : Carries p (loops d σ) (placed d p) := by
  refine ⟨⟨.diagonal fun _ => ite_mem' loop_mem_polys (one_mem _), ?_⟩, fun x y => ?_, fun l hl l' => ?_⟩
  · rw [atZero, placed, diagonal_map (map_zero _), ← diagonal_one]
    exact congrArg _ (funext fun l => by split_ifs <;> simp [NeZero.ne d])
  · simp [placed, loops, diagonal_apply]
  · rw [placed, diagonal_apply, Matrix.one_apply]
    exact ite_congr rfl (fun e => ite_eq_right (e ▸ hl)) fun _ => rfl

theorem multiplies_offset (d : ℕ) [NeZero d] (p : σ ↪ ι) :
    Multiplies (placed d p) (loops d σ) (inclusion p) (offset d p) :=
  Classical.epsilon_spec ((carries_placed d p).exists_residue normal_loops)

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- Edges may be added from the other vertices. -/
theorem Carries.add_edges (h : Carries p B N) (hi : i ∉ Set.range p) (hj : j ∈ Set.range p) (hx : x ∈ polys)
    (h0 : constantCoeff x = 0) : Carries p B (N - single i j x) := by
  refine ⟨⟨h.polynomial.sub (.single hx), .trans (Matrix.ext fun l l' => ?_) h.const⟩,
    fun y y' => ?_, fun l hl l' => ?_⟩
  · simp [atZero_apply, single_apply, apply_ite constantCoeff, h0]
  · rw [Matrix.sub_apply, single_apply, ite_eq_right fun e => hi ⟨y, e.1.symm⟩, sub_zero, h.inside]
  · rw [Matrix.sub_apply, single_apply, ite_eq_right fun e => hl (by rwa [← e.2]), sub_zero, h.outside l hl]

/-- `p'` is `p` with the loop at `i` moved to the spare vertex `j`. -/
structure Relocates (p p' : σ ↪ ι) (i j : ι) : Prop where
  source : i ∈ Set.range p
  spare : j ∉ Set.range p
  apply : ∀ x, p' x = if p x = i then j else p x

namespace Relocates
variable (h : Relocates p p' i j) {a b : ℕ} {a₀ : ℤ} {v : Series}
include h

section
omit [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem ne : i ≠ j := fun e => h.spare (e ▸ h.source)

theorem mem_range (l : ι) : l ∈ Set.range p' ↔ Equiv.swap i j l ∈ Set.range p := exists_congr fun x => by
  rw [← Equiv.swap_apply_eq_iff, Equiv.swap_apply_def, ite_eq_right (not_exists.1 h.spare x), h.apply]

theorem vacated : i ∉ Set.range p' := by rw [h.mem_range, Equiv.swap_apply_left]; exact h.spare

theorem target : j ∈ Set.range p' := by rw [h.mem_range, Equiv.swap_apply_right]; exact h.source

end

theorem exists_diagonal (sum : a + b = d) : ∃ w : ι → Series, w i = 1 - X ^ a * X ^ b ∧ w j = 1 ∧
    placed d p = diagonal w ∧ placed d p' = diagonal fun l => w (Equiv.swap i j l) :=
  ⟨_, (ite_eq_left h.source).trans (by rw [← pow_add, sum]), ite_eq_right h.spare, rfl, by simp only [placed, h.mem_range]⟩

/-- After the first letter, an edge t^b leads from the spare vertex to the loop. -/
theorem carries_first (pos : b ≠ 0) : Carries p (loops d σ) (placed d p - single j i (X ^ b)) :=
  (carries_placed d p).add_edges h.spare h.source (pow_mem X_mem_polys b) (by simp [pos])

/-- Before the last letter, an edge t^a leads from the vacated vertex to the loop, unless a = 0. -/
theorem carries_last (const : constantCoeff (X ^ a : Series) = a₀) :
    Carries p' (loops d σ) (placed d p' - single i j (X ^ a - C a₀)) :=
  (carries_placed d p').add_edges h.vacated h.target (sub_mem (pow_mem X_mem_polys a) (C_mem_polys a₀))
    (by rw [map_sub, const, constantCoeff_C, sub_self])

/-- The first letter pulls the edge t^b in from infinity. -/
theorem leads_pull (sum : a + b = d) (pos : b ≠ 0) (hv : v ∈ polys) (inverse : X ^ (k + 2) ∣ (1 - X ^ d) * v - 1) :
    Leads k (𝐞 j i (-(X ^ b * v))) (placed d p) (placed d p - single j i (X ^ b)) 0 := by
  obtain ⟨w, wi, -, before, -⟩ := h.exists_diagonal sum
  obtain ⟨error, inverse⟩ := inverse
  rw [← sum, pow_add X a] at inverse
  have entry := neg_mem (mul_mem (pow_mem X_mem_polys b) hv)
  have leads := Leads.of_agree (k := k) (N' := placed d p - single j i (X ^ b)) (.letter h.ne.symm entry)
    (carries_placed d p).toNormal fun l l' => by
      have const : constantCoeff (X ^ b : Series) = 0 := by simp [pos]
      simp only [atZero_letter, map_neg, map_mul, const, zero_mul, neg_zero, map_zero, transvection_zero, mul_one,
        Matrix.sub_apply, letter_mul_apply, before, diagonal_apply w i, single_apply, eq_comm (a := j), ite_and, wi]
      split_ifs
      · exact ⟨-(X ^ b * error), by linear_combination -X ^ b * inverse⟩
      all_goals simp
  rwa [(carries_placed d p).turn_letter normal_loops h.spare h.source entry] at leads

/-- The last letter pushes the edge t^a off to infinity. -/
theorem leads_push (sum : a + b = d) (const : constantCoeff (X ^ a : Series) = a₀) (hv : v ∈ polys)
    (inverse : X ^ (k + 2) ∣ (1 - X ^ d) * v - 1) :
    Leads k (𝐞 i j (X ^ a * v)) (placed d p' - single i j (X ^ a - C a₀)) (placed d p') 0 := by
  obtain ⟨w, wi, wj, -, after⟩ := h.exists_diagonal sum
  obtain ⟨error, inverse⟩ := inverse
  have one : constantCoeff v = 1 := by simpa [NeZero.ne d, sub_eq_zero] using congrArg constantCoeff inverse
  rw [← sum, pow_add X a] at inverse
  have ij := h.ne
  have entry := mul_mem (pow_mem X_mem_polys a) hv
  have last := h.carries_last (d := d) const
  have leads := Leads.of_agree (k := k) (N' := placed d p') (.letter ij entry) last.toNormal fun l l' => by
    refine ⟨if l = i ∧ l' = j then X ^ a * error else 0, ?_⟩
    simp only [atZero_letter, map_mul constantCoeff, const, one, Matrix.sub_apply, letter_mul_apply, mul_letter_apply,
      after]
    by_cases e : l = i <;> by_cases e' : l' = j <;> simp [e, e', Ne.symm, ij, wi, wj]
    linear_combination X ^ a * inverse
  rwa [last.turn_letter normal_loops h.vacated h.target entry] at leads

/-- The two letters in the middle make the loop a cycle through both vertices, and then a loop at the other one. -/
theorem act_middle (sum : a + b = d) (pos : b ≠ 0) (const : constantCoeff (X ^ a : Series) = a₀)
    (word : Word polys (𝐞 j i (X ^ b) * 𝐞 i j (-X ^ a))) :
    act (𝐞 j i (X ^ b) * 𝐞 i j (-X ^ a)) (placed d p - single j i (X ^ b)) =
      placed d p' - single i j (X ^ a - C a₀) := by
  obtain ⟨w, wi, wj, before, after⟩ := h.exists_diagonal sum
  have zero : constantCoeff (X ^ b : Series) = 0 := by simp [pos]
  have ij := h.ne
  refine act_eq word (Matrix.ext fun l l' => ?_)
  simp only [atZero_mul, atZero_letter, map_neg, const, zero, map_zero, transvection_zero, one_mul, mul_assoc,
    Matrix.sub_apply, letter_mul_apply, mul_letter_apply, before, after]
  by_cases li : l = i <;> by_cases lj : l = j <;> by_cases l'i : l' = i <;> by_cases l'j : l' = j <;>
    simp [li, lj, l'i, l'j, Ne.symm, ij, ij.symm, wi, wj, diagonal_apply, Equiv.swap_apply_def] <;> ring

/-- On the loops, they are multiplication by t^b. A loop that stays where it is must then have length b. -/
theorem middle_on_loops (sum : a + b = d) (alone : ∀ x, p x = i ∨ b = d) :
    (inclusion p' : Matrix σ ι Series) * (𝐞 j i (X ^ b) * 𝐞 i j (-X ^ a) : SeriesMatrix ι) =
      (X ^ b : Series) • inclusion p + loops d σ * (inclusion p' : Matrix σ ι Series) := Matrix.ext fun x l => by
  have ij := h.ne
  have spare := not_exists.1 h.spare x
  simp only [inclusion_mul, submatrix_apply, id, letter_mul_apply, Matrix.add_apply, loops, diagonal_mul]
  by_cases e : p x = i
  · by_cases li : l = i <;> by_cases lj : l = j <;>
      simp [inclusion, letter_apply, h.apply, e, li, lj, Ne.symm, ij, ij.symm, ← sum] <;> ring
  · by_cases e' : p x = l <;>
      simp [inclusion, letter_apply, h.apply, e, Ne.symm e, spare, (alone x).resolve_left e] <;> simp [e']

/-- **The four letters undo b shifts of the loops**, apart from the change of numbering. -/
theorem leads_transfer (sum : a + b = d) (pos : b ≠ 0) (alone : ∀ x, p x = i ∨ b = d) (hv : v ∈ polys)
    (inverse : X ^ (k + 2) ∣ (1 - X ^ d) * v - 1) :
    Leads k (transfer i j (X ^ a) (X ^ b) v) (placed d p) (placed d p')
      (offset d p k - b • shiftResidue d (Fintype.card σ) k - offset d p' k) := by
  have word : Word polys (𝐞 j i (X ^ b) * 𝐞 i j (-X ^ a)) :=
    .mul (.letter h.ne.symm (pow_mem X_mem_polys b)) (.letter h.ne (neg_mem (pow_mem X_mem_polys a)))
  have first := h.carries_first (d := d) pos
  have middle := h.act_middle sum pos rfl word
  -- Compare the graphs before and after the middle letters with the standard loops.
  have before := (carries_placed d p).same_residue first normal_loops (multiplies_offset d p)
  have after := (carries_placed d p').same_residue (h.carries_last (a := a) rfl) normal_loops (multiplies_offset d p')
  have turned := ((multiplies_turn word first.toNormal).trans (middle ▸ after)).homotopic before normal_loops
    after.polynomial (h.middle_on_loops sum alone) degreeLT_loops hasResidue_shift
  convert ((h.leads_pull sum pos hv inverse).trans ⟨word, first.toNormal, middle ▸ .refl _, rfl⟩).trans
    (h.leads_push sum rfl hv inverse) using 1
  · simp only [transfer, mul_assoc]
  · rw [eq_sub_of_add_eq' turned]; simp

end Relocates

end
end ShiftConjugacy.Companion

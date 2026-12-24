import RandomWiring.FiniteTest.Extendable
import RandomWiring.Statements

/-!
# A finite test for admissibility

The condition (Quartets) puts no bound on the radius of the trees. It follows from the two finite conditions (Planes)
and (Zero-sum) (Proposition 16.2). The first handles four words with the sum zero, and the second reduces the general
case to this one, by way of words with two and with three values.
-/

namespace RandomWiring
open Function

variable {F : Type} [Words F] {a : ℕ} {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F}

/-! ## Coordinates in a plane -/

/-- The point of the plane of `α` and `β` that has the coordinates `c`. -/
def planePoint (α β : F) (c : Bool × Bool) : F := cond c.1 1 0 * α + cond c.2 1 0 * β

theorem mem_plane {α β x : F} : x ∈ plane α β ↔ ∃ c, x = planePoint α β c := by
  constructor
  · rintro (eq | eq | eq | (eq : x = α + β))
    · exact ⟨(false, false), by simp [planePoint, eq]⟩
    · exact ⟨(true, false), by simp [planePoint, eq]⟩
    · exact ⟨(false, true), by simp [planePoint, eq]⟩
    · exact ⟨(true, true), by simp [planePoint, eq]⟩
  · rintro ⟨⟨_ | _, _ | _⟩, rfl⟩ <;> simp [planePoint, plane]

theorem sum_planePoint (α β : F) {c : Fin 4 → Bool × Bool} (all : Bijective c) : ∑ i, planePoint α β (c i) = 0 := by
  rw [all.sum_comp (planePoint α β)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, planePoint, Bool.cond_true, Bool.cond_false]
  grind

theorem paired_planePoint {α β : F} (line : α = 0 ∨ β = 0) {c : Fin 4 → Bool × Bool} (all : Bijective c) :
    Paired fun i => planePoint α β (c i) := by
  refine (paired_or_injective (sum_planePoint α β all)).resolve_right fun distinct => ?_
  have distinct : Injective (planePoint α β) := Injective.of_comp_right (g := c) distinct all.2
  obtain rfl | rfl := line
  · exact absurd (@distinct (false, false) (true, false) (by simp [planePoint])) (by decide)
  · exact absurd (@distinct (false, false) (false, true) (by simp [planePoint])) (by decide)

/-! ## Step 1: words with the sum zero -/

/-- Any four distinct words in a coset of `V` are extendable at the port `p`. -/
def CosetsExtend (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) (p : Port a) (V : Set F) : Prop :=
  ∀ (σ : Fin 4 → F) (v : F), Injective σ → (∀ i, σ i - v ∈ V) → Extendable S M p σ

/-- For a line there is nothing to prove, since its cosets do not have four distinct words. -/
theorem cosetsExtend_line (p : Port a) (α : F) : CosetsExtend S M p {0, α} := by
  intro σ v distinct mem
  have repeated : σ 0 = σ 1 ∨ σ 0 = σ 2 ∨ σ 1 = σ 2 := by grind [mem 0, mem 1, mem 2]
  simp [distinct.eq_iff] at repeated

/-- A node that passes a plane on leaves paired words at all its ports but one, and a coset of the new plane there. -/
theorem cosetsExtend_of_passesOn (mds : IsMDS M) (three_le : 3 ≤ a) {p q : Port a} {V : Set F} (ne : q ≠ p)
    (passes : ∀ i, ∃ V', CosetsExtend S M (opposite q i) V' ∧ PassesOn S M p V q V') : CosetsExtend S M p V := by
  refine fun σ v distinct mem => .of_node fun key far => ?_
  obtain ⟨V', next, z, z', rfl, vanishes, u, u', rfl⟩ := passes (far q)
  choose c coordinates using fun i => mem_plane.1 (mem i)
  have all : Bijective c := (Fintype.bijective_iff_injective_and_card c).2
    ⟨fun i j same => distinct (sub_left_injective (b := v) (by simp only [coordinates, same])), by simp⟩
  -- Start from a codeword that puts the words at `p` and at `q` into the right cosets.
  obtain ⟨before, after, shift⟩ := across_eq_shift S (key q) q
  obtain ⟨y, prescribed⟩ := mds.exists_codeword (s := {q, p}) ((Finset.card_pair ne).le.trans (by omega))
    fun r => if r = p then v else u - before
  have at_p : codeword M y p = v := by simpa using prescribed p (by simp)
  have at_q : codeword M y q = u - before := by simpa [ne] using prescribed q (by simp)
  have words (i : Fin 4) (r : Port a) : codeword M (y + ((cond (c i).1 1 0 : F) • z + (cond (c i).2 1 0 : F) • z')) r =
      codeword M y r + planePoint (codeword M z r) (codeword M z' r) (c i) := by
    simp only [codeword_add, codeword_smul, planePoint]
  refine ⟨_, fun i => (words i p).trans (by rw [at_p, ← coordinates]; ring), fun r other => ?_⟩
  simp only [words]
  have finish (paired : Paired fun i => planePoint (codeword M z r) (codeword M z' r) (c i)) :=
    Paired.extendable (S := S) (p := opposite r (far r)) mds
      (paired.map fun x => across S (key r) r (codeword M y r + x))
  obtain rfl | third := eq_or_ne r q
  · refine (paired_or_injective (sum_planePoint _ _ all)).elim finish fun distinct' => ?_
    refine next _ (after - u') (fun i j same => distinct' (add_left_cancel (across_injective S _ r same)))
      fun i => ⟨_, mem_plane.2 ⟨c i, rfl⟩, ?_⟩
    simp only [shift, at_q]
    rw [add_right_comm (u - before), sub_add_cancel]
    ring
  · exact finish (paired_planePoint (vanishes r other third) all)

theorem Planes.extendable (planes : Planes S M) (mds : IsMDS M) (three_le : 3 ≤ a) (p : Port a) {σ : Fin 4 → F}
    (sum : ∑ i, σ i = 0) : Extendable S M p σ := by
  refine (paired_or_injective sum).elim (Paired.extendable mds) fun distinct => ?_
  have cosets : CosetsExtend S M p (plane (σ 1 - σ 0) (σ 2 - σ 0)) :=
    planes (fun p => {V | CosetsExtend S M p V}) cosetsExtend_line
      (fun _ _ _ ne passes => cosetsExtend_of_passesOn mds three_le ne passes) p _ _
  rw [Fin.sum_univ_four] at sum
  have last : σ 3 - σ 0 = σ 1 - σ 0 + (σ 2 - σ 0) := by grind
  exact cosets σ (σ 0) distinct fun
    | 0 => .inl (sub_self _)
    | 1 => .inr (.inl rfl)
    | 2 => .inr (.inr (.inl rfl))
    | 3 => .inr (.inr (.inr last))

/-! ## Steps 2 to 4: words with two, three and four values -/

/-- One node turns three equal words and a different one into words with the sum zero. -/
theorem extendable_odd_one_out (mds : IsMDS M) (three_le : 3 ≤ a) (planes : Planes S M) (zeroSum : ZeroSum S M)
    (p : Port a) (j : Fin 4) (w v : F) : Extendable S M p fun i => if i = j then w else v := by
  obtain rfl | ne := eq_or_ne w v
  · exact Paired.extendable mds (by simp [Paired])
  refine .of_node fun key far => ?_
  choose before after shift using fun q => across_eq_shift S (key q) q
  obtain ⟨y, at_p⟩ := mds.exists_codeword (s := {p}) (by rw [Finset.card_singleton]; omega) fun _ => v
  obtain ⟨z, root, sums⟩ := zeroSum p (w - v) (fun q => codeword M y q + before q) (sub_ne_zero.2 ne)
  have last : ∀ i : Fin 4, ![0, 0, 0, w - v] i + v = if i = 3 then w else v
    | 0 | 1 | 2 => zero_add v
    | 3 => sub_add_cancel w v
  refine ⟨fun i => z (Equiv.swap j 3 i) + y, fun i => ?_, fun q other => planes.extendable mds three_le _ ?_⟩
  · simp only [codeword_add, root, at_p p (Finset.mem_singleton_self p), last, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_right]
  · refine (Equiv.sum_comp (Equiv.swap j 3) fun i => across S (key q) q (codeword M (z i + y) q)).trans ?_
    simp only [shift, codeword_add, add_assoc]
    rw [Finset.sum_add_distrib, sums q other, zero_add]
    exact Paired.sum_eq_zero (.inl ⟨rfl, rfl⟩)

theorem extendable_two_values (mds : IsMDS M) (three_le : 3 ≤ a) (planes : Planes S M) (zeroSum : ZeroSum S M)
    (p : Port a) (f : Fin 4 → Fin 2) (φ : Fin 2 → F) : Extendable S M p fun i => φ (f i) := by
  have patterns : ∀ f : Fin 4 → Fin 2, Paired f ∨ ∃ j w v, ∀ i, f i = if i = j then w else v := by
    unfold Paired
    decide +kernel
  obtain paired | ⟨j, w, v, values⟩ := patterns f
  · exact (paired.map φ).extendable mds
  · simpa only [values, apply_ite φ] using extendable_odd_one_out mds three_le planes zeroSum p j (φ w) (φ v)

/-- Three values are among four with the sum zero. -/
theorem extendable_three_values (mds : IsMDS M) (three_le : 3 ≤ a) (planes : Planes S M) (zeroSum : ZeroSum S M)
    (p : Port a) (f : Fin 4 → Fin 3) (φ : Fin 3 → F) : Extendable S M p fun i => φ (f i) := by
  have sum : ∑ i, (Fin.cons (∑ k, φ k) φ : Fin 4 → F) i = 0 := (Fin.sum_univ_succ _).trans (CharTwo.add_self_eq_zero _)
  exact (planes.extendable mds three_le p sum).comp (fun i => (f i).succ)
    (extendable_two_values mds three_le planes zeroSum)

/-- **Proposition 16.2.** (Planes) and (Zero-sum) imply (Quartets). -/
theorem finite_test : Statements.FiniteTest := by
  intro F _ a S M three_le mds planes zeroSum
  obtain ⟨t, radius⟩ := exists_radius S M
  have three (f : Fin 4 → Fin 3) : Produces S M Paired t f := fun p σ determined => by
    obtain ⟨φ, rfl⟩ := (factorsThrough_iff σ).1 determined
    exact radius _ _ (extendable_three_values mds three_le planes zeroSum p f φ)
  -- By Lemma 10.2(d), one more node reduces four values to three.
  have four : Produces S M Paired (t + 1) fun i : Fin 4 => identityOn {0, 1, 2} i := by
    refine .of_erase (f := fun i => i) mds three_le (by decide) fun u mem => ?_
    refine (three ![0, 1, 2, Fin.ofNat 3 u]).of_determines ?_
    revert u
    decide +kernel
  have all : Produces S M Paired (t + 1) fun i : Fin 4 => i := four.of_determines (by decide +kernel)
  exact ⟨t + 1, fun T p σ => all.extendableAt p σ _ (Nat.lt_succ_self _) T⟩

end RandomWiring

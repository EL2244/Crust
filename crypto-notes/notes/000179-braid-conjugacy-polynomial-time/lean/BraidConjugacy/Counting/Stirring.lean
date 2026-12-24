import BraidConjugacy.Counting.Itinerary
import BraidConjugacy.Loops.Invariance

/-!
# How a generator changes the frequencies

The direction of the image of a point under a generator is determined by the direction of the point, with one exception:
behind one edge, the pivot, the next letter matters too. So the frequencies of the turns of a stirred loop are sums of
frequencies of itineraries of the old loop that have at most one letter.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset

/-- The edge behind which the generator `g` spreads points over several directions. -/
def pivot (g : Letter) : Letter := cond g.2 (g.1 + 1, false) (g.1, true)

/-- The end of the edge `l` from which the way to `A` leaves that edge (`true` for the far end), and the side. -/
def exitFrom (l : Letter) (A : F) : Bool × ℕ :=
  if dir A = side l then (true, dir ((FreeGroup.mk [l])⁻¹ * A)) else (false, dir A)

/-- The direction to which the generator `g` takes the points behind an exit from its pivot. -/
def stirredSide (g : Letter) (e : Bool × ℕ) : ℕ :=
  let k := 2 * g.1
  cond g.2
    (cond e.1 (if e.2 = k + 1 ∨ e.2 = k + 2 then e.2 + 2 else k + 2) (if k < e.2 ∧ e.2 ≤ k + 4 then k + 1 else e.2))
    (cond e.1 (if e.2 = k + 3 ∨ e.2 = k + 4 then e.2 - 2 else k + 3) (if k < e.2 ∧ e.2 ≤ k + 4 then k + 4 else e.2))

theorem dir_stirred (g : Letter) (A : F) : dir (braid [g] • A) = stirredSide g (exitFrom (pivot g) A) := by
  obtain ⟨i, _ | _⟩ := g <;>
    simp only [braid_cons, braid_nil, mul_one, Bool.cond_true, Bool.cond_false, pivot, exitFrom, side_true, side_false]
  · have table := dir_σ_smul i ((σ i)⁻¹ • A)
    rw [smul_inv_smul] at table
    rw [show (FreeGroup.mk [(i, true)] : F) = of i from rfl]
    split <;> simp only [stirredSide, Bool.cond_true, Bool.cond_false] <;> split <;> omega
  · have table := dir_σ_smul i A
    split
    next h =>
      obtain ⟨y, hy, rfl⟩ := (dir_eq_side (l := (i + 1, false))).1 h
      have image : σ i • (FreeGroup.mk [(i + 1, false)] * y) = (of i)⁻¹ * σ i • y := by
        show σ i • ((of (i + 1))⁻¹ * y) = _
        simp [smul_mul', smul_inv', σ_smul_of]
      have := dir_σ_smul i y
      have := dir_of_inv_mul i (σ i • y)
      clear table
      simp only [image, inv_mul_cancel_left, stirredSide, Bool.cond_true, opposite_mk, Bool.not_false, side_true] at hy ⊢
      split <;> omega
    · simp only [stirredSide, Bool.cond_true, Bool.cond_false]
      split <;> omega

/-- The number of threads between two different exits from the edge `l`, given the frequencies `N`. -/
def exitFrequency (N : ℕ → Word → ℕ → ℕ) (l : Letter) (e f : Bool × ℕ) : ℕ :=
  if e.2 = side (cond e.1 (opposite l) l) ∨ f.2 = side (cond f.1 (opposite l) l) then 0
  else if e.1 = f.1 then N e.2 [] f.2 else cond e.1 (N f.2 [l] e.2) (N e.2 [l] f.2)

theorem liftCount_exits (x : F) (l : Letter) {e f : Bool × ℕ} (ne : e ≠ f) :
    (liftCount x fun A B => exitFrom l A = e ∧ exitFrom l B = f) = exitFrequency (frequency x) l e f := by
  have near (A : F) (s : ℕ) : exitFrom l A = (false, s) ↔ dir A = s ∧ s ≠ side l := by unfold exitFrom; grind
  have far (A : F) (s : ℕ) : exitFrom l A = (true, s) ↔ dir ((FreeGroup.mk [l])⁻¹ * A) = s ∧ s ≠ side (opposite l) := by
    have := dir_letter_inv_mul l A
    unfold exitFrom; grind
  obtain ⟨e, s⟩ := e
  obtain ⟨f, t⟩ := f
  unfold exitFrequency
  split
  next h =>
    refine (liftCount_eq_card (R := fun _ => False) fun A B => ?_).trans (by simp)
    cases e <;> cases f <;> simp only [near, far, Bool.cond_true, Bool.cond_false] at h ⊢ <;> tauto
  next h =>
    cases e <;> cases f <;> simp only [near, far, Bool.cond_true, Bool.cond_false, ite_true, ite_false, reduceCtorEq, Ne,
      Prod.mk.injEq, true_and] at h ne ⊢ <;> clear near far
    · exact liftCount_translate 1 fun A B => by simp only [one_mul, follows_nil]; grind
    · exact liftCount_translate 1 fun A B => by
        have := dir_letter_inv_mul l B
        simp only [one_mul, follows_cons, follows_nil]; grind
    · exact liftCount_swap fun A B => by
        have := dir_letter_inv_mul l A
        simp only [follows_cons, follows_nil]; grind
    · exact liftCount_translate (FreeGroup.mk [l])⁻¹ fun A B => by simp only [follows_nil]; grind

/-- The frequency of the turn from the side `a` to the side `b` after the generator `g` has acted. -/
def stirredFrequency (n : ℕ) (N : ℕ → Word → ℕ → ℕ) (g : Letter) (a b : ℕ) : ℕ :=
  ∑ e ∈ ((univ : Finset Bool) ×ˢ sides n) ×ˢ ((univ : Finset Bool) ×ˢ sides n),
    if a ≠ b ∧ stirredSide g e.1 = a ∧ stirredSide g e.2 = b then exitFrequency N (pivot g) e.1 e.2 else 0

/-- **The turns of a stirred loop are counted by the short itineraries of the old one.** -/
theorem frequency_stirred {x : F} {n : ℕ} {g : Letter} (hx : x ∈ Fr 0 n) (hg : g.1 + 1 < n) (a b : ℕ) :
    frequency (braid [g] • x) a [] b = stirredFrequency n (frequency x) g a b := by
  classical
  have mem : braid [g] ∈ Br 0 n := OnStrands.mem (by simpa [OnStrands] using hg)
  let exit (A : F) := exitFrom (pivot g) ((braid [g])⁻¹ • A)
  have side_exit (A : F) : dir A = stirredSide g (exit A) := by rw [← dir_stirred, smul_inv_smul]
  have exit_mem {A : F} (hA : A ∈ Fr 0 n) : exit A ∈ (univ : Finset Bool) ×ˢ sides n := by
    have old := smul_mem_Fr (inv_mem mem) hA
    have letter : FreeGroup.mk [pivot g] ∈ Fr 0 n := mk_mem_Fr <| by
      obtain ⟨i, _ | _⟩ := g <;> simp only [pivot, Bool.cond_true, Bool.cond_false, List.forall_mem_singleton] at hg ⊢ <;> omega
    refine mem_product.2 ⟨mem_univ _, ?_⟩
    simp only [exit, exitFrom]
    split
    exacts [dir_mem_sides (mul_mem (inv_mem letter) old), dir_mem_sides old]
  -- Sort the lifts of the new loop by the exits behind which their ends lay before stirring.
  rw [frequency_eq_card, card_eq_sum_card_fiberwise (f := fun p => (exit p.1, exit p.2))
    (t := ((univ : Finset Bool) ×ˢ sides n) ×ˢ ((univ : Finset Bool) ×ˢ sides n))]
  · refine sum_congr rfl fun ⟨e, f⟩ _ => ?_
    split
    next h =>
      rw [← liftCount_exits x _ (by grind), filter_filter]
      refine (liftCount_eq_card (P := fun A B => exit A = e ∧ exit B = f) fun A B => ?_).symm.trans
        (liftCount_congr ⟨((braid [g])⁻¹ • ·), (braid [g] • ·), smul_inv_smul _, inv_smul_smul _⟩ (fun A B => ?_)
          fun _ _ => Iff.rfl)
      · simp only [follows_nil, side_exit, Prod.mk.injEq]
        clear * - h; grind
      · simp [IsLift, eq_inv_smul_iff, smul_mul']
    next h =>
      simp only [card_eq_zero, filter_eq_empty_iff, mem_filter, mem_through, follows_nil, side_exit, Prod.mk.injEq]
      clear * - h; grind
  · intro p hp
    obtain ⟨lift, ne⟩ := mem_through.1 (mem_filter.1 hp).1
    exact mem_product.2
      ⟨exit_mem (lift.mem_Fr ne (smul_mem_Fr mem hx)), exit_mem (lift.symm.mem_Fr ne.symm (smul_mem_Fr mem hx))⟩

end BraidConjugacy

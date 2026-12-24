import Superquadratic.Resampling
import Superquadratic.Messages.Sampling
/-!
# One more random index rarely shows anything new

Here are the two probabilistic arguments of Lemma 11.5, for indices from any finite set. Many reference indices are drawn,
and then new ones.

* By symmetry, a new index is unlikely to be among two that are picked from the set of all the indices.
* Let a property of pairs of indices be picked from a short list after seeing the reference indices. If all their pairs have
  it, then the pairs with new indices are likely to have it too.
-/
namespace Superquadratic
open Finset
variable {ι : Type} [DecidableEq ι] [Finite ι] [Nonempty ι] {n : ℕ}

/-- **The argument for Lemma 11.5(a).** The new index and the n reference indices are exchangeable. So if c indices are
picked as a function of their set, the new one is picked and differs from the others with probability at most c/(n + 1). -/
theorem pr_new_index_picked {c : ℕ} (pick : Finset ι → Finset ι) (few : ∀ I, (pick I).card ≤ c) :
    ((unif (Fin n → ι)).ex fun ref => (unif ι).pr fun i =>
      i ∉ univ.image ref ∧ i ∈ pick (insert i (univ.image ref))) ≤ c / (n + 1) := by
  rw [pr_last_sample]
  gcongr
  refine Law.ex_le_const _ fun a => Nat.cast_le.2 ((card_le_card_of_injOn a ?_ ?_).trans (few (univ.image a))) <;>
    simp only [coe_filter_univ, insert_image_removeNth]
  · exact fun _ h => h.2
  · refine fun j _ k h same => by_contra fun ne => h.1 ?_
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne
    exact mem_image.2 ⟨j, mem_univ j, same⟩

/-- Every two indices in I, equal or not, have the property P. -/
def AllPairs (P : ι → ι → Prop) (I : Finset ι) : Prop := ∀ j ∈ I, ∀ j' ∈ I, P j j'

variable {Line : Type} [Fintype Line] {ℓ D : ℕ} (short : Fintype.card Line ≤ 2 ^ ℓ) (pos : 0 < D)
include short pos

/-- Let the reference indices in one half define a set W_L for each line L. If the other half misses the set of some line,
then that set is probably sparse, and a new index misses it too. -/
theorem pr_hits_missed_set (half : Finset (Fin n)) (many : D * (ℓ + D) ≤ halfᶜ.card) (W : Line → Finset ι → ι → Prop)
    (L : (Fin n → ι) → Line) :
    ((unif (Fin n → ι)).ex fun ref => (unif ι).pr fun i =>
      W (L ref) (half.image ref) i ∧ ∀ k ∈ halfᶜ, ¬W (L ref) (half.image ref) (ref k)) ≤ 2 / D := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.2 pos
  let Unlucky (L : Line) (ref : Fin n → ι) : Prop :=
    1 / D < (unif ι).pr (W L (half.image ref)) ∧ ∀ k ∈ halfᶜ, ¬W L (half.image ref) (ref k)
  have rare (L) : (unif _).pr (Unlucky L) ≤ Real.exp (-(halfᶜ.card / D)) := by
    refine (ex_piecewise half _).symm.trans_le (Law.ex_le_const _ fun a => ?_)
    have same (x) : half.image (half.piecewise a x) = half.image a := image_congr fun _ h => ite_eq_left h
    show ((unif _).pr fun x => Unlucky L (half.piecewise a x)) ≤ _
    simp only [Unlucky, same]
    by_cases dense : 1 / D < (unif ι).pr (W L (half.image a))
    · calc _ ≤ (unif (Fin n → ι)).pr fun x => ∀ k ∈ halfᶜ, ¬W L (half.image a) (x k) :=
            Law.pr_mono _ fun x h k hk => by simpa only [half.piecewise_eq_of_notMem _ _ (mem_compl.1 hk)] using h.2 k hk
        _ = (1 - (unif ι).pr (W L (half.image a))) ^ halfᶜ.card := by
            rw [unif_fun, Law.pr_pi_forall_mem _ _ fun _ j => ¬W L (half.image a) j, prod_const, Law.pr_not]
        _ ≤ Real.exp (-(1 / D)) ^ halfᶜ.card :=
            pow_le_pow_left₀ (sub_nonneg.2 (Law.pr_le_one _ _)) (by linarith [Real.one_sub_le_exp_neg (1 / D)]) _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    · exact (Law.pr_eq_zero _ fun _ h => dense h.1).trans_le (Real.exp_pos _).le
  have union : ((unif _).pr fun ref => ∃ L, Unlucky L ref) ≤ 1 / D :=
    (Law.pr_exists_le_card_mul_const _ rare).trans <| le_trans (by gcongr; exact_mod_cast short)
      (two_pow_mul_exp_neg_le (ℓ := ℓ) (x := halfᶜ.card / D) pos ((le_div_iff₀' hD).2 (by exact_mod_cast many)))
  refine (Law.ex_le_add_pr _ (c := 1 / D) (bad := fun ref => ∃ L, Unlucky L ref) (by positivity)
    (fun _ => Law.pr_le_one _ _) fun ref lucky => ?_).trans (by linarith [show (2 : ℝ) / D = 1 / D + 1 / D by ring])
  by_cases missed : ∀ k ∈ halfᶜ, ¬W (L ref) (half.image ref) (ref k)
  · exact (Law.pr_mono _ fun _ => And.left).trans (le_of_not_gt fun dense => lucky ⟨_, dense, missed⟩)
  · exact (Law.pr_eq_zero _ fun _ h => missed h.2).trans_le (by positivity)

/-- **The argument for Lemma 11.5(b)**, for one new index, where I' holds those that were added before. A bad pair has at
most one reference index, and so avoids one of the two halves. -/
theorem pr_new_index_spoils (many : D * (ℓ + D) ≤ n) (P : Line → ι → ι → Prop) (L : (Fin (2 * n) → ι) → Line)
    (I' : Finset ι) : ((unif (Fin (2 * n) → ι)).ex fun ref => (unif ι).pr fun i =>
      AllPairs (P (L ref)) (univ.image ref ∪ I') ∧ ¬AllPairs (P (L ref)) (insert i (univ.image ref ∪ I'))) ≤ 4 / D := by
  obtain ⟨half, -, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2 * n)))) (n := n) (by simp; omega)
  let W (L : Line) (I : Finset ι) (j : ι) : Prop := ¬AllPairs (P L) (insert j (I ∪ I'))
  have first := pr_hits_missed_set short pos half (by rw [card_compl, Fintype.card_fin]; omega) W L
  have second := pr_hits_missed_set short pos halfᶜ (by rw [compl_compl]; omega) W L
  refine le_trans ?_ ((add_le_add first second).trans_eq (by ring))
  rw [← Law.ex_add]
  refine Law.ex_mono _ fun ref => Law.pr_le_add _ fun i ⟨old, spoiled⟩ => ?_
  have missed (S : Finset (Fin (2 * n))) (k) : ¬W (L ref) (S.image ref) (ref k) :=
    have sub : insert (ref k) (S.image ref ∪ I') ⊆ univ.image ref ∪ I' :=
      insert_subset (by simp) (union_subset_union (image_subset_image (subset_univ _)) (Subset.refl _))
    not_not.2 fun j hj j' hj' => old j (sub hj) j' (sub hj')
  suffices W (L ref) (half.image ref) i ∨ W (L ref) (halfᶜ.image ref) i from
    this.imp (⟨·, fun k _ => missed _ k⟩) (⟨·, fun k _ => missed _ k⟩)
  refine not_and_or.1 fun ⟨left, right⟩ => spoiled ?_
  have with_new (j) (hj : j ∈ insert i (univ.image ref ∪ I')) : P (L ref) i j ∧ P (L ref) j i := by
    have : j ∈ insert i (half.image ref ∪ I') ∨ j ∈ insert i (halfᶜ.image ref ∪ I') := by
      rw [← union_compl half, image_union] at hj
      simp only [mem_insert, mem_union] at hj ⊢
      tauto
    rcases this with h | h
    · exact ⟨left i (mem_insert_self _ _) j h, left j h i (mem_insert_self _ _)⟩
    · exact ⟨right i (mem_insert_self _ _) j h, right j h i (mem_insert_self _ _)⟩
  intro j hj j' hj'
  rcases mem_insert.1 hj with rfl | old_j
  · exact (with_new j' hj').1
  rcases mem_insert.1 hj' with rfl | old_j'
  · exact (with_new j hj).2
  · exact old j old_j j' old_j'

/-- The same for the new indices of a set J of tables, which are added one at a time. -/
theorem pr_new_indices_spoil (many : D * (ℓ + D) ≤ n) (P : Line → ι → ι → Prop) (L : (Fin (2 * n) → ι) → Line)
    (J : Finset (Fin 7)) : ((unif (Fin (2 * n) → ι)).ex fun ref => (unif (Fin 7 → ι)).pr fun new =>
      AllPairs (P (L ref)) (univ.image ref) ∧ ¬AllPairs (P (L ref)) (univ.image ref ∪ J.image new)) ≤
        J.card * (4 / D) := by
  induction J using Finset.induction_on with
  | empty => simp [Law.pr_false]
  | insert t J ht ih =>
    let Spoils (ref : Fin (2 * n) → ι) (I' : Finset ι) (i : ι) : Prop :=
      AllPairs (P (L ref)) (univ.image ref ∪ I') ∧ ¬AllPairs (P (L ref)) (insert i (univ.image ref ∪ I'))
    have independent (ref) : ((unif (Fin 7 → ι)).pr fun new => Spoils ref (J.image new) (new t)) =
        (unif (Fin 7 → ι)).ex fun new => (unif ι).pr (Spoils ref (J.image new)) := by
      have same (new : Fin 7 → ι) (i) : J.image (Function.update new t i) = J.image new :=
        image_congr fun t' h => Function.update_of_ne (ne_of_mem_of_not_mem h ht) _ _
      rw [unif_fun, Law.pr_pi_update _ t]
      simp only [same, Function.update_self]
    have last : ((unif _).ex fun ref => (unif (Fin 7 → ι)).pr fun new => Spoils ref (J.image new) (new t)) ≤ 4 / D := by
      rw [Law.ex_congr _ independent, Law.ex_comm]
      exact Law.ex_le_const _ fun new => pr_new_index_spoils short pos many P L _
    rw [card_insert_of_notMem ht, Nat.cast_succ, add_one_mul]
    refine le_trans ?_ (add_le_add ih last)
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun ref => Law.pr_le_add _ fun new => ?_
    simp only [image_insert, union_insert, Spoils]
    tauto

end Superquadratic

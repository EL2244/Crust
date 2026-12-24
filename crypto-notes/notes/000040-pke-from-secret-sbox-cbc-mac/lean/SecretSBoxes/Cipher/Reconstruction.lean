import SecretSBoxes.Cipher.TwoSums

/-!
# The changes that cancel determine the function (Lemma 9.7)

Whoever knows the changes that cancel can move the contribution of every word into the first word of its sum. The two first
words that result are a name for the pair of sums. There are only `N ^ 2` names, so the value at a point can be read off any
example with the same name.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Function Fintype

variable {J : Type} {w M : ℕ}

/-! ## Names -/

section
variable (side : J → Bool) (cancel : J → Word w × Word w → Word w)

/-- The first words, after the words in a list have been changed to zero and each change has been cancelled. -/
def absorb (p : Point J w) : List J → Bool → Word w
  | [] => p.1
  | j :: rest => fun s => if side j = s then cancel j (absorb p rest s, p.2 j) else absorb p rest s

variable [Fintype J]

/-- The first words, after all other words have been changed to zero. -/
def nameOf (p : Point J w) : Bool → Word w := absorb side cancel p Finset.univ.toList

/-- The value of an example whose point has the same name. -/
def reconstruct (examples : Fin M → Point J w × Word w) (p : Point J w) : Word w :=
  pick (fun i => nameOf side cancel (examples i).1 = nameOf side cancel p) fun i => (examples i).2

end

namespace TwoSums
variable {side : J → Bool} (F : TwoSums side w)

theorem first_absorb (p : Point J w) (s : Bool) (words : List J) :
    F.first s (absorb side F.cancelling p words s) + (words.map fun j => if side j = s then F.other j 0 else 0).sum =
      F.first s (p.1 s) + (words.map fun j => if side j = s then F.other j (p.2 j) else 0).sum := by
  induction words with
  | nil => rfl
  | cons j rest ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_left_comm (F.first s (p.1 s)), ← ih]
    by_cases own : side j = s
    · simp only [absorb, own, ite_true, cancelling, part, Equiv.apply_symm_apply]
      abel
    · simp only [absorb, own, ite_false, zero_add]

variable [Fintype J]

/-- The name determines the sums. -/
theorem sums_eq_nameOf (p : Point J w) : F.sums p = F.sums (nameOf side F.cancelling p, 0) := funext fun s => by
  have absorbed := F.first_absorb p s Finset.univ.toList
  rw [Finset.sum_map_toList, Finset.sum_map_toList] at absorbed
  exact absorbed.symm

theorem nameOf_uniform : law (nameOf side F.cancelling) = unif (Bool → Word w) := by
  rw [law_prod', ← (unif (J → Word w)).bind_const (unif (Bool → Word w))]
  refine Law.bind_congr _ fun others => law_bijective <| Finite.injective_iff_bijective.1 fun a a' same => funext fun s => ?_
  have sums : F.sums (a, others) = F.sums (a', others) := by
    rw [F.sums_eq_nameOf (a, others), F.sums_eq_nameOf (a', others)]
    exact congrArg (fun a => F.sums (a, 0)) same
  exact (F.first s).injective (add_right_cancel (congrFun sums s))

/-- Among `N ^ 3` examples every name occurs, so the function is reconstructed everywhere. -/
theorem reconstruct_fails_rarely : ((samples F.eval (N w ^ 3)).pr fun examples =>
    ¬∀ p, reconstruct side F.cancelling examples p = F.eval p) ≤ (N w ^ 2 : ℕ) * (1 / 2 ^ N w) := by
  have names : card (Bool → Word w) = N w ^ 2 := by rw [card_fun, card_word, card_bool]
  rw [pr_samples, ← names]
  refine le_trans (Law.pr_mono _ fun points fails => ?_) <| Law.pr_exists_le_card_mul_const _
    (E := fun a (points : Fin (N w ^ 3) → Point J w) => ∀ i, ¬nameOf side F.cancelling (points i) = a) fun a => ?_
  · refine by_contra fun occur => fails fun p => pick_eq (not_forall_not.1 (not_exists.1 occur _)) fun i same => ?_
    show F.outer (F.sums (points i)) = F.outer (F.sums p)
    rw [F.sums_eq_nameOf p, ← same, ← sums_eq_nameOf]
  · rw [pr_unif_forall fun p => ¬nameOf side F.cancelling p = a, Law.pr_not, pr_eq_of_unif F.nameOf_uniform, card_fin]
    exact never_happens_le card_pos (by rw [names, ← pow_succ'])

end TwoSums

/-! ## The circuit

Its exponent must not depend on the number of words, because that number is chosen afterwards. -/

theorem absorb_circuit : ∃ s : ℕ → ℕ, (∀ w (J : Type) [Fintype J] (side : J → Bool) (words : List J),
    HasCirc (fun z : (J → Word w × Word w → Word w) × Point J w => absorb side z.1 z.2 words) (words.length * s w)) ∧
    PolyInN s := by
  obtain ⟨s, lookup, _⟩ : ∃ s : ℕ → ℕ,
      (∀ w, HasCirc (fun z : (Word w × Word w → Word w) × Word w × Word w => z.1 z.2) (s w)) ∧ PolyInN s :=
    ⟨_, fun w => (wires _ IsProj.id.fst).lookup (wires _ IsProj.id.snd), by poly_in_N⟩
  refine ⟨fun w => 2 * s w, fun w J _ side words => ?_, by poly_in_N⟩
  induction words with
  | nil => exact IsProj.id.snd.fst.hasCirc
  | cons j rest ih =>
    have step (i : Bool) : HasCirc (fun z : ((J → Word w × Word w → Word w) × Point J w) × (Bool → Word w) =>
        if side j = i then z.1.1 j (z.2 i, z.1.2.2 j) else z.2 i) (s w) := by
      split_ifs
      · exact (lookup w).comp_proj (f := fun z : ((J → Word w × Word w → Word w) × Point J w) × (Bool → Word w) =>
          (z.1.1 j, z.2 i, z.1.2.2 j)) (by fun_prop)
      · exact ((IsProj.apply i).comp IsProj.id.snd).hasCirc
    exact (ih.share (.pi_const step)).mono (by rw [card_bool, List.length_cons, Nat.succ_mul rest.length])

theorem reconstruct_circuit : ∃ s : ℕ → ℕ, (∀ w (J : Type) [Fintype J] (side : J → Bool), card J ≤ w →
    HasCirc (fun z : (J → Word w × Word w → Word w) × (Fin (N w ^ 3) → Point J w × Word w) × Point J w =>
      reconstruct side z.1 z.2.1 z.2.2) (s w)) ∧ PolyInN s := by
  obtain ⟨s, absorbs, _⟩ := absorb_circuit
  refine ⟨fun w => w * (N w ^ 3 * (w * s w + w * s w + 2 * len (Bool → Word w) + 5) + 1),
    fun w J _ side few => ?_, by poly_in_N⟩
  have names := (absorbs w J side Finset.univ.toList).mono (t := w * s w) (Nat.mul_le_mul_right _ (by simpa using few))
  have entry (i : Fin (N w ^ 3)) :
    IsProj fun z : (J → Word w × Word w → Word w) × (Fin (N w ^ 3) → Point J w × Word w) × Point J w => z.2.1 i := by fun_prop
  have search := pick_circuit (fun i => Decides.eq (names.comp_proj (IsProj.id.fst.prodMk (entry i).fst))
    (names.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.snd))) _ fun i => (entry i).snd
  rwa [card_fin] at search

end SecretSBoxes.Cipher

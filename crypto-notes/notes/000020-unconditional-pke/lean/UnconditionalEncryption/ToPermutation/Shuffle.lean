import UnconditionalEncryption.ToPermutation.Selection

/-!
# Distinct addresses are in a uniform order (Lemma 14.6, Step 3)

Permute the addresses of each selected list, and let every look-up that collides with a selected one follow it. The same
look-ups collide as before, so the same selection is made, and the operation can be undone. Hence it leaves uniform addresses
uniform. The paper says this by conditioning on the classes.
-/

noncomputable section
namespace UnconditionalEncryption.ToPermutation
open Finset Function

variable {Γ Q : Type} (group : Q → Γ) {active : Finset Q} {t v w : ℕ}

/-- The look-ups that collide with `select i` get the address `new i`. -/
def readdress (select : Fin t × Str w → Q) (a : Q → Str v) (new : Fin t × Str w → Str v) : Q → Str v :=
  fun q => extend (location group a ∘ select) new Prod.snd (location group a q)

/-- The position from which the permutations `π` bring an entry to the position `i`. -/
def source (π : Fin t → Equiv.Perm (Str w)) : Equiv.Perm (Fin t × Str w) := (Equiv.prodCongrRight π).symm

/-- The addresses `a`, after `π` has permuted the selected ones. -/
def shuffle (select : Fin t × Str w → Q) (π : Fin t → Equiv.Perm (Str w)) (a : Q → Str v) : Q → Str v :=
  readdress group select a fun i => a (select (source π i))

/-- What the shuffle does to the location of a look-up. -/
def relocate (select : Fin t × Str w → Q) (π : Fin t → Equiv.Perm (Str w)) (a : Q → Str v) : Γ × Str v → Γ × Str v :=
  extend (location group a ∘ select) (fun i => location group a (select (source π i))) id

variable {group} in
theorem relocate_other {select : Fin t × Str w → Q} (π : Fin t → Equiv.Perm (Str w)) {a : Q → Str v} {x : Γ × Str v}
    (other : ¬∃ i, location group a (select i) = x) : relocate group select π a x = x :=
  extend_apply' _ _ _ other

namespace IsSelection
variable {group} {select : Fin t × Str w → Q} {a a' : Q → Str v} (h : IsSelection group active (Collide group a) select)
  (π : Fin t → Equiv.Perm (Str w))
include h

theorem injective : Injective (location group a ∘ select) := h.distinct

theorem relocate_selected (i : Fin t × Str w) :
    relocate group select π a (location group a (select i)) = location group a (select (source π i)) :=
  h.injective.extend_apply _ _ i

theorem relocate_bijective [Finite Γ] : Bijective (relocate group select π a) := by
  refine Finite.surjective_iff_bijective.1 fun x => ?_
  by_cases selected : ∃ i, location group a (select i) = x
  · obtain ⟨i, rfl⟩ := selected
    exact ⟨location group a (select ((source π).symm i)), by rw [h.relocate_selected, Equiv.apply_symm_apply]⟩
  · exact ⟨x, relocate_other π selected⟩

theorem location_shuffle (q : Q) :
    location group (shuffle group select π a) q = relocate group select π a (location group a q) := by
  by_cases selected : ∃ i, location group a (select i) = location group a q
  · obtain ⟨i, collide⟩ := selected
    rw [← collide, h.relocate_selected]
    refine Prod.ext ((congrArg Prod.fst collide).symm.trans (h.group_eq i.1 i.2 _)) ?_
    change shuffle group select π a q = a (select (source π i))
    simp only [shuffle, readdress, ← collide]
    exact h.injective.extend_apply _ _ i
  · rw [relocate_other π selected]
    exact Prod.ext rfl (extend_apply' (f := location group a ∘ select) (fun i => a (select (source π i))) Prod.snd _ selected)

/-- The same look-ups collide after a shuffle. -/
theorem collide_shuffle [Finite Γ] : Collide group (shuffle group select π a) = Collide group a := by
  ext q q'
  rw [Collide, h.location_shuffle, h.location_shuffle]
  exact (h.relocate_bijective π).injective.eq_iff

/-- A shuffle can be undone. -/
theorem eq_of_shuffle_eq (same : Collide group a = Collide group a')
    (eq : shuffle group select π a = shuffle group select π a') : a = a' := by
  have h' : IsSelection group active (Collide group a') select := same ▸ h
  have moved (q : Q) : relocate group select π a (location group a q) = relocate group select π a' (location group a' q) := by
    rw [← h.location_shuffle, ← h'.location_shuffle, eq]
  suffices ∀ q, location group a q = location group a' q from funext fun q => congrArg Prod.snd (this q)
  intro q
  by_cases selected : ∃ i, Collide group a (select i) q
  · obtain ⟨i, collide⟩ := selected
    have collide' : Collide group a' (select i) q := same ▸ collide
    have := moved (select ((source π).symm i))
    rw [h.relocate_selected, h'.relocate_selected, Equiv.apply_symm_apply] at this
    exact (Eq.symm collide).trans (this.trans collide')
  · have selected' : ¬∃ i, Collide group a' (select i) q := same ▸ selected
    exact (relocate_other π selected).symm.trans ((moved q).trans (relocate_other π selected'))

end IsSelection

/-- **Step 3.** To bound the mean of `f` over uniform addresses, it suffices to bound its mean over the shuffles of any
addresses that have a selection. -/
theorem abs_ex_le_of_shuffles [Finite Γ] [Finite Q] {f : (Q → Str v) → ℝ} {ε : ℝ} (nonneg : 0 ≤ ε) (bounded : ∀ a, |f a| ≤ 1)
    (small : ∀ a (select : Fin t × Str w → Q), IsSelection group active (Collide group a) select →
      |(unif (Fin t → Equiv.Perm (Str w))).ex fun π => f (shuffle group select π a)| ≤ ε) :
    |(unif (Q → Str v)).ex f| ≤
      ε + (unif (Q → Str v)).pr fun a => ¬∃ select : Fin t × Str w → Q, IsSelection group active (Collide group a) select := by
  classical
  -- Choose the selection by looking only at which look-ups collide.
  let act (collide : Q → Q → Prop) (π : Fin t → Equiv.Perm (Str w)) (a : Q → Str v) : Q → Str v :=
    if h : ∃ select : Fin t × Str w → Q, IsSelection group active collide select then shuffle group h.choose π a else a
  have keeps (π a) : Collide group (act (Collide group a) π a) = Collide group a := by
    unfold act
    split_ifs with h
    exacts [h.choose_spec.collide_shuffle π, rfl]
  have uniform (π) : (law fun a => act (Collide group a) π a) = unif _ := by
    refine law_bijective (Finite.injective_iff_bijective.1 fun a a' eq => ?_)
    have same : Collide group a = Collide group a' := (keeps π a).symm.trans ((congrArg _ eq).trans (keeps π a'))
    replace eq : act (Collide group a) π a = act (Collide group a) π a' := eq.trans (by rw [same])
    unfold act at eq
    split_ifs at eq with h
    exacts [h.choose_spec.eq_of_shuffle_eq π same eq, eq]
  calc |(unif (Q → Str v)).ex f|
      = |(unif (Q → Str v)).ex fun a => (unif _).ex fun π => f (act (Collide group a) π a)| := by
        rw [Law.ex_comm, Law.ex_congr _ fun π => ex_unif_comp (uniform π) f, Law.ex_const]
    _ ≤ (unif (Q → Str v)).ex fun a => |(unif _).ex fun π => f (act (Collide group a) π a)| := Law.abs_ex_le _ _
    _ ≤ _ := by
        refine Law.ex_le_add_pr _ nonneg (fun a => Law.abs_ex_le_const _ fun _ => bounded _) fun a h => ?_
        rw [not_not] at h
        simpa only [act, dite_eq_left h] using small a _ h.choose_spec

end UnconditionalEncryption.ToPermutation

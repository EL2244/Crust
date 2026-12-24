import RefutingSat.Encryption.LowDegree

/-!
# A mask that all shares but one can evaluate (Lemma 9.2)

We want to hide one high coefficient of a junta with a pseudorandom bit. The seed must not contain the key of this bit,
since that key is correlated with public data. So the key is split into shares, one for each value of `l + 1` variables
of the monomial, and the seed lacks the share that its own point selects. The mask is a polynomial whose value at each
point does not depend on the share that this point selects, and whose leading coefficient is the pseudorandom bit.
-/

noncomputable section
namespace RefutingSat
open Complexity Finset Function
open Classical

variable {D K Key : Type} [Fintype D] [Fintype K] [Fintype Key] {l : ℕ}

/-- One share of a key for each string of `l + 1` bits. -/
abbrev Shares (l : ℕ) (Key : Type) : Type := (Fin (l + 1) → F2) → Key → F2

/-- Change the share `t` so that the shares add up to `key`. -/
def deal (t : Fin (l + 1) → F2) (key : Key → F2) (U : Shares l Key) : Shares l Key :=
  U + Pi.single t (key + ∑ t', U t')

theorem sum_deal (t : Fin (l + 1) → F2) (key : Key → F2) (U : Shares l Key) : ∑ t', deal t key U t' = key := by
  simp only [deal, Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single']
  rw [add_comm, add_add_cancel_right]

/-- It does not matter which share is changed. -/
theorem law_deal (t t' : Fin (l + 1) → F2) (key : Key → F2) : law (deal t key) = law (deal t' key) := by
  have restore (t t') (U : Shares l Key) : deal t key (deal t (∑ i, U i) (deal t' key U)) = deal t' key U := by
    rw [deal, sum_deal, deal, sum_deal, add_comm key, add_add_cancel_right]
  have back (t t') (U : Shares l Key) :
      deal t' (∑ i, deal t (∑ i, U i) (deal t' key U) i) (deal t key (deal t (∑ i, U i) (deal t' key U))) = U := by
    rw [restore, sum_deal, deal, sum_deal, deal, add_comm key, add_add_cancel_right]
  let swap : Shares l Key ≃ Shares l Key := ⟨fun U => deal t (∑ i, U i) (deal t' key U),
    fun U => deal t' (∑ i, U i) (deal t key U), back t t', back t' t⟩
  exact (law_equiv swap _).symm.trans (law_congr (restore t t'))

/-- The term of `exists_sharing` for a junta of the key. -/
def Junta.share (j : Junta K Key) (t : Fin (l + 1) → F2) (U : Shares l Key) : F2 :=
  if many : Fintype.card K < Fintype.card (Fin (l + 1) → F2) then
    (exists_sharing many j.table).choose t fun t' i => U t' (j.reads i)
  else 0

theorem Junta.share_deal (j : Junta K Key) (t : Fin (l + 1) → F2) (key : Key → F2) (U : Shares l Key) :
    j.share t (deal t key U) = j.share t U :=
  dite_congr rfl (fun many => (exists_sharing many j.table).choose_spec.2 t fun t' (ne : t' ≠ t) => by simp [deal, ne])
    fun _ => rfl

theorem Junta.sum_share (many : Fintype.card K < 2 ^ (l + 1)) (j : Junta K Key) (U : Shares l Key) :
    ∑ t, j.share t U = j.eval (∑ t, U t) := by
  have many : Fintype.card K < Fintype.card (Fin (l + 1) → F2) := by simpa using many
  simp only [share, dite_eq_left many, (exists_sharing many j.table).choose_spec.1, eval, Finset.sum_apply]

namespace High
variable (I : High D l)

theorem exists_core : ∃ core : Fin (l + 1) ↪ D, Set.range core ⊆ I.1 :=
  Embedding.exists_of_card_le_finset ((Fintype.card_fin _).trans_le I.2)

/-- The variables of the monomial that select a share. -/
def core : Fin (l + 1) ↪ D := I.exists_core.choose

theorem core_mem (i : Fin (l + 1)) : core I i ∈ I.1 := I.exists_core.choose_spec ⟨i, rfl⟩

/-- The mask for the monomial `I`, as a function of the point `X`. -/
def mask (j : Junta K Key) (U : Shares l Key) (X : D → F2) : F2 :=
  ∑ t, if I.1.filter (X · = 1) = (univ.filter (t · = 1)).image (core I) then j.share t U else 0

/-- The mask does not depend on the share that the point selects. -/
theorem mask_deal (j : Junta K Key) (key : Key → F2) (U : Shares l Key) (X : D → F2) :
    mask I j (deal (X ∘ core I) key U) X = mask I j U X := by
  refine sum_congr rfl fun t _ => ite_congr rfl (fun same => ?_) fun _ => rfl
  have bits : ∀ a b : F2, (a = 1 ↔ b = 1) → a = b := by decide
  obtain rfl : X ∘ core I = t := funext fun i => bits _ _ <| by
    simpa [core_mem] using Finset.ext_iff.1 same (core I i)
  exact j.share_deal ..

/-- The coefficient of `I` is the value of the junta at the key, and all other terms have lower degree. -/
theorem monomCoeff_mask (many : Fintype.card K < 2 ^ (l + 1)) (j : Junta K Key) (U : Shares l Key) (I' : High D l)
    (high : I.1.card ≤ I'.1.card) : monomCoeff (mask I j U) I' = if I = I' then j.eval (∑ t, U t) else 0 := by
  split_ifs with eq
  · subst eq
    unfold monomCoeff mask
    rw [sum_comm, ← j.sum_share many]
    refine sum_congr rfl fun t _ => ?_
    have ones (B) (sub : B ∈ I.1.powerset) : I.1.filter (fun i => (if i ∈ B then 1 else 0 : F2) = 1) = B := by
      ext i
      by_cases mem : i ∈ B <;> simp [mem, mem_powerset.1 sub _]
    rw [sum_congr rfl fun B sub => by rw [ones B sub], sum_ite_eq', ite_eq_left]
    exact mem_powerset.2 (image_subset_iff.2 fun i _ => core_mem I i)
  · obtain ⟨i, mem, outside⟩ := not_subset.1 fun sub : I'.1 ⊆ I.1 =>
      eq (Subtype.ext (eq_of_subset_of_card_le sub high).symm)
    refine monomCoeff_eq_zero mem fun X Y same => ?_
    rw [mask, mask, filter_congr (q := (Y · = 1)) fun i' mem => by rw [same i' fun e => outside (e ▸ mem)]]

end High
end RefutingSat

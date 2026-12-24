import SpnFromLpn.Decoder.Layout

/-!
# The decoder does not show (Steps 7 and 8)

We recover the orders and the coins from the displaced orders, the correction, and all the shares but one. The damaged
intervals come first. They never read the missing share, and only the correction and each other displace them. They give
the target and the syndrome, hence the missing share, and then the other intervals follow from left to right.
-/

namespace SpnFromLpn.Decoder.Layout
open Complexity

variable {Γ ρ : Type} [Group Γ] [Fintype Γ] [Fintype ρ] {τ : (ρ → F2) → Γ} {T Λ n W : ℕ} [NeZero T] (D : Layout τ T Λ n W)
  {E : Sample Γ ρ T Λ (n * W) → F2} {u u' : Fin (T * Λ * (n * W)) → Γ} {c c' : Coins Γ ρ T (n * W)} {I : Fin (T * Λ)}

/-- An interval can be recovered from its displacement and the bits that it reads. -/
theorem recover_interval (seen : displaced τ u (D.allChanges E u c) = displaced τ u' (D.allChanges E u' c'))
    (start : before (D.effect E u c) I = before (D.effect E u' c') I)
    (reads : ∀ i j, (D.guard I i).reads = some j → D.word E u c j = D.word E u' c' j) :
    part u I = part u' I ∧ D.effect E u c I = D.effect E u' c' I := by
  have split (u c o) : displaced τ u (D.allChanges E u c) (place I o) =
      before (D.effect E u c) I * displaced τ (part u I) (D.changesIn E u c I) o := by
    rw [displaced, before_place, mul_assoc]
    simp only [exchanges_place]
    rfl
  have inside : displaced τ (part u I) (D.changesIn E u c I) = displaced τ (part u' I) (D.changesIn E u' c' I) :=
    funext fun o => mul_left_cancel (a := before (D.effect E u c) I) (by rw [← split, seen, split, start])
  rw [changesIn, changes_congr _ reads] at inside
  have same := eq_of_displaced_eq inside
  exact ⟨same, by rw [effect, effect, changesIn, changesIn, changes_congr _ reads, same]⟩

/-- A guard whose instruction avoids the share `k` reads only bits that the other shares determine. Its alarm is among
them, since that depends on nothing but the errors. -/
theorem reads_eq {k : Fin T} (shares : ∀ p, masked k (c.2 p) (D.message E u c p) = masked k (c'.2 p) (D.message E u' c' p))
    (avoids : ∀ j, (D.main I).reads = some j → j.2.1 ≠ k) (i : Fin n) (j : Wire Γ ρ T (n * W))
    (h : (D.guard I i).reads = some j) : D.word E u c j = D.word E u' c' j := by
  obtain ⟨⟨y, y'⟩, alarm⟩ | main := D.reads I i j h
  · have same : D.message E u c j.1 = D.message E u' c' j.1 := by rw [alarm]; rfl
    have coins := shares j.1
    rw [same] at coins
    rw [word, word, same, eq_of_masked_eq coins]
  · rw [word, word, share_eq_of_masked_eq (shares j.1) (avoids j main)]

/-- **Nothing is lost** in passing from the orders and the coins to the displaced orders, the correction and the masks. -/
theorem loses_nothing (hτ : IsCut τ) (few : hammingNorm E < T) :
    ∃ rest : (Fin (T * Λ * (n * W)) → Γ) → Coins Γ ρ T (n * W) → Coins Γ ρ T (n * W), ∀ u u' c c',
      (∀ I, Full (part u I)) → (∀ I, Full (part u' I)) →
      displaced τ u (D.allChanges E u c) = displaced τ u' (D.allChanges E u' c') → rest u c = rest u' c' →
      u = u' ∧ c = c' := by
  have size := ((card_damaged_le fun z => E (.inl z)).trans (hammingNorm_part_le E Sum.inl_injective)).trans_lt few
  obtain ⟨k, first⟩ : ∃ k, Minimal (Clean (damaged fun z => E (.inl z))) k :=
    exists_minimal_of_wellFoundedLT _ (exists_missed size block)
  obtain ⟨unread, avoids⟩ := exists_missed size fun I => (D.main I).reads.elim 0 (·.2.1)
  refine ⟨fun u c => (correction (damaged fun z => E (.inl z)) (D.effect E u c) c.1 k,
    fun p => masked unread (c.2 p) (D.message E u c p)), fun u u' c c' full full' seen rest => ?_⟩
  obtain ⟨corrections, shares⟩ := Prod.mk.inj rest
  have hit (I : Fin (T * Λ)) (hI : I ∈ damaged fun z => E (.inl z)) :
      part u I = part u' I ∧ D.effect E u c I = D.effect E u' c' I := by
    induction I using WellFoundedLT.induction with
    | ind I ih =>
      refine D.recover_interval seen ?_ (D.reads_eq (congrFun shares) fun j hj => by simpa [hj] using avoids I hI)
      exact (D.repaired c hτ few full).before_eq (D.repaired c' hτ few full') first corrections hI
        fun J lt hJ => (ih J lt hJ).2
  have target : c.1 = c'.1 := eq_of_correction_eq first (fun I hI => (hit I hI).2) corrections
  have same : D.message E u c = D.message E u' c' := by
    rw [message, target]
    exact syndrome_congr _ fun I hI => congrArg (label (D.guard I)) (hit I hI).1
  rw [same] at shares
  obtain rfl : c = c' := Prod.ext target (funext fun p => eq_of_masked_eq (congrFun shares p))
  have all (I : Fin (T * Λ)) : part u I = part u' I ∧ D.effect E u c I = D.effect E u' c I := by
    induction I using WellFoundedLT.induction with
    | ind I ih => exact D.recover_interval seen (before_congr fun J lt => (ih J lt).2) fun _ j _ => by rw [word, word, same]
  refine ⟨funext fun j => ?_, rfl⟩
  obtain ⟨I, o, rfl⟩ := exists_place j
  exact congrFun (all I).1 o

end SpnFromLpn.Decoder.Layout

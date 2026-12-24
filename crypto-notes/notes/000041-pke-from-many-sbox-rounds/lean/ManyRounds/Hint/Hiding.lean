import ManyRounds.Hint.Hiding.FreshMasks

/-! # Fresh entries are one-time pads

Fix the whole key except for the entries of round j + 1 that only fresh masks use, or nothing at all. This fixes all the
answers and selected plaintexts (`Hiding.AllowedEntries`), and every ciphertext on record, including the huge pools of the
later stages (`Hiding.UnusedEntries`). The fresh masks are still close to uniform (`Hiding.FreshMasks`), and so they hide
the seeds of the negative questions (`Hiding.Seeds`). -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

open Lists Hiding

variable {D u R : ℕ} {C : Design D u} {L : Lists C R}

/-- We may draw the hash functions again, and the key again from its class. -/
theorem Hiding.ex_outcome (large : Large R D u) (P : ∀ j : Fin R, L.Placement j) (j : Fin R) (φ : L.Outcome → ℝ) :
    (unif L.Outcome).ex φ = (unif L.Outcome).ex fun ω =>
      (unif (Hashes L × {k // Alike P ω.pools j ω.key k})).ex fun p => φ ⟨p.2.1, ω.pools, p.1⟩ := by
  have parts (φ : L.Outcome → ℝ) : (unif L.Outcome).ex φ = (unif (∀ j : Fin R, L.Pools j)).ex fun pools =>
      (unif (C.Key R)).ex fun key => (unif (Hashes L)).ex fun hash => φ ⟨key, pools, hash⟩ := by
    rw [Law.ex_comm, ← law_bijective (Outcome.equiv L).symm.bijective, ← unif_map, Law.ex_map]
    simp only [ex_unif_pair]
    rfl
  rw [parts, parts]
  refine congrArg _ (funext fun pools => ?_)
  rw [← ex_class (alike_equivalence large P pools j)]
  refine congrArg _ (funext fun key => ?_)
  simp only [Law.ex_const, ex_unif_pair]
  exact Law.ex_comm ..

/-- The seeds are hidden within each class that has enough fresh masks. -/
theorem Hiding.hides_in_class (large : Large R D u) (P : ∀ j : Fin R, L.Placement j) (key : C.Key R)
    (pools : ∀ j : Fin R, L.Pools j) (j : Fin R) :
    let Δ := dialogue P
    let ω (p : Hashes L × {k // Alike P pools j key k}) : L.Outcome := ⟨p.2.1, pools, p.1⟩
    Close (if EnoughFresh P key pools j then 1 / seedLength R D u + 1 / seedLength R D u else 1)
      (law fun p => (Δ.data R (ω p), Δ.record j (ω p), Δ.answer j (ω p), Δ.seed j (ω p)))
      (law fun q : _ × (L.Question j → V (seedLength R D u)) =>
        (Δ.data R (ω q.1), Δ.record j (ω q.1), Δ.answer j (ω q.1), Δ.yesSeeds j (ω q.1) q.2)) := by
  intro Δ ω
  by_cases enough : EnoughFresh P key pools j
  case neg => exact (close_one _ _).mono (ite_eq_right enough).ge
  rw [ite_eq_left enough]
  have equiv := alike_equivalence large P pools j
  -- The secret and the record are functions of the hashes and the differences.
  have known {answered prepared : ℕ} (le : answered ≤ prepared) (later : j < prepared) :
      ∃ Φ : Hashes L × (L.Mask j → F2) → L.Fact → F2,
        ∀ p, Φ (p.1, differences 0 (maskBit P (ω p) j)) = view P answered prepared (ω p) := by
    refine ⟨_, FactorsThrough.extend_apply (f := fun p => (p.1, differences 0 (maskBit P (ω p) j)))
      (g := fun p => view P answered prepared (ω p)) ?_ 0⟩
    rintro ⟨hash, k⟩ ⟨hash', k'⟩ h
    obtain ⟨rfl, same⟩ := Prod.mk.inj h
    exact (equiv.trans (equiv.symm k'.2) k.2).view_eq large le later same
  obtain ⟨secret, hsecret⟩ := known le_rfl j.2
  obtain ⟨record, hrecord⟩ := known (Nat.le_succ j) (Nat.lt_succ_self j)
  have split (p : Hashes L × {k // Alike P pools j key k}) : maskBit P (ω p) j = refresh (maskBit P ⟨key, pools, p.1⟩ j)
      fun m : {m // Fresh P key pools j m} => p.1 j m.1 (p.2.1.encrypt ((P j).mask key (pools j) m.1)) := by
    funext m
    by_cases fresh : Fresh P key pools j m
    · rw [refresh, extend_val_apply fresh]
      exact congrArg (fun x => p.1 j m (p.2.1.encrypt x)) (p.2.2.agree.mask ..)
    · rw [refresh, extend_val_apply' fresh]
      exact congrArg (p.1 j m) (p.2.2.encrypt_selected large j (.inl m) fun _ _ h => Sum.inl.inj h ▸ fresh)
  have close := seeds_are_close 0 (fun e : L.Question j => e.Positive key) enough (fresh_masks_are_uniform large)
    (others := fun hash => maskBit P ⟨key, pools, hash⟩ j) split
    fun hash a => (secret (hash, a.1), record (hash, a.1), fun e : L.Question j => bitOf (e.Positive key), a.2)
  have answers (p : Hashes L × {k // Alike P pools j key k}) : Δ.answer j (ω p) = fun e => bitOf (e.Positive key) :=
    funext fun e => congrArg bitOf (propext (p.2.2.agree.positive large e))
  unfold Dialogue.yesSeeds
  simp only [hsecret, hrecord] at close
  simp only [answers, bitOf_eq_one]
  exact close

/-- If there are enough fresh masks, then the seeds of the answers no are hidden. -/
theorem Lists.dialogue_hides (large : Large R D u) (P : ∀ j : Fin R, L.Placement j) {ε : ℝ}
    (floor : 1 / seedLength R D u ≤ ε)
    (fresh : (unif L.Outcome).pr (fun ω => ∃ j, ¬Lists.EnoughFresh P ω.key ω.pools j) ≤ ε) :
    (Lists.dialogue P).Hides (3 * ε) := by
  intro j E
  have nonneg : (0 : ℝ) ≤ 1 / seedLength R D u := by positivity
  rw [pr_law, pr_law, pr_unif_prod, Law.pr, ex_outcome large P j, ex_outcome large P j fun _ => Law.pr _ _]
  refine (Law.abs_ex_sub_le _ (e := fun ω => 2 * ε + if ∃ j, ¬EnoughFresh P ω.key ω.pools j then 1 else 0)
    fun ω => ?_).trans ?_
  · have close := hides_in_class large P ω.key ω.pools j E
    rw [pr_law, pr_law, pr_unif_prod (Ω := L.Question j → V (seedLength R D u))] at close
    refine close.trans ?_
    by_cases enough : EnoughFresh P ω.key ω.pools j
    · rw [ite_eq_left enough]
      split <;> linarith
    · rw [ite_eq_right enough, ite_eq_left ⟨j, enough⟩]
      linarith
  · rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
    linarith

end ManyRounds

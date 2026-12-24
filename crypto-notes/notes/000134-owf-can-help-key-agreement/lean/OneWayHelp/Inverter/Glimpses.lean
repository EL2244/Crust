import OneWayHelp.Inverter.Definition
import OneWayHelp.Inverter.Sizes
import OneWayHelp.Inverter.Tensorization
import Shared.Probability.Part

/-!
# The glimpses

Alice's list, passwords included, is uniform whichever indices are safe. A record's only glimpses of the safe indices
are her row, Bob's column and Bob's positions, and these amount to fewer than `κ⁶ / 4` bits. So a record whose list is
right is right altogether with probability at least `2^(-κ⁶/4)`.
-/

noncomputable section
namespace OneWayHelp.Alice

variable {κ : Param}

/-- The list with the passwords `α`, the codeword `w` and the noise `z`. -/
def listOf (safe : Pair κ → Bool) (α : Index κ → Password κ) (w z : Word κ) (δ : Masks κ) : Listing κ := fun j =>
  if (pairing κ j).2 = safe (pairing κ j).1 then (α j, w (pairing κ j).1) else (α j + δ j, z (pairing κ j).1)

theorem listOf_bijective (safe : Pair κ → Bool) (δ : Masks κ) :
    Function.Bijective fun p : Word κ × Word κ × (Index κ → Password κ) => listOf safe p.2.2 p.1 p.2.1 δ := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun ℓ => (fun i => (ℓ ((pairing κ).symm (i, safe i))).2,
    fun i => (ℓ ((pairing κ).symm (i, !safe i))).2,
    fun j => if (pairing κ j).2 = safe (pairing κ j).1 then (ℓ j).1 else (ℓ j).1 - δ j), fun p => ?_, fun ℓ => ?_⟩
  · refine Prod.ext (by simp [listOf]) (Prod.ext (by simp [listOf]) (funext fun j => ?_))
    by_cases h : (pairing κ j).2 = safe (pairing κ j).1 <;> simp [listOf, h]
  · funext j
    by_cases h : (pairing κ j).2 = safe (pairing κ j).1
    · simp [listOf, ← h]
    · have other : (!safe (pairing κ j).1) = (pairing κ j).2 := (Bool.eq_not.2 h).symm
      simp [listOf, h, other]

/-- **The list is uniform, whichever indices are safe.** -/
theorem pr_listOf (safe : Pair κ → Bool) (δ : Masks κ) (ℓ : Listing κ) :
    ((unif _).ex fun w => (unif _).ex fun z => (unif _).pr fun α => listOf safe α w z δ = ℓ) =
      (unif (Listing κ)).mass ℓ := by
  rw [Law.mass, ← pr_unif_comp (law_bijective (listOf_bijective safe δ))]
  simp only [pr_unif_prod]

/-- The pairs at which a record can tell which index is safe. -/
def glimpsed (row col : Line κ) (T : Positions κ) : Finset (Pair κ) :=
  Finset.univ.image (Sum.elim (fun c => (pairing κ (row, c)).1) <|
    Sum.elim (fun r => (pairing κ (r, col)).1) fun r => (T r).1)

/-- A session that has the same list, the same entry of Bob and the same safe indices at the glimpsed pairs gives the
same answers. -/
theorem answers_eq {D D₀ : SessionData κ} {a : SecretA κ} {b : AddressB κ}
    (safe : ∀ i ∈ glimpsed a.2.1 b.1 (D₀.entryB b).1, D.frame.safe i = D₀.frame.safe i)
    (list : (D.answerA a).2 = (D₀.answerA a).2) (entry : D.entryB b = D₀.entryB b) :
    D.answerA a = D₀.answerA a ∧ D.answerB b = D₀.answerB b := by
  replace safe := fun x => safe _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have table (j : Index κ) (h : D.frame.safe (pairing κ j).1 = D₀.frame.safe (pairing κ j).1) :
      D.frame.table j = D₀.frame.table j := by
    have := congrArg (fun ℓ : Listing κ => (ℓ j).1) list
    simp only [SessionData.answerA, Frame.answerA, Frame.list, Frame.table, Frame.Safe, h] at this ⊢
    split_ifs at this ⊢
    exacts [congrArg some this, rfl]
  refine ⟨Prod.ext (funext fun c => table _ (safe (.inl c))) list,
    Prod.ext (funext fun r => table _ (safe (.inr (.inl r)))) (Prod.ext (funext fun r => ?_) entry)⟩
  have h : D.frame.safe ((D₀.entryB b).1 r).1 = _ := safe (.inr (.inr r))
  have := table (D₀.frame.safeIndex ((D₀.entryB b).1 r).1) (by simpa [Frame.safeIndex] using h)
  simpa [SessionData.answerB, Frame.answerB, Frame.safeIndex, Frame.table, Frame.Safe, entry, h] using this

theorem pr_list (safe : Pair κ → Bool) (a : SecretA κ) (ℓ : Listing κ) :
    ((unif _).ex fun α => (unif (Label κ → Word κ)).ex fun code => (unif (AddressA κ → EntryA κ)).ex fun entry =>
      ind (listOf safe α (code (entry a.1).1) (entry a.1).2 a.2.2 = ℓ)) = (unif (Listing κ)).mass ℓ := by
  have one (α) : ((unif (Label κ → Word κ)).ex fun code => (unif (AddressA κ → EntryA κ)).ex fun entry =>
      ind (listOf safe α (code (entry a.1).1) (entry a.1).2 a.2.2 = ℓ)) =
      (unif _).ex fun w => (unif _).ex fun z => ind (listOf safe α w z a.2.2 = ℓ) := by
    have entry (code : Label κ → Word κ) := ex_unif_comp (law_apply (K := fun _ => EntryA κ) a.1)
      fun x => ind (listOf safe α (code x.1) x.2 a.2.2 = ℓ)
    have word (k : Label κ) := ex_unif_comp (law_apply (K := fun _ => Word κ) k)
      fun w => (unif _).ex fun z => ind (listOf safe α w z a.2.2 = ℓ)
    simp only [entry, ex_unif_pair]
    rw [Law.ex_comm]
    simp only [word, Law.ex_const]
  simp only [one]
  rw [← pr_listOf safe a.2.2, Law.ex_comm]
  exact Law.ex_congr _ fun w => Law.ex_comm ..

theorem glimpses_le (row col : Line κ) (T : Positions κ) :
    (2 : ℝ) ^ (glimpsed row col T).card * Fintype.card (EntryB κ) ≤ 2 ^ (κ.real ^ 6 / 4) := by
  obtain ⟨k, hk, e⟩ := κ.2
  have log : 4 * (11 * k + 3) ≤ 2 ^ k := by
    clear e
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => omega
  have pairs : (glimpsed row col T).card ≤ 2 * κ.val ^ 5 := Finset.card_image_le.trans <| by
    have : 1024 * κ.val ^ 4 ≤ κ.val ^ 5 := κ.pow_succ_ge 4
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have position : Fintype.card (Position κ) ≤ 2 ^ (11 * k) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_mul', ← e]
    exact (Nat.mul_le_mul_right _ (Nat.div_le_self ..)).trans_eq (pow_add ..).symm
  have bits : 2 ^ (glimpsed row col T).card * Fintype.card (EntryB κ) ≤ 2 ^ ((11 * k + 3) * κ.val ^ 5) := by
    rw [Fintype.card_prod, card_str, Fintype.card_fun, Fintype.card_fin]
    calc _ ≤ 2 ^ (2 * κ.val ^ 5) * ((2 ^ (11 * k)) ^ κ.val ^ 5 * 2 ^ κ.val ^ 5) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right two_pos pairs) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left position _))
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have log' : 4 * (11 * (k : ℝ) + 3) ≤ κ.real := by rw [Param.real, e]; exact_mod_cast log
  calc _ ≤ (2 : ℝ) ^ (((11 * k + 3) * κ.val ^ 5 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast bits
    _ ≤ _ := two_rpow_le <| by
      push_cast
      rw [← Param.real]
      linarith [mul_le_mul_of_nonneg_right log' (pow_pos κ.real_pos 5).le]

/-- A record that some session shows is shown by a random session almost as often as its list is. -/
theorem mass_list_le {c : Record κ} {D₀ : SessionData κ} (shown : c ∈ D₀.records) {a : SecretA κ} {x : AnswerA κ}
    (ha : c.1 = some (a, x)) :
    (unif (Listing κ)).mass x.2 ≤ 2 ^ (κ.real ^ 6 / 4) * (unif (SessionData κ)).pr fun D => c ∈ D.records := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ b' y, c.2 = some (b', y) → b' = b :=
    ⟨(c.2.map Prod.fst).getD default, fun _ _ h => by simp [h]⟩
  let S := glimpsed a.2.1 b.1 (D₀.entryB b).1
  have enough (D : SessionData κ) : ind (∀ i ∈ S, D.frame.safe i = D₀.frame.safe i) *
      (ind (listOf D.frame.safe D.frame.passwords (D.frame.code (D.entryA a.1).1) (D.entryA a.1).2 a.2.2 = x.2) *
        ind (D.entryB b = D₀.entryB b)) ≤ ind (c ∈ D.records) := by
    rw [← ind_and, ← ind_and]
    refine ind_mono fun ⟨safe, list, entry⟩ => ?_
    obtain ⟨hA, hB⟩ := answers_eq safe (list.trans (congrArg Prod.snd (shown.1 a x ha))) entry
    refine ⟨fun a' x' h => ?_, fun b' y h => ?_⟩
    · rw [shown.1 a' x' h, ← (Prod.mk.inj (Option.some.inj (ha.symm.trans h))).1, hA]
    · rw [shown.2 b' y h, hb b' y h, hB]
  have entry : ((unif (AddressB κ → EntryB κ)).ex fun e => ind (e b = D₀.entryB b)) = 1 / Fintype.card (EntryB κ) :=
    pr_eq_of_unif (law_apply (K := fun _ => EntryB κ) b) _
  have safe : ((unif (Pair κ → Bool)).ex fun s => ind (∀ i ∈ S, s i = D₀.frame.safe i)) = 1 / 2 ^ S.card := by
    rw [ex_ind, unif_pi, Law.pr_pi_forall_mem _ S fun i s => s = D₀.frame.safe i]
    simp [pr_unif_eq]
  have h := Law.ex_mono (unif _) enough
  rw [ex_ind _ fun D : SessionData κ => c ∈ D.records, SessionData.ex_unif, Frame.ex_unif] at h
  simp only [Law.ex_const_mul, Law.ex_mul_const, entry, pr_list, safe] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul (glimpses_le a.2.1 b.1 (D₀.entryB b).1) h
    (mul_nonneg (by positivity) (mul_nonneg (Law.mass_nonneg ..) (by positivity))) (by positivity))
  have : (Fintype.card (EntryB κ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [S]
  field_simp

end OneWayHelp.Alice

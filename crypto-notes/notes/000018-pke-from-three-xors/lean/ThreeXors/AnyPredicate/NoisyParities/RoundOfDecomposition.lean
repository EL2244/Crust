import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.AnyPredicate.NoisyParities.SecurityOfOneRound

/-! # One round: a longer address for the same referee

Decomposing a lookup matrix leaves the referee with one product for each value of the digest, which is still too many.
So we replace the referee's functions by the entries of an inner table, at an address that contains the digest. If the
inner table is in two parts, then so is the result, and its referee has only as many products as the inner one
(`roundSt`).

This belongs to step 4 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-- Give each value of the blocks its own row of the lookup matrix, and decompose every product of lookups. At the
address of each digest, add the referee's function, which cancels it, and the inner table, which takes its place. -/
theorem roundSt : RoundLengthensAddress := by
  intro N N' b K κ ρ q f lam T m A Bq P La₁ La₂ z s s₁ γ M B ε ε₁ hK hb hf ⟨Ln, _, Z, _, ζ, Ew, cN, cZ, hζ⟩ hN hLa hB hs
    ⟨W, _, _, _, Y, _, _, ptr, Tt, S, cp, cT, prf, near⟩
    ⟨Pl, _, ⟨l₀⟩, W₂, _, _, Sec, _, _, J₁, _, J₂, _, F', h', E', W', cPl, c₁, c₂, prf', bh, near'⟩
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- Pad the blocks, and tag each pointer with its number, so that all K lookups are into one table.
  obtain ⟨pad, cut, hcut⟩ := exists_block_padding hf
  obtain ⟨tag⟩ : Nonempty (Fin K × V b ↪ V lam) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact (Nat.mul_le_mul_right _ hK).trans (by rw [← pow_add]; exact pow (by omega)))
  -- An address of the inner table encodes a copy, a term of the referee and a digest.
  obtain ⟨enc⟩ : Nonempty ((Fin (2 ^ q) × Fin (2 ^ A)) × Z ↪ V N') := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    refine (Nat.mul_le_mul_left _ cZ).trans ?_
    rw [← pow_add, ← pow_add]; exact pow (by omega))
  -- Decompose each product of lookups over the new players `Ln`, into the referee's functions `Ws` and the factors
  -- `hs'`.
  choose Ws hs' hbl hid using fun (ys : (Ln ⊕ Pl → V f) → Y) (y' : Pl → V f) (i : Fin (2 ^ q)) (t : Fin (2 ^ ρ)) =>
    hζ (fun v => ∏ a, v a) fun p zz =>
      Function.extend tag (fun e => S (ys (Sum.elim (fun l => cut (zz l)) y')) i t e.1 e.2) 0 p
  -- A term of the referee has the coefficient `wt` and the inner address `ad`. The table `V0` holds its function there.
  let tg (v : Fin K → V b) : Fin K → V lam := fun a => tag (a, v a)
  let wt (i : Fin (2 ^ q) × Fin (2 ^ A)) (v : Fin K → V b) (yn : Ln → V f) : F2 := Ew i.2 (tg v) fun l => pad (yn l)
  let ad (i : Fin (2 ^ q) × Fin (2 ^ A)) (v : Fin K → V b) (yn : Ln → V f) : V N' :=
    enc (i, ζ (tg v) fun l => pad (yn l))
  let V0 (ys : (Ln ⊕ Pl → V f) → Y) (x : V N') (yo : Pl → V f) (yn : Ln → V f) : F2 :=
    Function.extend enc (fun e => ∑ t, Ws ys yo e.1.1 t e.1.2 e.2 fun l => pad (yn l)) 0 x
  -- The players are the new and the old ones. A secret has a row of the lookup matrix for each value of all the blocks,
  -- and a row of the inner table for each value of the new blocks.
  refine ⟨Ln ⊕ Pl, inferInstance, ⟨.inr l₀⟩, W × W₂, inferInstance, inferInstance,
    ((Ln ⊕ Pl → V f) → Y) × ((Ln → V f) → Sec), inferInstance, inferInstance,
    (Fin (2 ^ q) × Fin (2 ^ ρ) × Fin (2 ^ Bq)) ⊕ ((Fin (2 ^ q) × Fin (2 ^ A)) × J₁), inferInstance, J₂, inferInstance,
    -- The table.
    fun w σ x y => Tt w.1 (σ.1 y) x + ∑ i, wt i (ptr w.1 i.1 x) (fun l => y (.inl l)) *
      (V0 σ.1 (ad i (ptr w.1 i.1 x) fun l => y (.inl l)) (fun l => y (.inr l)) (fun l => y (.inl l)) +
        F' w.2 (σ.2 fun l => y (.inl l)) (ad i (ptr w.1 i.1 x) fun l => y (.inl l)) fun l => y (.inr l)),
    -- The players' products: those of the decomposition, and those of the inner table times their coefficients.
    fun w σ j l x y => Sum.elim
      (fun j => Sum.elim
         (fun l => hs' σ.1 (fun l => y (.inr l)) j.1 j.2.1 j.2.2 l (tg (ptr w.1 j.1 x)) fun l => pad (y (.inl l)))
         (fun _ => 1) l)
      (fun j => Sum.elim (fun _ => 1) (fun l => (if l = l₀ then wt j.1 (ptr w.1 j.1.1 x) (fun l => y (.inl l)) else 1) *
        h' w.2 (σ.2 fun l => y (.inl l)) j.2 l (ad j.1 (ptr w.1 j.1.1 x) fun l => y (.inl l)) fun l => y (.inr l)) l) j,
    -- The two factors of each of the referee's products.
    fun w j x y => ∑ i, wt i (ptr w.1 i.1 x) (fun l => y (.inl l)) *
      E' w.2 j (ad i (ptr w.1 i.1 x) fun l => y (.inl l)) fun l => y (.inr l),
    fun w σ j y => W' w.2 (σ.2 fun l => y (.inl l)) j fun l => y (.inr l),
    ?_, ?_, c₂, fun O _ cO => ?_, ?_, fun w x y => ?_⟩
  -- The numbers of players and of their products.
  · rw [Fintype.card_sum, cN]; omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a := Nat.mul_le_mul_left (2 ^ q * 2 ^ A) c₁
    have a' := Nat.mul_le_mul_left (2 ^ q) (pow (show ρ + Bq ≤ A + La₁ by omega))
    rw [pow_add, pow_add, ← mul_assoc (2 ^ q) (2 ^ A)] at a'
    rw [show 2 ^ (La₁ + q + A + 1) = 2 ^ q * 2 ^ A * 2 ^ La₁ * 2 by ring]
    omega
  -- Security. Count the rows, entries and terms, and compute each term from the pointers by its truth table.
  · have inn := prf' ((Ln → V f) × O) (by
      rw [Fintype.card_prod, add_comm M, pow_add]
      refine Nat.mul_le_mul (le_of_eq ?_) cO
      simp only [Fintype.card_fun, cN, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, mul_comm])
    have cR : Fintype.card ((Ln ⊕ Pl → V f) × O) ≤ 2 ^ ((T + P) * f + M) := by
      rw [Fintype.card_prod, pow_add]
      refine Nat.mul_le_mul ?_ cO
      simp only [Fintype.card_fun, Fintype.card_sum, cN, Fintype.card_fin, ZMod.card]
      rw [← pow_mul]
      exact pow (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    have cP : Fintype.card (V N × (Ln ⊕ Pl → V f) × O) ≤ 2 ^ (N + ((T + P) * f + M)) := by
      rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul (by simp) cR
    have cI : Fintype.card (Fin (2 ^ q) × Fin (2 ^ A)) = 2 ^ (q + A) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add]
    have Kb : K * b ≤ K * lam := Nat.mul_le_mul_left _ (by omega)
    have tab (g : (Fin K → V b) → F2) : HasCirc g (2 ^ (K * lam) * 2 ^ B) := (HasCirc.table g).mono (by
      have := Nat.lt_two_pow_self (n := B)
      refine Nat.mul_le_mul ?_ ?_
      · simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rw [← pow_mul, mul_comm]; exact pow Kb
      · simp only [len_fun, len_F2, Fintype.card_fin, mul_one]
        omega)
    -- The reductions are then small enough for `roundOutput_pseudorandom`.
    have sec := roundOutput_pseudorandom (Rw := (Ln ⊕ Pl → V f) × O) (I' := Fin (2 ^ A)) (s := s) cp cT prf tab
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (fun i v r => wt i v fun l => r.1 (.inl l))
      (fun i v r => (ad i v fun l => r.1 (.inl l), fun l => r.1 (.inr l), fun l => r.1 (.inl l), r.2))
      (fun ys p => V0 (fun y => ys (y, p.2.2.2)) p.1 p.2.1 p.2.2.1) inn
      (round_reduction_size_le (B := B) (by omega) (pow (by omega)) (cR.trans (pow (by omega)))
          (cP.trans (pow (by omega))) (by
        rw [cI]
        exact (Nat.mul_le_mul_right _ cP).trans (by rw [← pow_add]; exact pow (by omega))) (by
        rw [cI, ← mul_assoc, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cP)).trans ?_)
        rw [← pow_add, ← pow_add]; exact pow (by omega)) hs)
    -- It remains to regroup the secrets.
    have lk := law_bijective (⟨fun ω => ((ω.1.1, fun r => (ω.2 r.2).1 r.1), ω.1.2, fun r => (ω.2 r.2).2 r.1),
      fun ξ => ((ξ.1.1, ξ.2.1), fun o => (fun y => ξ.1.2 (y, o), fun y => ξ.2.2 (y, o))), fun _ => rfl, fun _ => rfl⟩ :
      (W × W₂) × (O → ((Ln ⊕ Pl → V f) → Y) × ((Ln → V f) → Sec)) ≃
        (W × ((Ln ⊕ Pl → V f) × O → Y)) × W₂ × ((Ln → V f) × O → Sec)).bijective
    have cR' : (Fintype.card ((Ln ⊕ Pl → V f) × O) : ℝ) ≤ 2 ^ B := by exact_mod_cast cR.trans (pow (by omega))
    exact (sec.comp_key lk).mono le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right cR' (Indist.nonneg prf)))
  -- Each factor ignores the block of its player.
  · rintro w σ (j | j) (l | l) x y y' e
    · have e₁ : (fun l => y (.inr l)) = fun l => y' (.inr l) := funext fun l' => e _ (by simp)
      show hs' σ.1 (fun l => y (.inr l)) j.1 j.2.1 j.2.2 l _ _ = hs' σ.1 (fun l => y' (.inr l)) j.1 j.2.1 j.2.2 l _ _
      rw [e₁]
      exact hbl _ _ _ _ _ _ _ _ _ fun l' ne => congrArg pad (e _ fun h => ne (Sum.inl.inj h))
    · rfl
    · rfl
    · have e₁ : (fun l => y (.inl l)) = fun l => y' (.inl l) := funext fun l' => e _ (by simp)
      simp only [Sum.elim_inr]
      rw [e₁]
      exact congrArg _ (bh _ _ _ _ _ _ _ fun l' ne => e _ fun h => ne (Sum.inr.inj h))
  -- Errors. It is likely that the entry of the lookup matrix and all the inner entries that it needs are right.
  · have er := ra_err (I := Fin (2 ^ q) × Fin (2 ^ A)) y (fun l => y (.inl l)) (near w.1 x)
      fun i => near' w.2 (ad i (ptr w.1 i.1 x) fun l => y (.inl l)) fun l => y (.inr l)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at er
    refine le_trans (Law.pr_mono _ fun σ ne => ?_) (er.trans round_errors_le)
    by_contra no
    obtain ⟨n₁, n₂⟩ := not_or.1 no
    have n₁ := not_not.1 n₁
    have n₂ (i) := not_not.1 (not_exists.1 n₂ i)
    refine ne ?_
    -- In that case the referee's functions cancel, and the two parts are left.
    have yy : (Sum.elim (fun l => cut (pad (y (.inl l)))) fun l => y (.inr l)) = y := funext fun l => by
      cases l
      · exact hcut _
      · rfl
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      prod_const_one, mul_one, one_mul, prod_absorb_coefficient]
    refine round_entry_in_two_parts (e := fun i k => wt (i, k) (ptr w.1 i x) fun l => y (.inl l))
      (v := fun i k => V0 σ.1 (ad (i, k) (ptr w.1 i x) fun l => y (.inl l)) (fun l => y (.inr l)) fun l => y (.inl l))
      (w := fun i t k =>
        Ws σ.1 (fun l => y (.inr l)) i t k (ζ (tg (ptr w.1 i x)) fun l => pad (y (.inl l))) fun l => pad (y (.inl l)))
      (n₁.trans (sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_))
      (fun i k => enc.injective.extend_apply _ _ _) fun i k => n₂ (i, k)
    refine Eq.trans (prod_congr rfl fun a _ => ?_)
      (hid σ.1 (fun l => y (.inr l)) i t (tg (ptr w.1 i x)) fun l => pad (y (.inl l)))
    refine Eq.trans ?_ (tag.injective.extend_apply _ _ (a, ptr w.1 i x a)).symm
    simp only [yy]

end NoisyParity

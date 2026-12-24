import ConstantNoise.Simulation.FreshBlocks

/-! # The bad events in which a block of a chain is guessed or repeated

Each is bounded by the lemma on fresh blocks: we name the tries, say when one is lucky, and count them. -/

noncomputable section
namespace ConstantNoise
variable {U c B Q qD : ℕ} {μ : Law Hash} {A : Attacker U} (random : IsRandom μ B) (asks : A.QueriesAtMost Q qD)
  (x : Fin U → SecretSets)
include random asks

/-- (h) An early query guesses a link of 256 bits. -/
theorem early_is_rare : eventChance (c := c) A μ x (fun W => Early W.H) ≤ Q / 2 ^ 256 := eventChance_le fun W _ => by
  let J := {a : Chain × Fin (2 ^ 21) × Str 256 // a.2.1.val + 1 < chainLength a.1.2}
  have link (l : Str 256) : reread (reread l : Str 1088) = l := reread_reread (by simp) l
  refine (random.fresh_block A W (J := J) (·.1.1) (·.1.2.1) (fun a => Nat.lt_of_succ_lt a.2)
    (tried := fun a _ _ q => q.chainInput = some (a.1.1.input (a.1.2.1 + 1) (reread a.1.2.2)))
    (lucky := fun a H => reread (chainBlock H a.1.1.1 a.1.1.2 (a.1.2.1 + 1)) = a.1.2.2)
    (p := fun _ => 1 / 2 ^ 256) (count := Fintype.card Unit * Q) (fun _ => by positivity) ?shape (fun _ _ _ => rfl)
    (fun a H => ?rare) fun H history mem s tried => ?few).trans (by simp [Law.ex_const, div_eq_mul_inv])
  case shape =>
    rintro H history ⟨ch, j, lt, early⟩
    have := chainLength_le ch.2
    refine ⟨⟨(ch, ⟨j, by omega⟩, reread (chainBlock H ch.1 ch.2 (j + 1))), lt⟩, ?_, rfl⟩
    simp only [Chain.input, link]
    exact early
  case rare =>
    simp only [chainBlock_withBlock H _ (Nat.lt_of_succ_lt a.2)]
    rw [pr_unif_comp (law_reread (α := Str 1088) (β := Str 256) (by simp)) (· = a.1.2.2), pr_string_eq]
  case few =>
    refine (asks.hashes _).card_le mem (fun a q => q.chainInput = some (a.1.1.input (a.1.2.1 + 1) (reread a.1.2.2)))
      (fun _ => ()) (fun a ha => ?_) fun a _ b _ q ha hb _ => ?_
    · obtain ⟨q, mem, _, form⟩ := (tried a ha).mem
      exact ⟨q, mem, isHash_of_chainInput form, form⟩
    · have e := Option.some.inj (ha.symm.trans hb)
      obtain ⟨chain, step⟩ := Chain.input_inj a.2 b.2 e
      have links := congrArg (·.2.2) e
      simp only [Chain.input, link] at links
      exact Subtype.ext (Prod.ext chain (Prod.ext (Fin.ext (by omega)) links))

/-- (e) A decapsulation query guesses 384 bits, for each of 2^130 messages and each of the nine chains. -/
theorem forged_is_rare : eventChance (c := c) A μ x World.Forged ≤ qD / 2 ^ 250 := eventChance_le fun W _ => by
  let J := (Fin U × Ciphertext × Str 256) × Message × Fin 9
  let ξ (a : J) := messageInput a.1.2.2 a.1.2.1.1 a.2.1
  refine (random.fresh_block A W (J := J) (fun a => (ξ a, a.2.2)) (fun a => lastStep a.2.2) (fun a => lastStep_lt _)
    (tried := fun a H _ q => q = .decaps a.1.1 a.1.2.1 ∧ a.1.2.2 = (W.withOracle H).setup.hash a.1.1)
    (lucky := fun a H => tag H (ξ a) = a.1.2.1.2.1 ∧ (slowParts H (ξ a)).1 = a.1.2.1.2.2.1)
    (p := fun _ => 1 / 2 ^ 384) (count := Fintype.card (Message × Fin 9) * qD) (fun _ => by positivity) ?shape
    (fun _ _ _ => by simp only [W.withBlock_eq]) (fun a H => ?rare) fun H history mem s tried => ?few).trans ?total
  case shape =>
    rintro H history ⟨ν, ct, m, i, ⟨earlier, q, suffix, fresh, e⟩, lucky⟩
    exact ⟨((ν, ct, (W.withOracle H).h ν), m, i), ⟨earlier, q, suffix, fresh, e, rfl⟩, lucky⟩
  case rare =>
    generalize a.2.2 = i
    induction i using Fin.lastCases with
    | last =>
      refine (Law.pr_mono _ fun _ => And.left).trans ?_
      exact ((pr_unif_comp (law_tag_withBlock H (ξ a)) (· = _)).trans (pr_string_eq _)).le
    | cast i =>
      refine (Law.pr_mono _ fun _ => And.right).trans ?_
      exact ((pr_unif_comp (law_slow_withBlock H (ξ a) i) (·.1 = _)).trans ((pr_unif_fst (· = _)).trans (pr_string_eq _))).le
  case few =>
    refine (asks.decaps _).card_le mem (fun a q => q = .decaps a.1.1 a.1.2.1 ∧ a.1.2.2 = (W.withOracle H).setup.hash a.1.1)
      (·.2) (fun a ha => ?_) fun a _ b _ q ha hb label => ?_
    · obtain ⟨q, mem, _, form⟩ := (tried a ha).mem
      exact ⟨q, mem, ⟨_, _, form.1⟩, form⟩
    · obtain ⟨key, ct⟩ := Query.decaps.inj (ha.1.symm.trans hb.1)
      exact Prod.ext (Prod.ext (Fin.ext key) (Prod.ext ct (by rw [ha.2, hb.2, Fin.ext key]))) label
  case total =>
    rw [Fintype.card_prod, card_messages, Fintype.card_fin, Law.ex_const]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) qD]

/-- (f) A new tag has 384 bits, and there are fewer than 2^131 values to avoid. -/
theorem tagCollision_is_rare (hN : U * c ≤ 2 ^ 64) : eventChance (c := c) A μ x World.TagCollision ≤ Q / 2 ^ 253 :=
    eventChance_le fun W _ => by
  let J := Str 256 × Salt × Message
  let ch (a : J) : Chain := (messageInput a.1 a.2.1 a.2.2, 8)
  refine (random.fresh_block A W ch (fun _ => lastStep 8) (fun a => lastStep_lt _)
    (tried := fun a H _ => IsStep H (ch a) (lastStep 8)) (lucky := fun a H => (W.withOracle H).SharesTag a.1 a.2.1 a.2.2)
    (p := fun _ => 1 / 2 ^ 253) (count := Fintype.card Unit * Q) (fun _ => by positivity) ?shape
    (fun a H v => ?same) (fun a H => ?rare) fun H history mem s tried => ?few).trans (by simp [Law.ex_const, div_eq_mul_inv])
  case shape =>
    rintro H history ⟨h, salt, m, asked, lucky⟩
    obtain ⟨earlier, q, suffix, fresh, asked⟩ := happens_first (P := Asked H _ _) (by simp [Asked]) asked
    exact ⟨(h, salt, m), ⟨earlier, q, suffix, fresh, asked.latest fresh⟩, lucky⟩
  case same =>
    unfold IsStep
    rw [stepInput_withBlock H v (lastStep_lt _) (lastStep_lt _).le fun _ => le_rfl]
  case rare =>
    have one (τ) : ((unif _).pr fun v => tag (H.withBlock (ch a) (lastStep 8) v) (ch a).1 = τ) ≤ 1 / 2 ^ 384 :=
      ((pr_unif_comp (law_tag_withBlock H _) (· = τ)).trans (pr_string_eq _)).le
    refine (Law.pr_or_le _ _ _).trans ((add_le_add (Law.pr_exists_le_card_mul_const _ fun t => one (W.header t).τ)
      (Law.pr_exists_le_card_mul_const _ fun m => (Law.pr_mono _ fun v h => ?_).trans
        (one (tag H (messageInput a.1 a.2.1 m))))).trans ?_)
    · refine h.2.trans ?_
      rw [tag, chainEnd_withBlock, ite_eq_right fun e => h.1 (messageInput_inj.1 e.1).2.2, tag]
    · have : (U * c : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
      rw [card_messages, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith
  case few =>
    refine (asks.hashes _).card_le mem (fun a => IsStep H (ch a) (lastStep 8)) (fun _ => ()) (fun a ha => ?_)
      fun a _ b _ q ha hb _ => ?_
    · obtain ⟨q, mem, _, form⟩ := (tried a ha).mem
      exact ⟨q, mem, isHash_of_chainInput form, form⟩
    · obtain ⟨h, salt, m⟩ := messageInput_inj.1 (Prod.mk.inj (ha.unique hb (lastStep_lt _) (lastStep_lt _)).1).1
      exact Prod.ext h (Prod.ext salt m)

end ConstantNoise

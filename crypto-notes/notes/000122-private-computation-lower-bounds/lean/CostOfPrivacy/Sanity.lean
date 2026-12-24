import CostOfPrivacy.Main

/-!
# The definitions mean what they should

The statements that end in `Suffice` show that each model has protocols. Here we test the models from the other side,
on the AND of two bits, whose cost is known: it needs an OT or a triple, and one is enough. We also restate "almost
all" by counting, give AND a protocol in the two forms of output that `OTsSuffice` leaves out, count the three bits of
the usual three-party protocol for XOR, and show that protocols which give the inputs away, or signal by silence,
are refused.
-/

noncomputable section

namespace CostOfPrivacy

open Filter Finset Protocol

variable {k n : ℕ} {R M : Type}

/-! ## Almost all -/

theorem fraction_eq_card (P : Fn k n → Prop) : fraction P = Nat.card {f // P f} / 2 ^ 2 ^ (k * n) := by
  classical
  rw [fraction, pr_unif, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fun, card_inputs, ZMod.card,
    ← pow_mul']
  norm_cast

theorem almostAll_iff {P : ∀ k n, Fn k n → Prop} :
    AlmostAll P ↔ ∀ η > 0, ∃ s, ∀ k n, s ≤ k * n → fraction (¬P k n ·) < η := by
  refine Metric.tendsto_nhds.trans (forall₂_congr fun η _ => ?_)
  have nonneg (k n) : 0 ≤ fraction (¬P k n ·) := Law.pr_nonneg _ _
  simp only [eventually_comap, eventually_atTop, Prod.forall, dist_zero_right, Real.norm_of_nonneg (nonneg _ _)]
  exact exists_congr fun s => ⟨fun h k n le => h _ le k n rfl, fun h _ le k n e => h k n (e ▸ le)⟩

/-- A premise `k₀ ≤ k` does not empty a statement about almost all functions. -/
theorem not_almostAll_false (k₀ : ℕ) : ¬AlmostAll fun k _ _ => k₀ ≤ k → False := fun h => by
  obtain ⟨s, few⟩ := almostAll_iff.1 h 1 one_pos
  have := few (k₀ + s) 1 (by omega)
  simp [fraction] at this

theorem not_almostAll_two_false : ¬AlmostAll₂ fun _ _ => False := fun h => by
  simpa [AlmostAll₂, fraction] using h

/-! ## The AND of two bits costs one OT -/

/-- The AND of Alice's bit and Bob's. -/
def bitAnd : Fn 2 1 := fun x => x 0 0 * x 1 0

/-- **With nothing from the dealer, AND cannot be computed in any of the three forms.** Alice cannot tell `(0, 0)`
from `(0, 1)`, nor Bob `(0, 0)` from `(1, 0)`. Cut and paste makes the same outputs possible on `(1, 1)`. -/
theorem and_needs_a_dealer [Subsingleton R] (D : Correlation 2 R) : ¬TwoPartyComputable D bitAnd := fun h => by
  obtain ⟨M, π, correct, privacy⟩ := TwoParties.exists_computesSum h
  obtain ⟨e, he⟩ := (π.run D ![0, 0]).support_nonempty
  have twin (j x) (input : (![0, 0] : Inputs 2 1) j = x j) (zero : bitAnd x = 0) :
      ∃ e' ∈ (π.run D x).support, π.view e' j = π.view e j := by
    have same := privacy j ![0, 0] x (by simpa using input) (by simpa [bitAnd] using zero.symm)
    have seen : (fun i => π.view e i.1) ∈ (π.viewOf D {j} ![0, 0]).support := Law.mem_support_map.2 ⟨e, he, rfl⟩
    obtain ⟨e', he', views⟩ := Law.mem_support_map.1 (same ▸ seen)
    exact ⟨e', he', congrFun views ⟨j, mem_singleton_self j⟩⟩
  obtain ⟨b, hb, alice⟩ := twin 0 ![0, 1] rfl (by decide)
  obtain ⟨a, ha, bob⟩ := twin 1 ![1, 0] rfl (by decide)
  have talk : π.channel a 0 1 = π.channel b 0 1 :=
    ((view_eq_iff.1 bob).2 0 (by decide)).trans (channel_eq_comm ((view_eq_iff.1 alice).2 1 (by decide))).symm
  have views := view_paste ![a, b] fun
    | 0, 0, _ | 1, 1, _ => rfl
    | 0, 1, _ => talk
    | 1, 0, _ => channel_eq_comm talk.symm
  have pasted : (fun j => ![a, b] j j) ∈ (π.run D ![1, 1]).support := mem_support_run.2
    ⟨Fin.forall_fin_two.2 ⟨(mem_support_run.1 ha).1 0, (mem_support_run.1 hb).1 1⟩,
      by convert (mem_support_run.1 he).2.1 using 1,
      Fin.forall_fin_two.2 ⟨(mem_support_run.1 ha).2.2 0, (mem_support_run.1 hb).2.2 1⟩⟩
  have sum {x e} (h : e ∈ (π.run D x).support) : π.output 0 (π.view e 0) + π.output 1 (π.view e 1) = bitAnd x :=
    (Fin.sum_univ_two (π.result e)).symm.trans (Law.pr_eq_one_iff.1 (correct x) e h)
  have h₀₀ := sum he
  have h₀₁ := alice ▸ sum hb
  have h₁₀ := bob ▸ sum ha
  have h₁₁ : π.output 0 (π.view a 0) + π.output 1 (π.view b 1) = bitAnd ![1, 1] := views 0 ▸ views 1 ▸ sum pasted
  exact (by decide : ∀ p q p' q' : Bit, p + q = bitAnd ![0, 0] → p + q' = bitAnd ![0, 1] → p' + q = bitAnd ![1, 0] →
    p' + q' ≠ bitAnd ![1, 1]) _ _ _ _ h₀₀ h₀₁ h₁₀ h₁₁

theorem and_eq : bitAnd = fun x : Inputs 2 1 => ∑ i, x 0 i * x 1 i := funext fun _ => by simp [bitAnd]

/-- The OT complexity of AND is 1. -/
theorem and_costs_one_ot (m : ℕ) : TwoPartyComputable (copies 1 randomOT) bitAnd ∧
    (TwoPartyComputable (copies m randomOT) bitAnd → 1 ≤ m) := by
  obtain ⟨M, π, h⟩ := random_ots_implement_calls 1 1 bitAnd (and_eq ▸ inner_product_protocol 1)
  exact ⟨⟨M, π, .inl h⟩, fun h => Nat.pos_of_ne_zero fun none => and_needs_a_dealer _ (none ▸ h :
    TwoPartyComputable (copies 0 randomOT) bitAnd)⟩

/-- The same holds for calls to an ideal OT. -/
theorem and_costs_one_call : ComputableWithOTCalls 1 bitAnd ∧ ¬HybridComputable 0 bitAnd :=
  ⟨and_eq ▸ inner_product_protocol 1, fun h => and_needs_a_dealer _ h.twoPartyComputable⟩

/-- Shares of AND cost one triple. -/
theorem and_costs_one_triple :
    SharesComputable (copies 1 (triple 2)) bitAnd ∧ ¬SharesComputable (copies 0 (triple 2)) bitAnd := by
  refine ⟨one_triple_per_and 2 1 1 (fun _ => bitAnd) bitAnd two_pos (fun t => ?_) ⟨0, univ, by simp, by simp⟩,
    fun ⟨M, π, h⟩ => and_needs_a_dealer _ ⟨M, π, .inr (.inr h)⟩⟩
  have bit (i : Fin 2) : IsXorOf (fun _ : Fin 1 => bitAnd) t fun x => x i 0 :=
    ⟨fun j y => if j = i then y 0 else 0, ∅, by simp, by simp⟩
  exact ⟨_, _, bit 0, bit 1, rfl⟩

/-! ## The other two forms of output -/

/-- Alice offers Bob `c` and `c + x`, where `c` is her private bit, and he chooses with his input. -/
abbrev callAnd (coin : Law Bit) : HybridProtocol 1 Unit where
  Coins := Bit
  coins _ := coin
  rounds := 1
  send _ _ := ()
  sender _ := some 0
  offer _ v choice := v.coins + v.input 0 * choice
  choice _ v := v.input 0
  output j v := if j = 0 then v.coins else v.transferred.sum

theorem callAnd_views (coin : Law Bit) (x : Inputs 2 1) : (callAnd coin).views x = (Law.pi fun _ => coin).map
    fun c j => ⟨x j, c j, [fun _ => ()], if j = 0 then [] else [c 0 + bitAnd x]⟩ :=
  Law.map_congr _ fun c => funext fun j => by fin_cases j <;> simp [HybridProtocol.view, bitAnd]

/-- With `c = 0`, one call gives the AND to Bob alone. -/
theorem callAnd_computesFor : (callAnd (Law.pure 0)).ComputesFor 1 1 bitAnd where
  correct x := by simp [callAnd_views, Law.pr_pure]
  privacy x x' own same := by simp [callAnd_views, own, same]
  privacy_other i ne x x' own := by
    obtain rfl : i = 0 := by omega
    simp [callAnd_views, own]
  calls x v hv := by
    rw [callAnd_views] at hv
    obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 hv
    simp

/-- With a random `c`, it gives them shares. -/
theorem callAnd_computesShares : (callAnd (unif Bit)).ComputesShares 1 bitAnd where
  correct x := by
    rw [callAnd_views, Law.pr_map]
    exact Law.pr_eq_one _ fun c => by simp [Fin.sum_univ_two, CharTwo.add_cancel_left]
  privacy j x x' own := by
    simp only [callAnd_views, Law.map_map, own, ← unif_pi]
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    · rfl
    · refine (law_congr fun c => ?_).trans (law_comp (law_add_right ![bitAnd x + bitAnd x', 0]) _)
      simp [add_assoc, CharTwo.add_self_eq_zero]
  calls x v hv := by
    rw [callAnd_views] at hv
    obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 hv
    simp

/-- So one random OT serves for these two forms as well. -/
theorem and_in_each_form : (∃ (M : Type) (π : Protocol 2 1 _ M), π.ComputesFor 1 (copies 1 randomOT) bitAnd) ∧
    SharesComputable (copies 1 randomOT) bitAnd :=
  ⟨⟨_, _, RandomOTs.computesFor callAnd_computesFor⟩, _, _, RandomOTs.computesShares callAnd_computesShares⟩

/-- Bob sends his bit to Alice. -/
abbrev tellAlice : Protocol 2 1 Unit Bit where
  Coins := Unit
  coins _ := Law.pure ()
  rounds := 1
  send i _ v := if i = 1 then v.start.input 0 else 0
  output _ v := v.start.input 0 * v.received.headD 0 1

/-- This gives Alice the AND, but tells her too much. -/
theorem tellAlice_refused :
    (∀ x, (tellAlice.run (Law.pure fun _ => ()) x).pr (fun e => tellAlice.result e 0 = bitAnd x) = 1) ∧
      ¬tellAlice.ComputesFor 0 (Law.pure fun _ => ()) bitAnd :=
  ⟨fun x => by simp [run_eq, Law.pr_pure, result, view, received, bitAnd],
    fun h => and_needs_a_dealer _ ⟨_, _, .inr (.inl ⟨0, h⟩)⟩⟩

/-! ## Three parties -/

/-- Alice sends Bob a random bit, and each sends Carol its input plus that bit. -/
abbrev maskBoth : Protocol 3 1 Unit (List Bit) where
  Coins := Bit
  coins := Function.update (fun _ => Law.pure 0) 0 (unif Bit)
  rounds := 2
  send i j v := match v.received with
    | [] => if i = 0 ∧ j = 1 then [v.start.coins] else []
    | got :: _ => if i ≠ 2 ∧ j = 2 then [v.start.input 0 + if i = 0 then v.start.coins else (got 0).sum] else []
  output _ v := (v.received.headD (fun _ => []) 0).sum + (v.received.headD (fun _ => []) 1).sum

theorem maskBoth_run (x : Inputs 2 1) : maskBoth.plainRun x =
    (unif Bit).map fun r j => ⟨![x 0, x 1, 0] j, (), Function.update (fun _ : Fin 3 => (0 : Bit)) 0 r j⟩ := by
  rw [plainRun, run_eq, Law.pure_bind]
  dsimp only
  rw [Law.pi_update, Law.pi_pure]
  rfl

/-- This gives Carol the XOR of two bits, with one bit on each channel. -/
theorem xor_in_three_bits : maskBoth.ComputesForCarol (fun x => x 0 0 + x 1 0) ∧ maskBoth.HasPrefixFreeMessages ∧
    ∀ e, maskBoth.bitsSent e = 3 := by
  have fixed (e e' : maskBoth.Execution) (t i j) :
      (maskBoth.message e t i j).length = (maskBoth.message e' t i j).length := by
    cases t <;> simp [message, received, apply_ite List.length]
  refine ⟨⟨fun x => ?_, fun x x' h => ?_, fun x x' h => ?_, fun x x' h => ?_⟩, fun i j _ => ?_, fun e => ?_⟩
  · rw [maskBoth_run, Law.pr_map]
    refine Law.pr_eq_one _ fun r => ?_
    revert x r; decide
  · simp +contextual [maskBoth_run, Law.map_map, view, received, h]
  · simp +contextual [maskBoth_run, Law.map_map, view, received, h]
  · simp only [maskBoth_run, Law.map_map]
    refine (law_congr fun r => ?_).trans (law_comp (law_add_right (x 0 0 + x' 0 0)) _)
    refine View.ext rfl ?_
    revert x x' r; decide
  · refine ⟨fun earlier => Set.range (maskBoth.message · earlier.length i j), ?_, fun _ e _ t _ => ⟨e, ?_⟩⟩
    · rintro _ _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ differ h
      exact differ (h.eq_of_length (fixed e e' _ i j))
    · rw [traffic, List.length_map, List.length_range]
  · simp [bitsSent, sum_filter, Fin.sum_univ_three, sum_range_succ, message, received]

/-- Alice and Bob each send Carol a message if their bit is 1, and are silent otherwise. -/
abbrev signalBySilence : Protocol 3 1 Unit (List Bit) where
  Coins := Unit
  coins _ := Law.pure ()
  rounds := 1
  send _ j v := if j = 2 ∧ v.start.input 0 = 1 then [0] else []
  output _ v := if v.received.headD (fun _ => []) 0 = [] ∨ v.received.headD (fun _ => []) 1 = [] then 0 else 1

theorem signalBySilence_run (x : Inputs 2 1) :
    signalBySilence.plainRun x = Law.pure fun j => ⟨![x 0, x 1, 0] j, (), ()⟩ := by
  simp [plainRun, run_eq]

/-- Carol gets the AND, but she learns both bits, and the messages are not prefix-free. -/
theorem signalBySilence_refused :
    (∀ x, (signalBySilence.plainRun x).pr (fun e => signalBySilence.result e 2 = bitAnd x) = 1) ∧
      ¬signalBySilence.ComputesForCarol bitAnd ∧ ¬signalBySilence.HasPrefixFreeMessages := by
  refine ⟨fun x => ?_, fun h => ?_, fun h => ?_⟩
  · rw [signalBySilence_run, Law.pr_pure, ite_eq_left]
    revert x; decide
  · have same := congrArg (Law.support <| Law.map · fun v => v.received) (h.carol ![0, 0] ![0, 1] (by decide))
    simp only [signalBySilence_run, Law.map_pure, Law.support_pure, singleton_inj] at same
    exact absurd (congrArg (List.headD · (fun _ => []) 1) same) (by decide)
  · obtain ⟨code, free, mem⟩ := h 0 2 (by decide)
    have word (x) := mem x _ (by rw [signalBySilence_run, Law.support_pure]; exact mem_singleton_self _) 0 one_pos
    exact free [] (word ![0, 0]) (word ![1, 0]) (by decide) List.nil_prefix

/-! ## Simultaneous messages -/

/-- Each party sends its input. -/
abbrev inTheClear (f : Fn k n) : PSM k n where
  Msg _ := Str n
  Rand := Unit
  rand := Law.pure ()
  enc _ y _ := y
  dec := f

/-- This is always right, but if two inputs have the same output then it is not weakly private, and its privacy
error is at least `1 / 2`. -/
theorem inTheClear_refused {f : Fn k n} {x x' : Inputs k n} (ne : x ≠ x') (same : f x = f x') :
    (inTheClear f).Correct f 0 ∧ ¬(inTheClear f).WeaklyPrivate f ∧ ∀ ε < 1 / 2, ¬(inTheClear f).Private f ε := by
  have messages (x) : (inTheClear f).messages x = Law.pure x := rfl
  refine ⟨fun x => by simp [messages, Law.pr_pure], fun h => ne (by simpa [messages] using h.2 x x' same), ?_⟩
  rintro ε small ⟨simulated, close⟩
  have far := ((statDist_le_iff.1 (close x)).trans (same ▸ statDist_le_iff.1 (close x')).symm).pr_le (· = x)
  simp only [messages, Law.pr_pure, ite_true, ite_eq_right ne.symm] at far
  linarith

end CostOfPrivacy

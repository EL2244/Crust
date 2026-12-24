import Vrf.Ring.Witness.AnyKeyToy
import Vrf.Ring.Witness.AnyKeyTrial
/-! # Witnesses, broken schemes and pins for the owner's games -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Scheme
open scoped ENNReal
variable {f : Bool → Option Unit → Bool} {loose lax : Prop}

theorem toy_accept (u : (toy f loose lax).Sub × Bool) : (toy f loose lax).accept (B := Unit) u =
    .ret (if lax ∨ (loose ∨ f u.1.π none ∈ u.1.ring) ∧ f u.1.π (some ()) = u.1.v then some u else none) :=
  congrArg Prog.ret (if_congr decide_eq_true_iff rfl rfl)
/-- A proof by the key `k` of the value `v` for the ring `g`. -/
abbrev sub (g : List Bool) (v k : Bool) : (toy f loose lax).Sub := ⟨g, (), (), v, k⟩
abbrev Toy (f : Bool → Option Unit → Bool) (loose lax : Prop) := (toy f loose lax).Owner Bool Unit
/-- Shows one public key, takes the coin, hashes both values and submits the better one, with that value as the key. -/
def grind : Toy f loose lax := .ask (.show true) fun _ => .ask .coin fun _ => .ask (.out () true) fun y =>
  .ask (.out () false) fun _ => .ret [sub [true] y y]
/-- The key is the public key and the value. -/
abbrev plain : Bool → Option Unit → Bool := fun k _ => k
theorem plain_inj : ∀ a, Injective (plain · a) := fun _ _ _ h => h
theorem pick_plain (ω log a v) : (pick plain loose lax).label ω log a v = some v :=
  have e : ∃ k, plain k a = v := ⟨v, rfl⟩
  (dif_pos e).trans (congrArg some e.choose_spec)


theorem two_real : ((1 : ℝ≥0∞) + 1).toReal = 2 := by rw [one_add_one_eq_two]; simp
abbrev coin : PMF Unit := .pure ()
/-- One proof for the ring that lists `true`. -/
abbrev one (v k : Bool) : Toy f loose lax := .ret [sub [true] v k]
/-- Two proofs for that ring, with both values. -/
abbrev both (k : Bool) : Toy f loose lax := .ret [sub [true] true true, sub [true] false k]
theorem grind_wins' (y y' y'' : Bool) (l) :
    steer 1 [.tried () y'', .shown true, .tried () y, .tried () y', .coin (), .shown true] l ↔ ∃ o ∈ l, o.y = true := by
  simpa using steer_at 1 [.tried () y'', .shown true, .tried () y, .tried () y'] [.shown true] l rfl

/-- **The premises hold together.** In the sound toy scheme all four error terms vanish, so no owner wins `wrong` or `surplus`.
An honest proof is accepted, and proofs by an unlisted key or of a false value are refused. An honest owner meets the bound
(q + n)·p^j with q = 0 and n = 1, and grinding over values gains nothing. -/
theorem sound_toy : (toy plain False False).Costs (fun _ => true) 0 0 0 0 ∧
    (toy plain False False).Γ.Extracts (toy plain False False).ν (fun _ _ _ => 0) ∧
    (∀ A : Toy plain False False, (toy ..).wrong coin (pick ..) A = 0 ∧ (toy ..).surplus coin A = 0) ∧
    (toy plain False False).reaches coin (fun _ l => l.length = 1) (one true true) = 1 ∧
    (toy plain False False).reaches coin (fun _ l => l ≠ []) (one false false) = 0 ∧
    (toy plain False False).reaches coin (fun _ l => l ≠ []) (one false true) = 0 ∧
    (one true true : Toy plain False False).Fits (fun _ => true) 0 0 0 0 1 1 ∧
    (toy plain False False).reaches coin hit (one true true) = 1 / 2 ∧
    (toy plain False False).reaches coin (steer 1) grind = 1 / 2 := by
  refine ⟨⟨fun _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ => trivial⟩, toy_extracts _ _, fun A => ⟨?_, ?_⟩,
    by simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind], by simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind], by simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind], ⟨trivial, trivial, trivial, trivial, by simp [Leaves]⟩, by simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind], ?_⟩
  · have := unique _ _ _ _ _ _ _ _ coin (pick ..) A
    rw [toy_ext, toy_stray, toy_com _ _ plain_inj] at this
    exact le_antisymm (by simpa using this) ENNReal.toReal_nonneg
  · have := few _ _ _ _ _ _ _ _ coin A
    rw [toy_ext, toy_stray, toy_coll _ _ plain_inj] at this
    exact le_antisymm (by simpa using this) ENNReal.toReal_nonneg
  · unfold grind; simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp [grind_wins', two_real]

/-- **A verifier that accepts all** loses each game, while the terms of the tree and of the function vanish. -/
theorem lax_toy : (toy plain False True).wrong coin (pick ..) (one false true) = 1 ∧
    (toy plain False True).surplus coin (both true) = 1 ∧ (toy plain False True).reaches coin (steer 1) grind = 3 / 4 ∧
    (∀ B, stray (toy plain False True).T B = 0) ∧ (∀ B, com (pick plain False True) B = 0) ∧
    ∀ B, coll (toy plain False True).F B = 0 := by
  refine ⟨by simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp [two_real], ?_, ?_, toy_stray, toy_com _ _ plain_inj, toy_coll _ _ plain_inj⟩
  · simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]
    iterate 4 rw [if_pos ⟨_, List.Subset.refl _, by simp⟩]
    simp [ENNReal.div_self, one_add_one_eq_two]
  · unfold grind; simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp [grind_wins', half_more]

/-- **A ring in which unlisted keys have paths** loses each game, while the other terms vanish. -/
theorem loose_toy : (toy plain True False).wrong coin (pick ..) (one false false) = 1 ∧
    (toy plain True False).surplus coin (both false) = 1 ∧ (toy plain True False).reaches coin (steer 1) grind = 3 / 4 ∧
    (toy plain True False).Γ.Extracts (toy plain True False).ν (fun _ _ _ => 0) ∧ (∀ B, com (pick plain True False) B = 0) ∧
    ∀ B, coll (toy plain True False).F B = 0 := by
  refine ⟨by simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp [two_real], ?_, ?_, toy_extracts _ _, toy_com _ _ plain_inj, toy_coll _ _ plain_inj⟩
  · simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]
    iterate 4 rw [if_pos ⟨_, List.Subset.refl _, by simp⟩]
    simp [ENNReal.div_self, one_add_one_eq_two]
  · unfold grind; simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp [grind_wins', half_more]

/-- Both keys have one public key. -/
abbrev shared : Bool → Option Unit → Bool := fun k a => a.isNone || k
/-- **A public key that does not commit** loses each game under every labeller, while the other terms vanish. -/
theorem shared_toy : (∀ L, (toy shared False False).wrong coin L (both false) = 1) ∧
    (toy shared False False).surplus coin (both false) = 1 ∧ (toy shared False False).reaches coin (steer 1) grind = 3 / 4 ∧
    (toy shared False False).Γ.Extracts (toy shared False False).ν (fun _ _ _ => 0) ∧
    ∀ B, stray (toy shared False False).T B = 0 := by
  refine ⟨fun L => ?_, ?_, ?_, toy_extracts _ _, toy_stray⟩
  · simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]
    rcases L.label () [] none true with _ | _ | _ <;> simp [two_real]
  · simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]
    iterate 4 rw [if_pos ⟨_, List.Subset.refl _, by simp⟩]
    simp [ENNReal.div_self, one_add_one_eq_two]
  · unfold grind; simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp [grind_wins', half_more]

/-- The value ignores the key. -/
abbrev deaf : Bool → Option Unit → Bool := fun k a => a.isSome || k
/-- Two public keys, each alone in its ring, have one output. -/
def equal : Goal Unit Bool Bool Unit := fun _ l => ∃ y, l = [⟨[true], (), y⟩, ⟨[false], (), y⟩]
/-- **One value that serves two public keys** ties their outputs, which the named player cannot do fairly. -/
theorem deaf_toy : (toy deaf False False).reaches coin equal (.ret [sub [true] true true, sub [false] true false]) = 1 ∧
    (∀ L, trial coin equal ((toy deaf False False).player L (.ret [sub [true] true true, sub [false] true false])) = 0) ∧
    (toy deaf False False).Γ.Extracts (toy deaf False False).ν (fun _ _ _ => 0) ∧ ∀ B, stray (toy deaf False False).T B = 0 := by
  refine ⟨?_, fun L => ?_, toy_extracts _ _, toy_stray⟩
  · simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp [equal, two_real]
  · rw [trial_eq, player, mean_lawWith_sample_seq]
    simp only [lawWith_aside, mean_map, mean_lawWith_map, lawWith_under]
    simp [accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret,
      under, playerHost, lawWith, side, board, look, mean_bit, outputs, Labeller.present, equal, ind, trialKey]
    generalize (L.label () [] none true).elim _ _ = a, (L.label () [] none false).elim _ _ = b,
      (L.label () [] (some ()) true).elim _ _ = c
    have : ∀ (O : (Bool ⊕ Bool) × Unit → Option Bool) (y : Bool) (ev : List (Event Unit Bool Bool Unit)),
        (∀ k, O (k, ()) ≠ none → k = c) → ¬ Board.Fair ⟨O, [(b, false), (a, true)], ev⟩ [⟨[true], (), y⟩, ⟨[false], (), y⟩] := by
      rintro O y ev h ⟨names, vals⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left] at names vals
      simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or, or_false, iff_false] at names vals
      exact names.1 ((h b (by simp [vals.2])).trans (h a (by simp [vals.1])).symm)
    rw [if_neg (this _ _ _ fun k h => by_contra fun e => h (by simp [e])),
      if_neg (this _ _ _ fun k h => by_contra fun e => h (by simp [e]))]
    simp

/-- So the named reductions win on the broken schemes. -/
theorem reductions_win :
    1 ≤ (toy plain False True).Γ.simExt (toy ..).env ((toy ..).extR coin (one false true : Toy plain False True)) ∧
    1 ≤ stray (toy plain True False).T ((toy ..).strayR coin (one false false : Toy plain True False)) ∧
    (∀ L : Labeller (toy shared False False).F, 1 ≤ com L ((toy ..).comR coin (both false : Toy shared False False))) ∧
    1 ≤ coll (toy shared False False).F ((toy ..).collR coin (both false : Toy shared False False)) ∧
    ∀ L : Labeller (toy deaf False False).F,
      1 ≤ com L ((toy ..).comR coin (.ret [sub [true] true true, sub [false] true false] : Toy deaf False False)) := by
  refine ⟨?_, ?_, fun L => ?_, ?_, fun L => ?_⟩
  · have := unique _ _ _ _ _ _ _ _ coin (pick plain False True) (one false true)
    rwa [lax_toy.1, toy_stray, toy_com _ _ plain_inj, add_zero, add_zero] at this
  · have := unique _ _ _ _ _ _ _ _ coin (pick plain True False) (one false false)
    rwa [loose_toy.1, toy_ext, toy_com _ _ plain_inj, add_zero, zero_add] at this
  · have := unique _ _ _ _ _ _ _ _ coin L (both false)
    rwa [shared_toy.1, toy_ext, toy_stray, add_zero, zero_add] at this
  · have := few _ _ _ _ _ _ _ _ coin (both false : Toy shared False False)
    rwa [shared_toy.2.1, toy_ext, toy_stray, add_zero, zero_add] at this
  · have := (unbiased _ _ _ _ _ _ _ _ coin L equal (.ret [sub [true] true true, sub [false] true false])).1
    rwa [deaf_toy.1, deaf_toy.2.1, toy_ext, toy_stray, add_zero, add_zero, zero_add] at this

/-- Pins: a key that first appears with the proof, after the coin, does not count for `steers`; two keys may have two values;
and the budget counts calls of the outer hash, shown keys, proofs and listed keys. -/
theorem owner_pins : (toy plain False False).reaches coin (steer 1) (.ask .coin fun _ => one true true) = 0 ∧
    (toy plain False False).reaches coin (fun _ l => l.length = 2)
      (.ret [sub [true, false] true true, sub [true, false] false false] : Toy plain False False) = 1 ∧
    (grind : Toy plain False False).Fits (fun _ => true) 0 0 2 1 1 1 ∧
    (∀ a h s n c, ¬ (grind : Toy plain False False).Fits (fun _ => true) a h 1 s n c) ∧
    (∀ a h q n c, ¬ (grind : Toy plain False False).Fits (fun _ => true) a h q 0 n c) ∧
    (∀ a h q s c, ¬ (grind : Toy plain False False).Fits (fun _ => true) a h q s 0 c) ∧
    ∀ a h q s n, ¬ (grind : Toy plain False False).Fits (fun _ => true) a h q s n 0 := by
  refine ⟨?_, by simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind], by constructor <;> simp [grind, Prog.Calls, Leaves],
    fun _ _ _ _ _ h => by simpa [grind, Prog.Calls] using h.out, fun _ _ _ _ _ h => by simpa [grind, Prog.Calls] using h.shows,
    fun _ _ _ _ _ h => by simpa [grind, Leaves] using h.proofs, fun _ _ _ _ _ h => by simpa [grind, Leaves] using h.proofs⟩
  have := fun y l => steer_at 1 [.tried () y, .shown true] [] l rfl
  simp [wrong, surplus, reaches, owned_eq, ownRun, accepted, announce, forEach, act, call, bind_eq, Law.map_eq, Prog.pure_eq, Prog.bind, toy_accept, mean_ask, mean_ret, ownerLaw, look, mean_bit, outputs, Labeller.present, pick_plain, Calc.pure, hitsAll, ind]; simp_all

instance : Nonempty (Scheme .none Bool Unit Unit Bool) := ⟨toy plain False False⟩
instance {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) : Nonempty (Labeller S.F) := ⟨S.blank⟩
instance {W : Ideal.World} {K X M V Y B : Type} (S : Scheme W K X M V) : Nonempty (S.Owner Y B) := ⟨.ret []⟩
instance {T X V Y B : Type} : Nonempty (Board T X V Y B) := ⟨.empty⟩

end Vrf.Ring.Witness

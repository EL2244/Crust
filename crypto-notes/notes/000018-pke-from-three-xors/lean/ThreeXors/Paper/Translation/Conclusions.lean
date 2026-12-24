import ThreeXors.Paper.Translation.Descriptions
import ThreeXors.Statements.InFull
import Bridges.ThreeXors.Conclusions

/-! # From the conclusions of the proof to those of the statements

The proof gives maps from one string to another. To apply them, flatten the description and join the arguments. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography Bridges

/-! ## One obfuscator -/

section
variable {l t S T : ℕ} {O : CircuitObfuscation.Obfuscator l t}

/-- An obfuscator on strings, as one on descriptions. -/
def onDescriptions (O : CircuitObfuscation.Obfuscator l t) : DescriptionObfuscator l t O.coins O.len where
  obf q := O.obf (append q.1.flatten q.2)
  eval q := O.eval (append q.1 q.2)

theorem correctWith_onDescriptions {ρ : Str O.coins}
    (h : ∀ (c : CircuitObfuscation.Code l t) x, O.eval (append (O.obf (append c ρ)) x) = CircuitObfuscation.run c x) :
    (onDescriptions O).CorrectWith ρ :=
  fun c x => (h c.flatten x).trans (congrFun c.run_flatten x)

theorem _root_.CircuitObfuscation.Obfuscator.Keeps.onDescriptions (h : O.Keeps) (ρ : Str O.coins) :
    (onDescriptions O).CorrectWith ρ :=
  correctWith_onDescriptions fun c => h c ρ

theorem secure_onDescriptions {V : Attackers}
    (h : ∀ c c' : CircuitObfuscation.Code l t, CircuitObfuscation.run c = CircuitObfuscation.run c' →
      V.Indist (X := Str O.len) (law fun ρ : Str O.coins => O.obf (append c ρ)) (law fun ρ : Str O.coins => O.obf (append c' ρ))
        S (1 / S)) : (onDescriptions O).Secure V S (1 / S) :=
  fun c c' same => h c.flatten c'.flatten (c.run_flatten.trans (same.trans c'.run_flatten.symm))

theorem _root_.CircuitObfuscation.Obfuscator.Hides.onDescriptions (h : O.Hides S) : (onDescriptions O).Secure circuits S (1 / S) :=
  secure_onDescriptions fun c c' same =>
    (indistinguishable_iff (describes_bits O.coins) (describes_bits O.coins) _ _).1 (h c c' same)

theorem hasSize_onDescriptions (h : InFull.ComputedByCircuits O T) : (onDescriptions O).HasSize T := by
  obtain ⟨⟨inputs, -, obf⟩, inputs', -, eval⟩ := h
  have join {a b : ℕ} : IsProj (β := Str (a + b)) fun q : Str a × Str b => append q.1 q.2 :=
    (congrArg (IsProj (β := Str (a + b))) (funext fun q : Str a × Str b => append_eq q.1 q.2)).mpr
      (IsProj.id.fst.append IsProj.id.snd)
  exact ⟨((hasCircuit_iff _).1 obf).comp_proj (join.comp ((Description.isProj_flatten.comp IsProj.id.fst).prodMk IsProj.id.snd)),
    ((hasCircuit_iff _).1 eval).comp_proj join, by rwa [Description.len_eq], inputs'⟩

end

/-! ## The four kinds of obfuscator

`Hides` is any notion of security on strings that gives security against V. -/

section
variable {V : Attackers} {Hides : ∀ {l t : ℕ}, CircuitObfuscation.Obfuscator l t → ℕ → Prop}
  (secure : ∀ {l t S} {O : CircuitObfuscation.Obfuscator l t}, Hides O S → (onDescriptions O).Secure V S (1 / S))
include secure

theorem short_input_obfuscators (h : InFull.ShortInputObfuscatorsExist Hides) : V.ShortInputObfuscatorsExist := by
  rw [Attackers.ShortInputObfuscatorsExist, show Nat.log 2 = Nat.log2 from funext fun _ => Nat.log2_eq_log_two.symm]
  refine h.imp fun a h A => ?_
  obtain ⟨O, correct, h⟩ := h A
  exact ⟨_, _, fun t => onDescriptions (O t), fun t => (correct t).onDescriptions, fun j =>
    (eventually_atTop.2 (h j)).mono fun t => And.imp hasSize_onDescriptions secure⟩

theorem perfect_obfuscators (h : InFull.PerfectObfuscatorsExist Hides) : V.PerfectObfuscatorsExist := by
  obtain ⟨O, a, N, small, correct, hides⟩ := h
  refine ⟨a + 1, _, _, fun t => onDescriptions (O t), fun t => (correct t).onDescriptions, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop a] with t large above
  have room : t ^ a + a ≤ t ^ (a + 1) := by nlinarith [pow_succ t a, Nat.one_le_pow a t (by omega)]
  obtain ⟨obf, eval, inputs, inputs'⟩ := hasSize_onDescriptions (small t)
  exact ⟨⟨obf.mono room, eval.mono room, inputs.trans room, inputs'.trans room⟩, secure (hides t large)⟩

theorem obfuscator_with_setup {U : ∀ t, ObfuscatorWithSetup t} (obf : ThreeXors.PolyTime _ _ fun t => (U t).obf)
    (eval : ThreeXors.PolyTime _ _ fun t => (U t).eval) {N : ℕ}
    (h : ∀ t ≥ N, ((unif (Str (U t).pub)).pr fun w => ¬(((U t).fix w).Keeps ∧ Hides ((U t).fix w) (2 ^ t))) ≤ 1 / 2 ^ t) :
    V.ObfuscatorWithSetupExists := by
  -- The lengths of the setup and of the coins are differences of lengths of inputs and outputs.
  obtain ⟨input, program⟩ := ptime_lengths obf .self
  have setup : PTime enc fun t => (U t).pub :=
    ((ptime_lengths eval .self).1.subNat (program.addNat .self)).congr fun _ => (Nat.add_sub_cancel ..).symm
  have description : PTime enc fun t : ℕ => 4 * (t + t + t) ^ 2 := by ptime
  have coins : PTime enc fun t => (U t).coins := ((input.subNat setup).subNat description).congr fun _ => by omega
  refine ⟨fun t => (U t).pub, fun t => (U t).coins, fun t => (U t).len, fun t w => onDescriptions ((U t).fix w),
    setup.polyTime, coins.polyTime, ?_, ?_, eventually_atTop.2 ⟨N, fun t large => ?_⟩⟩
  · have x : PTime (ext enc fun t => Str (U t).pub × Description t t t × Str (U t).coins) fun p => p.2 := .var
    exact polyTime_iff_ptime.2 <| ptime_call obf PTime.self.weaken <|
      ptime_append x.fst (ptime_append (Description.ptime_flatten x.snd.fst) x.snd.snd)
  · have x : PTime (ext enc fun t => Str (U t).pub × Str (U t).len × Str t) fun p => p.2 := .var
    exact polyTime_iff_ptime.2 (ptime_call eval PTime.self.weaken (ptime_append x.fst (ptime_append x.snd.fst x.snd.snd)))
  · refine le_trans (Law.pr_mono _ ?_) ((h t large).trans_eq (by simp))
    exact fun w bad good => bad ⟨good.1.onDescriptions, secure good.2⟩

theorem plain_obfuscator {O : ∀ t, CircuitObfuscation.Obfuscator t t} (obf : ThreeXors.PolyTime _ _ fun t => (O t).obf)
    (eval : ThreeXors.PolyTime _ _ fun t => (O t).eval) {N : ℕ}
    (h : ∀ t ≥ N, AlmostAlwaysCorrect (O t) (2 ^ t) ∧ Hides (O t) (2 ^ t)) : V.PlainObfuscatorExists := by
  have description : PTime enc fun t : ℕ => 4 * (t + t + t) ^ 2 := by ptime
  have coins : PTime enc fun t => (O t).coins := ((ptime_lengths obf .self).1.subNat description).congr fun _ => by omega
  refine ⟨_, _, fun t => onDescriptions (O t), coins.polyTime, ?_, (isEfficient_toObfuscator .self obf eval).eval,
    eventually_atTop.2 ⟨N, fun t large => ⟨?_, secure (h t large).2⟩⟩⟩
  · have x : PTime (ext enc fun t => Description t t t × Str (O t).coins) fun p => p.2 := .var
    exact polyTime_iff_ptime.2 (ptime_call obf PTime.self.weaken (ptime_append (Description.ptime_flatten x.fst) x.snd))
  · have rare := ((describes_bits (O t).coins).prob_le_iff _ _).1 (h t large).1
    refine le_trans (Law.pr_mono (unif (Str (O t).coins)) fun ρ errs => ?_) (rare.trans_eq (by simp))
    by_contra right
    exact errs (correctWith_onDescriptions fun c x => not_not.1 fun wrong => right ⟨c, x, wrong⟩)

end

/-! ## All the conclusions, against classical circuits -/

theorem polynomial_conclusions : InFull.PolynomialConclusions → circuits.PolynomialConclusions
  | ⟨encryption, short⟩ => ⟨encryption_polynomial encryption, short_input_obfuscators (·.onDescriptions) short⟩

theorem _root_.ThreeXors.ObfuscatorWithSetupExists.onDescriptions :
    ThreeXors.ObfuscatorWithSetupExists → circuits.ObfuscatorWithSetupExists
  | ⟨U, _, obf, eval, rare⟩ => obfuscator_with_setup (Hides := CircuitObfuscation.Obfuscator.Hides) (·.onDescriptions) obf eval
    fun t large => (((describes_bits (U t).pub).prob_le_iff _ _).1 (rare t large)).trans_eq (by push_cast; rfl)

theorem _root_.ThreeXors.ObfuscatorExists.onDescriptions : ObfuscatorExists → circuits.PlainObfuscatorExists
  | ⟨_, _, obf, eval, h⟩ => plain_obfuscator (Hides := CircuitObfuscation.Obfuscator.Hides) (·.onDescriptions) obf eval h

theorem subexponential_conclusions : InFull.SubexponentialConclusions → circuits.SubexponentialConclusions
  | ⟨encryption, perfect, setup, plain⟩ =>
    ⟨encryption_exponential encryption, perfect_obfuscators (·.onDescriptions) perfect, setup.onDescriptions, plain.onDescriptions⟩

end ThreeXors.Paper

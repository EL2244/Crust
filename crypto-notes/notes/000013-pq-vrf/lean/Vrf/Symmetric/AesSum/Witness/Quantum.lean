import Vrf.Symmetric.AesSum.Keyed
/-! # The quantum bound for an ideal cipher with keys of 128 bits, against quantum calls of the cipher -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Common Vrf.Core Function Setting Vrf.Qrom
open scoped ENNReal

/-- Calls of the cipher's oracles, and tests of keys. -/
def probes (C : Setting) : C.Call ⊕ C.keyed.tested.Ask → Bool | .inl (.inl _) | .inr (.peek _) => true | _ => false
/-- For an ideal cipher a second key fits with chance at most |K|/(N (N - 1)). -/
def IdealSecond : Prop := ∀ (K X In : Type) [Fintype K] [Nonempty K] [Fintype X] [AddCommGroup X] xor one step,
  let C := idealOn K X In xor one step; C.second ≤ Fintype.card K / (C.N * (C.N - 1))
/-- W is the work on the hash, and W' the work on the cipher, of q' queries in d' layers and u classical calls. -/
def IdealValues : Prop := ∀ In, let C := idealAes 127 In; ∀ (A : C.values.Player Prop) q d h n q' d' u, C.Meets A q d h n →
  Played C.values.mark C.ciphers 1 q' d' u A → n ≤ 2 ^ 64 → let W := work q d (h + n + 1); W ≤ 2 ^ 128 / 16 →
  C.sim.delta C.world (fun _ => unif C.X) A ≤ √(work q' d' u / 2 ^ 128) + 3 * W / 2 ^ 128 + 1 / 2 ^ 54
/-- With tests of keys, which count as two calls of the cipher. -/
def IdealTelling : Prop := ∀ In, let C := idealAes 127 In; ∀ (B : C.keyed.tested.Player Prop) q d h n q' d' u,
  C.Probes B q d h n → Played C.keyed.tested.mark (probes C) 1 q' d' u B → n ≤ 2 ^ 64 → let W := work q d (h + n + 1)
  W ≤ 2 ^ 128 / 16 → C.telling B ≤ √(work (2 * q') d' (2 * u) / 2 ^ 128) + 3 * W / 2 ^ 128 + 1 / 2 ^ 53
/-- One test in superposition over four keys, and then one request. -/
def prober : Quantum.Attacker (idealAes 127 Unit).PK _ (Two (idealAes 127 Unit).Ans (idealAes 127 Unit).keyed.tested.Reply) Prop :=
  ⟨Quantum.Wit.one 4, Quantum.Wit.first 4, fun _ =>
    .layer {0} (fun x : Fin 4 => .ask (.inr (.peek fun i => if i.val = x.val then 1 else 0)) fun r => .ret (if r = none then 0 else 1))
      (.ask (.inr (.output ())) fun v => .ret (v = some 0))⟩
/-- It meets the premises. At 2^40 queries in sequence beside 2^90 classical calls and 2^64 requests both bounds are below 2^-18. -/
def TestsMet : Prop := let C := idealAes 127 Unit
  C.Probes prober.shadow 1 1 0 1 ∧ Played C.keyed.tested.mark (probes C) 1 1 1 0 prober.shadow ∧
  √(work (2 * 2 ^ 40) (2 ^ 40) (2 * 2 ^ 90) / 2 ^ 128) + 3 * work (2 ^ 40) (2 ^ 40) (2 ^ 90 + 2 ^ 64 + 1) / 2 ^ 128 + 1 / 2 ^ 53 <
    1 / 2 ^ 18

theorem idealSecond : IdealSecond := by
  intro K X In _ _ _ _ xor one step C
  have two : 2 ≤ Fintype.card X := Fintype.one_lt_card_iff.2 ⟨_, _, step⟩
  have := AesMode.transfer_mean C.τ C.tab (fun _ => unif (C.X × C.X)) C.other ind (pure ()) (fun _ => 0)
    (Fintype.card K * ((Fintype.card X).descFactorial 2 : ℝ≥0∞)⁻¹) fun g => by
      simp only [fixed_other, mean_map, mean_const, zero_add]
      rw [mean_comm]
      refine mean_le _ fun z _ => (mean_update z.1 _).le.trans ((mean_comm _ _ _).le.trans (mean_le _ fun E _ => ?_))
      refine le_trans (mean_mono _ fun π _ => ind_mono fun ⟨k, ne, e⟩ => ⟨k, ?_⟩) (fits_le (C := C) (G := both (C.tab E) g) z.2)
      have e' : (update E z.1 π k z.2, update E z.1 π k (z.2 + one)) = (update E z.1 π z.1 z.2, update E z.1 π z.1 (z.2 + one)) := e
      rwa [update_of_ne ne, update_self] at e'
  rw [mean_const, zero_add, mean_ind_true] at this
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 two).ne'))) this).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_descFactorial_two, div_eq_mul_inv]
theorem idealValues : IdealValues := by
  intro In C A q d h n q' d' u M P hn W hW
  have : ∀ x, Nonempty (Two C.Ans C.values.Reply x) := by
    rintro ((x | z) | x | a | p)
    exacts [⟨0⟩, ⟨(0, 0)⟩, ⟨none⟩, a.elim, p.elim]
  have own (p : Prog (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop) (s) :
      Law.Own C.values.mark (onBelow Sum.isLeft) C.teller.host p s 0 := by
    induction p with
    | ret a => trivial
    | draw d k ih => exact fun b _ => ih b
    | ask c k ih =>
      rcases c with z | x | a | p
      exacts [fun r => ih r, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ih _⟩⟩⟩, a.elim, p.elim]
  have c := ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (playing.2.1 _ _ _ _ _ _ _ _ A C.teller _ _ all (onBelow Sum.isLeft)
    1 q' d' u 1 0 0 0 P (by
      rintro ((x | z) | x | a | p) s m
      exacts [⟨C.up (.inl x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, ⟨C.up (.inr z), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩,
        (nomatch m), a.elim, p.elim])
    (fun _ s _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => own _ _⟩⟩) fun _ _ => trivial)).1 ()
  have a := ((idealPrp (Bits 127) (Bits 127) In _ _ _ _).2 _ _ _ _ c).2
  have b := quantum.2.1 C A q d h n M (by simp [C]) hn hW
  rw [show (Fintype.card (Bits 127) : ℝ) = 2 ^ 128 by simp; norm_num] at a
  simp only [Nat.cast_one, one_mul, zero_add, mul_one] at a
  linarith
theorem idealTelling : IdealTelling := by
  intro In C B q d h n q' d' u M P hn W hW
  have : ∀ x, Nonempty (Two C.Ans C.keyed.tested.Reply x) := by
    rintro ((x | z) | x | a | p)
    exacts [⟨0⟩, ⟨(0, 0)⟩, ⟨none⟩, a.elim, ⟨none⟩]
  have own (p : C.Plays Prop) (s) : Law.Own C.keyed.tested.mark (onBelow Sum.isLeft) C.prober.host p s 0 := by
    induction p with
    | ret a => trivial
    | draw d k ih => exact fun b _ => ih b
    | ask c k ih =>
      rcases c with z | x | a | p
      exacts [fun r => ih r, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ih _⟩⟩⟩, a.elim, fun r => ih r]
  have c := ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (playing.2.1 _ _ _ _ _ _ _ _ B C.prober _ _ all (onBelow Sum.isLeft)
    1 q' d' u 2 0 0 0 P (by
      rintro ((x | z) | x | a | g) s m
      exacts [⟨C.up (.inl x), ⟨rfl, one_le_two, fun _ => trivial⟩, rfl⟩, ⟨C.up (.inr z), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩,
        (nomatch m), a.elim, by
          refine ⟨_, ?_, rfl⟩
          exact ⟨rfl, one_le_two, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩])
    (fun _ s _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => own _ _⟩⟩) fun _ _ => trivial)).1 ()
  have a := ((idealPrp (Bits 127) (Bits 127) In _ _ _ _).2 _ _ _ _ c).2
  have b := telling.2.1 C B q d h n M (by simp [C]) (by simp [C]) hn hW
  have s : C.second ≤ _ := idealSecond (Bits 127) (Bits 127) In _ _ _
  have k : (Fintype.card (Bits 127) : ℝ) = 2 ^ 128 := by simp; norm_num
  simp only [Setting.N, k] at a s
  simp only [one_mul, zero_add, Nat.cast_mul, Nat.cast_ofNat] at a
  have : (2 : ℝ) ^ 128 / (2 ^ 128 * (2 ^ 128 - 1)) ≤ 1 / 2 ^ 54 := by norm_num
  linarith
theorem testsMet : TestsMet := by
  let C := idealAes 127 Unit
  have caps : prober.Caps C.keyed.tested.mark 1 1 1 0 := ⟨Quantum.Wit.mass_first (by norm_num), fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl, le_rfl, fun _ => trivial⟩⟩
  refine ⟨(proberLifts _ prober 1 1 0 1 0 1 caps (fun pk => ?_) (fun _ => trivial) fun _ _ => ⟨le_rfl, fun _ => trivial⟩).1,
    (playing.1 _ _ _ _ _ _ _ _ _ _).1 _ _ caps (fun _ h => h) (by rintro ((x | x) | x | a | p) h <;> first | rfl | exact nomatch h), ?_⟩
  · refine Quantum.calls_shadow_skel (caps.2 pk) (fun f hf => ?_) ⟨le_rfl, fun _ => trivial⟩ _
    rcases f with _ | _ | ⟨(x | x) | x | a | x, k⟩
    exacts [trivial, hf.elim, ⟨le_rfl, fun r => by have := hf.2.2 r; cases e : k r <;> simp_all [Law.Plain, Law.Calls]⟩,
      ⟨le_rfl, fun r => by have := hf.2.2 r; cases e : k r <;> simp_all [Law.Plain, Law.Calls]⟩, (nomatch hf.1), a.elim,
      ⟨le_rfl, fun r => by have := hf.2.2 r; cases e : k r <;> simp_all [Law.Plain, Law.Calls]⟩]
  · have w {q d c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : c ≤ a ^ 2) (h₂ : q * d ≤ b ^ 2) : work q d c ≤ (a + 2 * b) ^ 2 := by
      unfold work; gcongr <;> exact Real.sqrt_le_iff.2 ⟨‹_›, ‹_›⟩
    have a := w (q := 2 * 2 ^ 40) (d := 2 ^ 40) (c := 2 * 2 ^ 90) (a := 1.415 * 2 ^ 45) (b := 1.415 * 2 ^ 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b := w (q := 2 ^ 40) (d := 2 ^ 40) (c := 2 ^ 90 + 2 ^ 64 + 1) (a := 2 ^ 46) (b := 2 ^ 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c : √(work (2 * 2 ^ 40) (2 ^ 40) (2 * 2 ^ 90) / 2 ^ 128) ≤ 0.8 / 2 ^ 18 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    exact (add_le_add_left (add_le_add c (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b zero_le_three)
      (by positivity))) _).trans_lt (by norm_num)
theorem ideal : IdealSecond ∧ IdealValues ∧ IdealTelling ∧ TestsMet := ⟨idealSecond, idealValues, idealTelling, testsMet⟩
end Vrf.Symmetric.AesSum.Witness

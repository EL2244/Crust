import PathHiding.Obfuscators.Exponent
import PathHiding.Obfuscators.Universal

/-!
# Any power below 1 is enough

An obfuscator with work `T ^ γ` saves a factor `T ^ (1 - γ)`. That may be less than the size of the circuits, but it is at
least a root of it. So the obfuscator for size `s ^ m` is compressing when it is used only on circuits of size `s`.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography Filter

variable {ι : Type} {l s s' t : ℕ}

/-- Discards the outputs that are padding. -/
private def unpad (s : ℕ) (C : Gates ι (Fin s') t) : Gates ι (Fin s) t :=
  ⟨C.op, C.left, C.right, fun k => if h : Padding.position k < s' then C.out ⟨_, h⟩ else .inr (.inl 0)⟩

private theorem run_unpad (C : Gates ι (Fin s') t) (x : ι → F2) : (unpad s C).run x = Padding.read (C.run x) := by
  funext k
  rw [Gates.run_apply, (unpad s C).value_unique x (C.value_eq x)]
  exact apply_dite (Sum.elim x (Sum.elim id (C.value x))) ..

/-- An obfuscator for size `s` from one for size `s'`. It obfuscates the universal circuit `U`, with the description wired
in. This takes no further gates. -/
private def restrict (U : Netlist (Position l s ⊕ Fin l) (Fin s)) (O : CircuitObfuscator l s') : CircuitObfuscator l s where
  coins := O.coins
  length := O.length
  obfCircuit := ⟨O.obfCircuit.1, rewire (fun v => v.elim
    (fun p => (describe s' U p).elim (fun q => .inl (.inl q)) fun c => .inr c) fun i => .inl (.inr i)) O.obfCircuit.2⟩
  evalCircuit := ⟨O.evalCircuit.1, unpad s O.evalCircuit.2⟩

private theorem restrict_spec {U : Netlist (Position l s ⊕ Fin l) (Fin s)} {O : CircuitObfuscator l s'} {S : ℕ} {ε : ℝ}
    (universal : ∀ c x, U.run (Sum.elim c x) = Description.run c x) (hl : 0 < l) (fits : Nat.card (Position l s) + U.1 ≤ s')
    (correct : O.Correct) (hides : O.Hides S ε) : (restrict U O).Correct ∧ (restrict U O).Hides S ε := by
  have obf (c) : (restrict U O).obf c = O.obf (.ofCircuit s' U c) := funext fun ρ =>
    (run_rewire ..).trans <| congrArg _ <| funext fun
      | .inl p => by
        change Sum.elim _ id (Sum.elim _ _ (describe s' U p)) = Sum.elim c id (describe s' U p)
        cases describe s' U p <;> rfl
      | .inr _ => rfl
  have run (c x) : (Description.ofCircuit s' U c).run x = Padding.write s' (Description.run c x) := by
    rw [Description.run_ofCircuit hl fits, universal]
  have le : Nat.card (Fin s) ≤ s' := le_trans (Nat.le_add_right_of_le <|
    Nat.card_le_card_of_injective (fun o : Fin s => ((Fin.natAdd _ o, Fin.natAdd _ o, 0, 0) : Position l s))
      fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg (·.1.val) eq))) fits
  refine ⟨fun c ρ => funext fun x => (run_unpad ..).trans ?_, fun c c' same => ?_⟩
  · rw [obf]
    exact (congrArg _ ((congrFun (correct _ ρ) x).trans (run c x))).trans (Padding.read_write le _)
  · rw [obf, obf]
    exact hides _ _ (funext fun x => by rw [run, run, same])

private theorem ptime_restrict {α : Type} {e : α → Tree} {l s s' : α → ℕ}
    {U : ∀ a, Netlist (Position (l a) (s a) ⊕ Fin (l a)) (Fin (s a))} {O : ∀ a, CircuitObfuscator (l a) (s' a)}
    (hl : PTime e l) (hs : PTime e s) (hs' : PTime e s') (hU : PTime e U) (hO : PTime e O) :
    PTime e fun a => restrict (U a) (O a) := by
  have code : PTime e fun a => describe (s' a) (U a) := by ptime
  have obf : PTime e fun a => (O a).obfCircuit.2 := PTree.snd (CircuitObfuscator.ptime_obfCircuit hO)
  have eval : PTime e fun a => (O a).evalCircuit.2 := PTree.snd (CircuitObfuscator.ptime_evalCircuit hO)
  unfold restrict unpad
  ptime

/-- If the work `M` is at least `s ^ m`, then the saving is at least `s`. -/
private theorem saving {γ T : ℝ} {s m M : ℕ} (lt : γ < 1) (hm : 1 ≤ m * (1 - γ)) (hT : 1 ≤ T) (large : s ^ m ≤ M)
    (work : M ≤ T ^ γ) : M * s ≤ T := by
  have pos : 0 < T := by linarith
  have root : (s : ℝ) ≤ T ^ (1 - γ) := by
    refine le_of_pow_le_pow_left₀ (n := m) (by rintro rfl; norm_num at hm) (Real.rpow_nonneg pos.le _) ?_
    rw [← Real.rpow_natCast (T ^ (1 - γ)), ← Real.rpow_mul pos.le, ← Nat.cast_pow]
    exact ((Nat.cast_le.2 large).trans work).trans (Real.rpow_le_rpow_of_exponent_le hT (by linarith))
  calc _ ≤ T ^ γ * T ^ (1 - γ) := mul_le_mul work root s.cast_nonneg (Real.rpow_nonneg pos.le _)
    _ = T := by rw [← Real.rpow_add pos, add_sub_cancel, Real.rpow_one]

theorem ObfuscatorWithWork.compressingObfuscatorExists {γ : ℝ} {L : Level} [L.IsStandard]
    (h : ObfuscatorWithWork (fun _ T => T ^ γ) L) (lt : γ < 1) : CompressingObfuscatorExists L := by
  obtain ⟨k, l, setup, hl, few, sample, secure⟩ := h
  obtain ⟨U, hU, universal⟩ := exists_universal
  obtain ⟨c, hc⟩ := exists_le_pow_of_pbound (w := fun a => Nat.card (Position a.1 a.2) + (U a).1) (by
    have : PTime enc fun a : ℕ × ℕ => a := .self
    ptime)
  obtain ⟨m, room, hm⟩ : ∃ m : ℕ, 2 * c < m ∧ 1 ≤ m * (1 - γ) :=
    let ⟨m, hm⟩ := exists_nat_ge (1 / (1 - γ))
    ⟨m + (2 * c + 1), by omega, (div_le_iff₀ (sub_pos.2 lt)).1 (hm.trans (Nat.cast_le.2 (m.le_add_right _)))⟩
  have size : PTime enc fun s : ℕ => s ^ m := PTime.self.powConst m
  have inputs : PTime enc fun s => l (s ^ m) := hl.ptime.pull _ size
  replace few (s) : l (s ^ m) ≤ (k * m + k) * Nat.log 2 s + (k * m + k) := by
    have log : Nat.log 2 (s ^ m) ≤ (Nat.log 2 s + 1) * m := by
      rw [← Nat.log_pow one_lt_two (_ * m), pow_mul]
      exact Nat.log_mono_right (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two s).le m)
    exact (few _).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left k log) k).trans
      (Nat.le.intro (k := k * Nat.log 2 s) (by ring)))
  have mono : Monotonic fun s S ε =>
      ((setup s).pr fun O => ¬(O.work ≤ ((2 : ℝ) ^ l s) ^ γ ∧ O.Correct ∧ O.Hides S ε)) ≤ ε :=
    fun _ _ _ _ _ h hS hε => le_trans (Law.pr_mono _ fun _ => mt fun ⟨work, correct, hides⟩ =>
      ⟨work, correct, fun c c' same => (hides c c' same).mono hS hε⟩) (h.trans hε)
  refine ⟨_, fun s => l (s ^ m), fun s => (setup (s ^ m)).map (restrict (U (l (s ^ m), s))), inputs.polyTime, few,
    samplable_iff.2 ((sample.call size).map (ptime_restrict inputs.weaken PTime.self.weaken size.weaken
      (hU.pull (fun s => (l (s ^ m), s)) (inputs.pair .self)).weaken .var)),
    Level.imp (Level.comp (k := (· ^ m)) (c := 1) secure mono
      (.of_forall fun s => (Nat.le_self_pow (by omega) s).trans (pow_one _).ge)) (mono.comp _) ?_⟩
  filter_upwards [eventually_inputs_le (k * m + k), eventually_ge_atTop 2] with s small two S ε
  refine le_trans (Law.pr_mono (setup (s ^ m)) fun O => mt fun ⟨work, correct, hides⟩ => ?_)
  have grows : s ≤ s ^ m := Nat.le_self_pow (by omega) s
  have large : s ^ m ≤ O.work := by
    have := Nat.le_self_pow two_ne_zero (l (s ^ m) + s ^ m + s ^ m)
    unfold CircuitObfuscator.work
    omega
  have less : (restrict (U (l (s ^ m), s)) O).work ≤ O.work := by
    have := Nat.pow_le_pow_left (show l (s ^ m) + s + s ≤ l (s ^ m) + s ^ m + s ^ m by omega) 2
    simp only [CircuitObfuscator.work, restrict]
    omega
  have saves : O.work * s ≤ 2 ^ l (s ^ m) := by exact_mod_cast saving lt hm (one_le_pow₀ one_le_two) large work
  have pos : 0 < l (s ^ m) := (Nat.pow_lt_pow_iff_right one_lt_two).1
    (lt_of_lt_of_le (show 1 < s from two) ((Nat.le_mul_of_pos_left s (by omega)).trans saves))
  have fits : (l (s ^ m) + s + 2) ^ c ≤ s ^ m := (Nat.pow_le_pow_left (small _ (few s)) c).trans
    ((pow_mul s 2 c).ge.trans (Nat.pow_le_pow_right (by omega) room.le))
  exact ⟨(le_div_iff₀ (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast (Nat.mul_le_mul_right s less).trans saves),
    restrict_spec (universal (l (s ^ m), s)) pos ((hc _ s).trans fits) correct hides⟩

end PathHiding

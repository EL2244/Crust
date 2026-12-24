import PathHiding.Obfuscators.FromMaps

/-!
# An obfuscator that runs in polynomial time is compressing

It is SXiO with the exponent 0, even if it is secure only for circuits with logarithmically many inputs. Ordinary
indistinguishability obfuscation is such an obfuscator.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {L : Level} [L.IsStandard]

/-- Padding circuits of size `s` to a size `n l s` does no harm to security. -/
private theorem padded {P : ℕ → ℕ → ℝ → Prop} (h : L P) (mono : Monotonic P) (n : ℕ → ℕ → ℕ) (large : ∀ l s, s ≤ n l s) :
    L fun s S ε => ∀ l, P (n l s) S ε :=
  Level.forall_of_seq (I := fun _ => ℕ) (P := fun s l => P (n l s))
    (fun l => Level.comp (c := 1) h mono (.of_forall fun s => (large (l s) s).trans (pow_one _).ge)) fun _ => mono.comp _

private theorem correct_iff {l s m : ℕ} {X : Type} {O : Obfuscator l s m X} :
    O.Correct 0 ↔ ∀ C, ∀ p ∈ (O.obf C).support, O.eval p = C.run :=
  forall_congr' fun C => ⟨fun h p hp => not_not.1 (Law.pr_eq_zero_iff.1 (le_antisymm h (Law.pr_nonneg ..)) p hp),
    fun h => (Law.pr_eq_zero_iff.2 fun p hp => not_not.2 (h p hp)).le⟩

/-- Turn the description into a circuit, and obfuscate that. -/
theorem LogInputObfuscationExists.exists_maps (h : LogInputObfuscationExists L) :
    ∃ (r p : ℕ × ℕ → ℕ) (obf : ∀ a : ℕ × ℕ, Description a.1 a.2 → Str (r a) → Str (p a))
      (eval : ∀ a : ℕ × ℕ, Str (p a) → Str a.1 → Str a.2), PTime enc r ∧ PTime enc p ∧
      (PTime (ext enc fun a : ℕ × ℕ => Description a.1 a.2 × Str (r a)) fun q => obf q.1 q.2.1 q.2.2) ∧
      (PTime (ext enc fun a => Str (p a) × Str a.1) fun q => eval q.1 q.2.1 q.2.2) ∧
      (∀ a c ρ, eval a (obf a c ρ) = Description.run c) ∧
      ∀ k, L fun s S ε => ∀ l ≤ k * Nat.log 2 s, ∀ c c' : Description l s, c.run = c'.run →
        law (obf (l, s) c) ≈[S, ε] law (obf (l, s) c') := by
  obtain ⟨p, O, hobf, heval, correct, secure⟩ := h
  obtain ⟨n, C, hn, hC, large, run⟩ := Description.exists_gates
  have hl : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hs : PTime enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  have sample : PSample (ext enc fun a : ℕ × ℕ => Description a.1 a.2) fun q => (O q.1.1 (n q.1)).obf (C q.1 q.2) :=
    hobf.call (n := fun q : Σ a : ℕ × ℕ, Description a.1 a.2 => (q.1.1, n q.1)) (hl.pair hn).weaken hC
  have hp : PTime enc fun a => p a.1 (n a) :=
    PTime.subst (f := fun a (_ : Description a.1 a.2) => p a.1 (n a)) sample.length
      (by ptime : PTime enc fun (a : ℕ × ℕ) (_ : Position a.1 a.2) => (0 : F2))
  obtain ⟨r, obf, hr, time, law_eq⟩ := sample.common (f := fun a c => (O a.1 (n a)).obf (C a c)) (by ptime)
  have evaluate : PTime (ext enc fun a => Str (p a.1 (n a)) × Str a.1) fun q =>
      (Padding.read ((O q.1.1 (n q.1)).eval q.2.1 q.2.2) : Str q.1.2) :=
    Padding.ptime_read (.fin hs.weaken) hn.weaken
      (heval.call (n := fun q : Σ a : ℕ × ℕ, Str (p a.1 (n a)) × Str a.1 => (q.1.1, n q.1)) (x := fun q => q.2)
        (hl.pair hn).weaken .var)
  refine ⟨r, fun a => p a.1 (n a), obf, fun a Θ x => Padding.read ((O a.1 (n a)).eval Θ x), hr, hp, by ptime, evaluate,
    fun a c ρ => funext fun x => ?_, fun k => ?_⟩
  · change Padding.read ((O a.1 (n a)).eval (obf a c ρ) x) = _
    rw [correct_iff.1 (correct _ _) (C a c) _ (law_eq a c ▸ mem_support_law.2 ⟨ρ, rfl⟩), run,
      Padding.read_write (by simpa using large a)]
  · have mono : Monotonic fun s S ε => ∀ l ≤ k * Nat.log 2 s, (O l s).Hides S ε :=
      fun _ _ _ _ _ h hS hε l hl C C' same => (h l hl C C' same).mono hS hε
    refine Level.imp (padded (secure k) mono (fun l s => n (l, s)) fun l s => large (l, s))
      (fun _ _ _ _ _ h hS hε l => mono (h l) hS hε) (.of_forall fun s S ε h l few c c' same => ?_)
    rw [← law_eq, ← law_eq]
    exact h l l (few.trans (Nat.mul_le_mul_left k (Nat.log_mono_right (large (l, s))))) _ _
      (funext fun x => (run (l, s) c x).trans (same ▸ (run (l, s) c' x).symm))

/-- Polynomial time gives a circuit of polynomial size. -/
theorem LogInputObfuscationExists.withExponent (h : LogInputObfuscationExists L) : ObfuscatorWithExponent 0 L := by
  obtain ⟨r, p, obf, eval, hr, hp, time, evaluate, correct, secure⟩ := h.exists_maps
  have hl : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hs : PTime enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  obtain ⟨t, ht, circuit⟩ := PTime.uCirc (e := enc) (f := fun a (q : Description a.1 a.2 × Str (r a)) => obf a q.1 q.2)
    time (by ptime) (.cube hp)
  have call : Efficient fun a => Function.uncurry (eval a) := efficient_iff.2 evaluate
  exact .intro le_rfl obf eval (.cube (hr.pull id tableBudget_self)) (.cube (hp.pull id tableBudget_self))
    (circuit.pull id tableBudget_self) (call.call₂ tableBudget_self.weaken PTime.var.fst PTime.var.snd)
    ((hr.pbound.add ht).add hp.pbound) (fun a => by simp) correct secure

theorem LogInputObfuscationExists.sxioExists (h : LogInputObfuscationExists L) : SXiOExists L :=
  ⟨0, zero_lt_one, h.withExponent⟩

theorem LogInputObfuscationExists.compressingObfuscatorExists (h : LogInputObfuscationExists L) :
    CompressingObfuscatorExists L := h.sxioExists.compressingObfuscatorExists

/-- Pad the circuit to `l + s` inputs, gates and outputs. -/
theorem LogInputObfuscationExists.of_obfuscation (h : PerfectObfuscationExists L) : LogInputObfuscationExists L := by
  obtain ⟨p, O, efficient, correct, secure⟩ := h
  have hl : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hs : PTime enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  have hn := hl.addNat hs
  have mono : Monotonic fun n => (O n).Hides := fun _ _ _ _ _ h hS hε C C' same => (h C C' same).mono hS hε
  refine ⟨fun l s => p (l + s), fun l s => ⟨fun C => (O (l + s)).obf (Padding.circuit (l + s) C),
      fun Θ x => Padding.read ((O (l + s)).eval Θ (Padding.write (l + s) x))⟩,
    ppt_iff.2 (efficient.obf.call hn.weaken (Padding.ptime_circuit (.fin hl.weaken) (.fin hs.weaken) hs.weaken hn.weaken .var)),
    efficient_iff.2 (Padding.ptime_read (.fin hs.weaken) hn.weaken (efficient.eval.call₂ hn.weaken PTime.var.fst
      (Padding.ptime_write (.fin hl.weaken) hn.weaken PTime.var.snd))),
    fun l s => correct_iff.2 fun C Θ hΘ => funext fun x => ?_, fun k => ?_⟩
  · dsimp only
    rw [correct_iff.1 (correct _) _ Θ hΘ, Padding.run_circuit (s.le_add_left l), Padding.read_write (by simp),
      Padding.read_write (by simp)]
  · exact Level.imp (padded secure mono (· + ·) fun l s => s.le_add_left l) (fun _ _ _ _ _ h hS hε l => mono (h l) hS hε)
      (.of_forall fun s S ε h l _ C C' same => h l _ _ (funext fun z => by
        rw [Padding.run_circuit (s.le_add_left l), Padding.run_circuit (s.le_add_left l), same]))

end PathHiding

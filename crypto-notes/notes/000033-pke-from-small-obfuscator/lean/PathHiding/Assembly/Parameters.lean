import PathHiding.Assembly.AnyProgram
import Shared.Cryptography.Efficient
import Shared.Cryptography.Monotonic
import Shared.Cryptography.Pseudorandom.Basic

/-!
# Choosing the parameters

The security parameter `n` is the length of a key. The size `s` of the obfuscated circuits is a large power of `n`. It
outgrows any given power of `l`, because `l = O(log s)`.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

variable {L : Level} [L.IsStandard]

/-- The circuit of a generator that stretches by one bit is written in polynomial time. -/
theorem exists_generator_circuit (h : GeneratorExists L) :
    ∃ G : ∀ n, Netlist (Fin n) (Fin (n + 1)), PTime enc G ∧ L fun n => Pseudorandom (law (G n).run) := by
  obtain ⟨double, time, secure⟩ := h
  have self : PTime enc fun n : ℕ => n := .self
  replace time := efficient_iff.1 time
  obtain ⟨G, hG, run⟩ := exists_netlist (e := enc)
    (fun n (k : Str n) => resize (n + n) (n + 1) (Fin.append (double n k).1 (double n k).2)) (by ptime) (by ptime) (by ptime)
  refine ⟨G, hG, Level.imp secure (fun _ _ _ _ _ => Indist.mono) ((Filter.eventually_gt_atTop 0).mono fun n pos S ε h => ?_)⟩
  have joined : (law fun p : Str n × Str n => Fin.append p.1 p.2) = unif _ := law_bijective (Fin.appendEquiv n n).bijective
  rw [run]
  exact h.map_proj (isProj_resize.comp (IsProj.id.fst.append IsProj.id.snd))
    ((law_comp joined (resize _ _)).trans (law_resize (by omega)))

/-- A generator and a compressing obfuscator give primitives for circuits as large as any power of the other parameters.
For almost all coins of the setup they are compressing, correct and secure. -/
theorem exists_primitives (generator : GeneratorExists L) (obfuscator : CompressingObfuscatorExists L) (e : ℕ) :
    ∃ (l s r : ℕ → ℕ) (G : ∀ n, Netlist (Fin n) (Fin (n + 1))) (O : ∀ n, Str (r n) → CircuitObfuscator (l n) (s n)),
      PTime enc r ∧ (PTime (ext enc fun n => Str (r n)) fun p => Primitives.mk p.1 _ _ (G p.1) (O p.1 p.2)) ∧
      (L fun n => Pseudorandom (law (G n).run)) ∧ L fun n S ε => ((unif _).pr fun w =>
        ¬((Primitives.mk n _ _ (G n) (O n w)).Suffice e ∧ (O n w).Correct ∧ (O n w).Hides S ε)) ≤ ε := by
  obtain ⟨G, hG, pseudorandom⟩ := exists_generator_circuit generator
  obtain ⟨k, l, setup, hl, logarithmic, ⟨r, O, hr, hO, eq⟩, good⟩ := obfuscator
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ n, x n = n + (G n).1 + (k * (2 * e + 1) + k + 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ n, s n = x n ^ (2 * e + 1) := ⟨_, fun _ => rfl⟩
  have self : PTime enc fun n : ℕ => n := .self
  have time : PTime enc s := by simp only [funext hs, hx]; exact PTime.powConst (by ptime) _
  have above (n) : n < s n := lt_of_lt_of_le (by have := hx n; omega) (hs n ▸ Nat.le_self_pow (by omega) (x n))
  have large (n) : (l (s n) + n + (G n).1 + 2) ^ e ≤ s n := by
    have log : Nat.log 2 (s n) ≤ x n * (2 * e + 1) := (Nat.log_lt_of_lt_pow (by have := above n; omega) <| by
      rw [hs, pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)).le
    have := hx n
    have square : l (s n) + n + (G n).1 + 2 ≤ x n ^ 2 :=
      calc _ ≤ k * (x n * (2 * e + 1)) + x n := by have := logarithmic (s n); have := Nat.mul_le_mul_left k log; omega
        _ = (k * (2 * e + 1) + 1) * x n := by ring
        _ ≤ x n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    refine (Nat.pow_le_pow_left square e).trans ?_
    rw [← pow_mul, hs]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have inputs : PTime enc fun n => l (s n) := hl.ptime.pull s time
  have table : PTime enc fun n => 2 ^ l (s n) := .powNat (.const 2) inputs <|
    ((time.pbound.pow k).mul (.const (2 ^ k))).of_le fun n => (Nat.pow_le_pow_right two_pos (logarithmic (s n))).trans <| by
      rw [pow_add, mul_comm k, pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by have := above n; omega)) k)
  have mono : Monotonic fun s S ε =>
      ((setup s).pr fun O => ¬((O.work : ℝ) ≤ 2 ^ l s / s ∧ O.Correct ∧ O.Hides S ε)) ≤ ε := fun _ _ _ _ _ h hS hε =>
    (Law.pr_mono _ fun _ bad good => bad ⟨good.1, good.2.1, fun c c' eq => (good.2.2 c c' eq).mono hS hε⟩).trans (h.trans hε)
  refine ⟨fun n => l (s n), s, fun n => r (s n), G, fun n => O (s n), hr.ptime.pull s time,
    (self.weaken.pair <| inputs.weaken.pair <| time.weaken.pair <| hG.weaken.pair (hO.call time.weaken .var)).pair table.weaken,
    pseudorandom, Level.imp (Level.comp (k := s) (c := 1) good mono (.of_forall fun n => by simpa using (above n).le))
      (mono.comp s) (.of_forall fun n S ε rare => le_trans ?_ rare)⟩
  rw [eq, pr_law]
  refine Law.pr_mono _ fun w bad good => bad ⟨⟨large n, ?_⟩, good.2⟩
  have := (le_div_iff₀ (Nat.cast_pos.2 (by have := above n; omega))).1 good.1
  rw [mul_comm] at this
  exact_mod_cast this

end PathHiding

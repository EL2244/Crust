import Shared.Cryptography.Efficient
import Shared.Cryptography.Monotonic
import Shared.Cryptography.PublicKey.Hardwiring

/-! # An obfuscator for square circuits handles programs between any two spaces of bit strings -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

section
variable {X Y P : Type} [Bits X] [Bits Y] {N s s' S S' : ℕ} {ε ε' : ℝ}

namespace ProgramObfuscator
variable {O : ProgramObfuscator X Y P}

theorem Correct.mono (h : O.Correct s ε) (hε : ε ≤ ε') : O.Correct s ε' := fun C f le eq => (h C f le eq).trans hε

theorem Correct.of_le (h : O.Correct s ε) (hs : s' ≤ s) : O.Correct s' ε := fun C f le => h C f (le.trans hs)

/-- A perfectly correct obfuscator always keeps the function. -/
theorem Correct.eval_eq (h : O.Correct s 0) {C f p} (le : C.1 ≤ s) (eq : Implements C f) (hp : p ∈ (O.obf C).support) :
    O.eval p = f :=
  not_not.1 (Law.pr_eq_zero_iff.1 ((h C f le eq).antisymm (Law.pr_nonneg _ _)) p hp)

theorem Hides.mono [Bits P] (h : O.Hides s S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : O.Hides s S' ε' :=
  fun C C' f le le' eq eq' => (h C C' f le le' eq eq').mono hS hε

theorem Hides.of_le [Bits P] (h : O.Hides s S ε) (hs : s' ≤ s) : O.Hides s' S ε :=
  fun C C' f le le' => h C C' f (le.trans hs) (le'.trans hs)

end ProgramObfuscator

namespace Obfuscator
variable [Coded (Idx X)] [Coded (Idx Y)] [AddCommGroup Y] [LinearBits Y] {O : Obfuscator N N N P}

variable (X Y) in
/-- Pad the circuit, and then obfuscate it. -/
def programs (O : Obfuscator N N N P) : ProgramObfuscator X Y P where
  obf C := O.obf (Padding.circuit N C.2)
  eval p x := (bitsEquiv Y).symm (Padding.read (O.eval p (Padding.write N (bits x))))

theorem Correct.programs (h : O.Correct ε) (hX : len X ≤ N) (hY : len Y ≤ N) : (O.programs X Y).Correct N ε := by
  intro C f le eq
  refine (h (Padding.circuit N C.2)).trans' (Law.pr_mono _ fun p wrong same => wrong (funext fun x => ?_))
  simp only [Obfuscator.programs, same, Padding.run_circuit le, Padding.read_write hX, Padding.read_write hY]
  exact (congrArg _ (eq x)).trans ((bitsEquiv Y).symm_apply_apply (f x))

theorem Hides.programs [AddCommGroup X] [LinearBits X] [Bits P] (h : O.Hides S ε) : (O.programs X Y).Hides N S ε := by
  refine fun C C' f le le' eq eq' => h _ _ (funext fun z => ?_)
  obtain ⟨x, hx⟩ := LinearBits.surj (α := X) (Padding.read z)
  rw [Padding.run_circuit le, Padding.run_circuit le', ← hx]
  exact congrArg _ ((eq x).trans (eq' x).symm)

end Obfuscator
end

variable (X Y : ℕ → Type) [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, AddCommGroup (X n)]
  [∀ n, LinearBits (X n)] [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, AddCommGroup (Y n)]
  [∀ n, LinearBits (Y n)] {s : ℕ → ℕ}

/-- The obfuscator is run at a security parameter `N n` that is large enough for the programs, and at least `b n`. -/
theorem Obfuscator.IsEfficient.exists_programs {q b : ℕ → ℕ} {O : ∀ n, Obfuscator n n n (Str (q n))}
    (h : Obfuscator.IsEfficient O) (hs : PolyBounded s) (hb : PolyBounded b) (hX : PSpace enc X) (hY : PSpace enc Y) :
    ∃ (N p : ℕ → ℕ) (T : ∀ n, ProgramObfuscator (X n) (Y n) (Str (p n))), PTime enc p ∧
      ProgramObfuscator.IsEfficient T ∧ (∀ n, b n ≤ N n) ∧ (∀ n δ, (O (N n)).Correct δ → (T n).Correct (s n) δ) ∧
      ∀ n S ε, (O (N n)).Hides S ε → (T n).Hides (s n) S ε := by
  have idxX := hX.idx
  have idxY := hY.idx
  have readX := hX.read
  obtain ⟨N, hN, le⟩ := ((pbound_of_polyBounded (hs.add hb)).add
    ((PTime.len idxX).pbound.add (PTime.len idxY).pbound)).exists_ptime
  have some : PTime enc fun n => Padding.circuit (N n) (⟨nofun, nofun, nofun, .inl⟩ : Gates Unit Unit 0) :=
    Padding.ptime_circuit (.const _) (.const _) (.const 0) hN (.const _)
  refine ⟨N, _, fun n => (O (N n)).programs (X n) (Y n), (h.obf.call hN some).length, ⟨?_, ?_⟩, fun n => ?_,
    fun n δ h => (h.programs ?_ ?_).of_le ?_, fun n S ε h => h.programs.of_le ?_⟩
  · dsimp only [Obfuscator.programs]
    efficient [h.obf.call]
  · dsimp only [Obfuscator.programs]
    efficient [h.eval.call₂]
  all_goals have := le n; omega

variable {L : Level} [L.IsStandard]

/-- **Obfuscation for programs from `X n` to `Y n`** with at most `s n` gates. -/
theorem ObfuscationExists.programs (h : ObfuscationExists L) (hs : PolyBounded s) (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) :
    ∃ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (X n) (Y n) (Str (p n))), PTime enc p ∧
      ProgramObfuscator.IsEfficient O ∧ L fun n S ε => (O n).Correct (s n) ε ∧ (O n).Hides (s n) S ε := by
  obtain ⟨_, O, efficient, secure⟩ := h
  obtain ⟨N, p, T, hp, hT, le, correct, hides⟩ := efficient.exists_programs X Y hs .id hX hY
  exact ⟨p, T, hp, hT, Level.imp (Level.comp (k := N) (c := 1) secure (by monotonic) (.of_forall (by simpa using le)))
    (by monotonic) (.of_forall fun n S ε h => ⟨correct n ε h.1, hides n S ε h.2⟩)⟩

/-- The same without errors. -/
theorem PerfectObfuscationExists.programs (h : PerfectObfuscationExists L) (hs : PolyBounded s)
    (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (X n) (Y n) (Str (p n))), PTime enc p ∧
      ProgramObfuscator.IsEfficient O ∧ (∀ n, (O n).Correct (s n) 0) ∧ L fun n => (O n).Hides (s n) := by
  obtain ⟨_, O, efficient, perfect, secure⟩ := h
  obtain ⟨N, p, T, hp, hT, le, correct, hides⟩ := efficient.exists_programs X Y hs .id hX hY
  exact ⟨p, T, hp, hT, fun n => correct n 0 (perfect _),
    Level.imp (Level.comp (k := N) (c := 1) secure (by monotonic) (.of_forall (by simpa using le))) (by monotonic)
      (.of_forall hides)⟩

/-- Complexity leveraging: a subexponentially secure obfuscator can be made `2 ^ k n`-secure, for any polynomial `k`. -/
theorem PerfectObfuscationExists.programs_leveraged (h : PerfectObfuscationExists Subexponentially) (hs : PolyBounded s)
    {k : ℕ → ℕ} (hk : PolyBounded k) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    ∃ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (X n) (Y n) (Str (p n))), PTime enc p ∧
      ProgramObfuscator.IsEfficient O ∧ (∀ n, (O n).Correct (s n) 0) ∧
      AtSize (2 ^ k ·) fun n => (O n).Hides (s n) := by
  obtain ⟨_, O, efficient, perfect, secure⟩ := h
  obtain ⟨q, secure⟩ := (subexponentially_iff (by monotonic)).1 secure
  obtain ⟨N, p, T, hp, hT, le, correct, hides⟩ := efficient.exists_programs X Y hs (.add .id (hk.pow q)) hX hY
  have large : Tendsto N atTop atTop :=
    tendsto_of_le_pow (c := 1) (.of_forall fun n => by have := le n; rw [pow_one]; omega)
  exact ⟨p, T, hp, hT, fun n => correct n 0 (perfect _),
    (large.eventually secure).mono fun n h => hides n _ _ (h (k n) ((Nat.le_add_left ..).trans (le n)))⟩

theorem PerfectObfuscationExists.obfuscationExists (h : PerfectObfuscationExists L) : ObfuscationExists L :=
  let ⟨p, O, efficient, perfect, secure⟩ := h
  ⟨p, O, efficient, Level.imp secure (by monotonic) <| .of_forall fun n _ _ h =>
    ⟨fun C => (perfect n C).trans (h C C rfl).nonneg, h⟩⟩

end Cryptography

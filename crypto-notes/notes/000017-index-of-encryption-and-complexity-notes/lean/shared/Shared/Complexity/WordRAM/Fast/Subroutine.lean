import Shared.Complexity.WordRAM.Fast.Step
import Shared.Complexity.WordRAM.Fast.Lists
import Shared.Complexity.WordRAM.Fast.Machine
import Shared.Complexity.WordRAM.Random

/-! # A given machine as a subroutine

Every call has a fresh memory and fresh coins, and the word length that belongs to its own input. -/

noncomputable section

namespace Complexity.WordRAM

variable {α : Type} [Stored α] {T w t : α → ℕ} {x r y : α → List ℕ}

@[fast_rule] theorem Fast.withStream {c : ∀ a, Config (w a)} (hc : Fast T c) (hr : Fast T r) : Fast T fun a => (c a).withStream (r a) :=
  have parts : Fast T fun a => ((c a).pc, (c a).reg, (c a).mem, r a, (c a).output.reverse) :=
    hc.parts.fst.pair (hc.parts.snd.fst.pair (hc.parts.snd.snd.fst.pair (hr.pair hc.parts.snd.snd.snd.snd)))
  parts.same

section Prepared

/-! In this section the input has already been made into an array. -/

variable (p : Program) (hM : Fast (fun _ => 0) fun a => 2 ^ w a)
  (hx : Fast (fun _ => 0) fun a => ((x a).length, fun i : ℕ => (x a)[i]?))
include hM hx

theorem Fast.nextAt {α' : Type} [Stored α'] {φ : α' → α} {c : ∀ a, Config (w (φ a))} (hφ : Fast (fun _ => 0) φ) (hc : Fast (fun _ => 0) c) :
    Fast (fun _ => 0) fun a => p.next (x (φ a)) (c a) :=
  Fast.next (hM.comp hφ fun _ => le_rfl) (hx.comp hφ fun _ => le_rfl) hc p

theorem Fast.run_prepared (hr : Fast T r) (ht : Fast T t) (le : ∀ a, t a ≤ T a) : Fast T fun a => p.run (w a) (x a) (r a) (t a) := by
  refine Fast.forRange (fun a => p.run (w a) (x a) (r a)) (fun a _ => p.next (x a)) (fun _ _ => 0) ht (.start p hr)
    ((hr.pair ((hM.mono fun _ => Nat.zero_le _).pair (.const p.reach))).small_one ?_)
    (.nextAt p hM hx (by fast) (by fast)) (fun _ _ _ => rfl)
    (Within.self.mono (by simpa using le))
  rintro a B - - fits _ ⟨i, -, rfl⟩
  exact p.fits_run fits.1 fits.2.1 fits.2.2 i

theorem Fast.halted_prepared (hr : Fast T r) (halts : ∀ a, p.length ≤ (p.run (w a) (x a) (r a) (T a)).pc) :
    Fast T fun a => p.run (w a) (x a) (r a) (T a) := by
  obtain ⟨f, hf, last⟩ := Fast.while (T := T) (fun a (s : ℕ × Config (w a)) => s.1 ≤ T a ∧ s.2 = p.run (w a) (x a) (r a) s.1)
    (fun _ s => s.2.pc < p.length) (fun a s _ _ => (s.1 + 1, p.next (x a) s.2)) (fun _ _ => 0) (fun a s => T a - s.1)
    ((Fast.const 0).pair (.start (x := x) p hr))
    ((hr.pair ((hM.mono fun _ => Nat.zero_le _).pair (.const p.reach))).small_one fun a B _ time fits s inv =>
      ⟨inv.1.trans time, inv.2 ▸ p.fits_run fits.1 fits.2.1 fits.2.2 _⟩)
    (by fast)
    (.pair (by fast) (.nextAt p hM hx (by fast) (by fast)))
    (fun _ => ⟨Nat.zero_le _, rfl⟩) .self fun a s inv live => by
      have : s.1 ≠ T a := fun eq => (halts a).not_gt (by rwa [← eq, ← inv.2])
      have := inv.1
      exact ⟨⟨by dsimp only; omega, congrArg (p.next (x a)) inv.2⟩, by dsimp only; omega⟩
  exact hf.snd.congr fun a => (Program.run_of_halted ((last a).1.2 ▸ not_lt.1 (last a).2) (last a).1.1).trans (last a).1.2.symm

theorem Samples.randomStep : Samples (fun _ : Σ a, ℕ × Config (w a) => 0) fun q => p.randomStep (x q.1) q.2.2 := by
  have modulus : Fast (fun _ : Σ a, ℕ × Config (w a) => 0) fun q => 2 ^ w q.1 := by fast
  have base : Fast (fun _ : Σ _ : Σ a, ℕ × Config (w a), ℕ => 0) fun q => q.1.1 := by fast
  have drawn : Fast (fun _ : Σ _ : Σ a, ℕ × Config (w a), ℕ => 0) fun q => q.1.2.2.withStream [q.2] := by fast
  have next := Fast.nextAt p hM hx base drawn
  have word := Samples.word (m := fun q : Σ a, ℕ × Config (w a) => w q.1) modulus
  have all : Samples (fun _ : Σ a, ℕ × Config (w a) => 0) fun q =>
      (law (Fin.val : Fin (2 ^ w q.1) → ℕ)).map fun u => (p.next (x q.1) (q.2.2.withStream [u])).withStream [] := by fast
  exact all.congr fun _ => rfl

/-- The chain is followed for as long as `live` holds, which has to fail by the time `t`, and earlier only after a halt. -/
theorem Samples.chain_prepared (live : ∀ a, ℕ × Config (w a) → Bool)
    (hlive : Fast (fun _ : Σ a, ℕ × Config (w a) => 0) fun q => live q.1 q.2) (le : ∀ a, t a ≤ T a)
    (stops : ∀ a, ∀ c ∈ (p.chain (x a) (t a) (p.run (w a) (x a) [] 0)).support, live a (t a, c) = false)
    (early : ∀ a, ∀ i < t a, ∀ c, live a (i, c) = false → p.length ≤ c.pc) :
    Samples T fun a => p.chain (x a) (t a) (p.run (w a) (x a) [] 0) := by
  let I (a : α) (s : ℕ × Config (w a)) := s.1 ≤ t a ∧ s.2 ∈ (p.chain (x a) s.1 (p.run (w a) (x a) [] 0)).support
  let step (a : α) (s : ℕ × Config (w a)) := (p.randomStep (x a) s.2).map fun c => (s.1 + 1, c)
  let ν (a : α) (k : ℕ) : ℕ × Config (w a) → Law (ℕ × Config (w a)) :=
    Nat.rec .pure (fun _ rest s => bif live a s then (step a s).bind rest else .pure s) k
  have lt (a s) (inv : I a s) (h : live a s = true) : s.1 < t a :=
    inv.1.lt_of_ne fun eq => by
      have stop := stops a s.2
      rw [← eq] at stop
      exact Bool.false_ne_true ((stop inv.2).symm.trans h)
  have one : Samples (fun _ : Σ a, ℕ × Config (w a) => 0) fun q => step q.1 q.2 := by
    have := Samples.randomStep p hM hx
    dsimp only [step]
    fast
  have run := Samples.loop (T := T) I live step (fun a s => ν a (t a - s.1) s) (fun _ _ => 0) (fun a s => t a - s.1)
    ((Fast.const 0).pair (Fast.start (w := w) (x := x) (r := fun _ => []) p .nil)) (((hM.mono fun _ => Nat.zero_le _).pair (.const p.reach)).small_one ?small)
    hlive.restrict one.restrict (fun a => ⟨⟨Nat.zero_le _, by simp [Program.chain, Law.support_pure]⟩, le a⟩) ?go ?stop
  case small =>
    rintro a B - time fits ⟨i, c⟩ ⟨hi, mem⟩
    dsimp only at hi mem
    rw [Program.chain_eq_law le_rfl] at mem
    obtain ⟨r, rfl⟩ := mem_support_law.1 mem
    have h := p.fits_run (x := x a) (r := List.ofFn fun j => (r j).val)
      (fun n mem => let ⟨j, eq⟩ := List.mem_ofFn.1 mem; eq ▸ (r j).2.le.trans fits.1) fits.1 fits.2 i
    exact ⟨hi.trans ((le a).trans time), h.1, h.2.1, h.2.2.1, nofun, h.2.2.2.2⟩
  case go =>
    intro a s inv h
    have lt := lt a s inv h
    refine ⟨?_, fun s' possible => ?_⟩
    · rw [show t a - s.1 = t a - (s.1 + 1) + 1 by omega]
      exact congrArg (cond · _ _) h
    · obtain ⟨c, mem, rfl⟩ := Law.mem_support_map.1 possible
      exact ⟨⟨lt, by rw [Program.chain_succ']; exact Law.mem_support_bind.2 ⟨_, inv.2, mem⟩⟩, by dsimp only; omega⟩
  case stop =>
    intro a s _ h
    cases t a - s.1
    exacts [rfl, congrArg (cond · _ _) h]
  have rest (a : α) (k : ℕ) : ∀ i (c : Config (w a)), i + k = t a →
      p.chain (x a) k (c.withStream []) = (ν a k (i, c.withStream [])).map Prod.snd := by
    induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      intro i c sum
      change _ = Law.map (cond _ _ _) _
      cases h : live a (i, c.withStream []) with
      | true => exact (unif (Fin (2 ^ w a))).bind_congr fun u => ih (i + 1) _ (by omega)
      | false =>
        have halted : p.length ≤ c.pc := early a i (by omega) (c.withStream []) h
        have fixed : p.randomStep (x a) (c.withStream []) = .pure (c.withStream []) :=
          (congrArg law (funext fun u => by rw [Program.next_of_halted (by exact halted)]; rfl)).trans (law_const _)
        suffices ∀ n, p.chain (x a) n (c.withStream []) = .pure (c.withStream []) from this _
        exact Nat.rec rfl fun n ih => by rw [Program.chain, fixed]; exact ih
  exact (run.map (φ := fun a (s : ℕ × Config (w a)) => s.2) (by fast)).congr fun a => rest a (t a) 0 (p.run (w a) (x a) [] 0) (Nat.zero_add _)

end Prepared

@[fast_rule] theorem Fast.output {c : ∀ a, Config (w a)} (hc : Fast T c) (le : ∀ a, (c a).output.length ≤ T a) : Fast T fun a => (c a).output :=
  (hc.parts.snd.snd.snd.snd.reverse (by simpa using le)).congr fun _ => by simp

/-- An argument together with the number of words and with the input as an array. -/
abbrev Prepared (w : α → ℕ) (x : α → List ℕ) : Type :=
  {g : Σ _ : α, ℕ × ℕ × (ℕ → Option ℕ) // g.2 = (2 ^ w g.1, (x g.1).length, fun i : ℕ => (x g.1)[i]?)}

theorem Prepared.modulus (w : α → ℕ) (x : α → List ℕ) : Fast (fun _ : Prepared w x => 0) fun g => 2 ^ w g.1.1 :=
  Fast.congr (f := fun g : Prepared w x => g.1.2.1) (by fast) fun g => (congrArg Prod.fst g.2).symm

theorem Prepared.input (w : α → ℕ) (x : α → List ℕ) :
    Fast (fun _ : Prepared w x => 0) fun g => ((x g.1.1).length, fun i : ℕ => (x g.1.1)[i]?) :=
  Fast.congr (f := fun g : Prepared w x => g.1.2.2) (by fast) fun g => (congrArg Prod.snd g.2).symm

theorem Fast.prepared {β : Type} [Stored β] {f : α → β} (h : Fast T f) (w : α → ℕ) (x : α → List ℕ) :
    Fast (fun g : Prepared w x => T g.1.1) fun g => f g.1.1 := by fast

section
variable (p : Program) (hM : Fast T fun a => 2 ^ w a) (hx : Fast T x) (reads : ∀ a, (x a).length ≤ T a)
include hM hx reads

theorem Fast.prepare : Fast T fun a => (⟨⟨a, 2 ^ w a, (x a).length, fun i : ℕ => (x a)[i]?⟩, rfl⟩ : Prepared w x) := by
  have := hx.index reads
  fast

/-- `t` steps of a program, with a given stream. -/
theorem Fast.run (hr : Fast T r) (ht : Fast T t) (le : ∀ a, t a ≤ T a) : Fast T fun a => p.run (w a) (x a) (r a) (t a) :=
  have run := Fast.run_prepared (w := fun g : Prepared w x => w g.1.1) (x := fun g : Prepared w x => x g.1.1) p
    (Prepared.modulus w x) (Prepared.input w x) (hr.prepared w x) (ht.prepared w x) fun g => le g.1.1
  (run.comp (Fast.prepare hM hx reads) fun _ => le_rfl :)

/-- The output of a program that halts in time, which need not be a time that can be computed. -/
theorem Fast.of_outputs (hr : Fast T r) (h : ∀ a, p.Outputs (w a) (x a) (r a) (y a) (T a)) : Fast T y :=
  have halted := Fast.halted_prepared (w := fun g : Prepared w x => w g.1.1) (x := fun g : Prepared w x => x g.1.1) p
    (Prepared.modulus w x) (Prepared.input w x) (hr.prepared w x) fun g => (h g.1.1).1
  have run : Fast T fun a => p.run (w a) (x a) (r a) (T a) := (halted.comp (Fast.prepare hM hx reads) fun _ => le_rfl :)
  (run.output fun _ => p.length_output_le ..).congr fun a => (h a).2.symm

theorem Samples.outputLaw_of_live (live : ∀ a, ℕ × Config (w a) → Bool)
    (hlive : Fast (fun _ : Σ a, ℕ × Config (w a) => 0) fun q => live q.1 q.2) (le : ∀ a, t a ≤ T a)
    (stops : ∀ a r, live a (t a, (p.run (w a) (x a) r (t a)).withStream []) = false)
    (early : ∀ a, ∀ i < t a, ∀ c, live a (i, c) = false → p.length ≤ c.pc) : Samples T fun a => p.outputLaw (w a) (x a) (t a) := by
  have support (a c) (mem : c ∈ (p.chain (x a) (t a) (p.run (w a) (x a) [] 0)).support) :
      ∃ r, (p.run (w a) (x a) r (t a)).withStream [] = c := by
    rw [Program.chain_eq_law le_rfl] at mem
    exact let ⟨_, eq⟩ := mem_support_law.1 mem; ⟨_, eq⟩
  have test : Fast (fun _ : Σ g : Prepared w x, ℕ × Config (w g.1.1) => 0) fun q => live q.1.1.1 q.2 :=
    hlive.call (fun q : Σ g : Prepared w x, ℕ × Config (w g.1.1) => ⟨q.1.1.1, q.2⟩) (by fast) fun _ => le_rfl
  have chain := Samples.chain_prepared (T := fun g : Prepared w x => T g.1.1) (w := fun g : Prepared w x => w g.1.1)
    (t := fun g : Prepared w x => t g.1.1) (x := fun g : Prepared w x => x g.1.1) p (Prepared.modulus w x) (Prepared.input w x)
    (fun g => live g.1.1) test (fun g => le g.1.1) (fun g c mem => by obtain ⟨r, rfl⟩ := support g.1.1 c mem; exact stops _ r)
    fun g => early g.1.1
  have run : Samples T fun a => p.chain (x a) (t a) (p.run (w a) (x a) [] 0) := (chain.comp (Fast.prepare hM hx reads) fun _ => le_rfl :)
  refine (Samples.bind_support (β := fun a => Config (w a)) (γ := fun _ => List ℕ) (ν := fun _ c => Law.pure c.output) run ?_).congr
    fun _ => Program.outputLaw_eq_chain
  fast
  obtain ⟨r, rfl⟩ := support _ _ ‹_›
  exact (p.length_output_le ..).trans (le _)

/-- `t` steps of a randomized program. -/
theorem Samples.outputLaw (ht : Fast T t) (le : ∀ a, t a ≤ T a) : Samples T fun a => p.outputLaw (w a) (x a) (t a) :=
  .given ht (.outputLaw_of_live p hM.weaken.restrict hx.weaken.restrict (fun _ => reads _) (fun q s => s.1 < q.1.2) (by fast)
    (fun _ => le _) (fun q _ => by simp [q.2]) fun q i lt _ h => by simp [q.2, lt] at h)

end

variable (M : Machine) (hx : Fast T x) (reads : ∀ a, (x a).length ≤ T a)
include hx reads

theorem Machine.fast_modulus : Fast T fun a => 2 ^ M.wordLength (x a) := by
  have top : Fast T fun a => scale (x a) := hx.foldr_max (hx.length reads) reads
  refine ((Fast.two_pow (top.log2.addNat (.const 1)) ((top.addNat (.const 1)).mulNat (.const 2)) fun a => ?_).powConst
    (M.factor + 1)).congr fun _ => pow_mul' ..
  rcases eq_or_ne (scale (x a)) 0 with eq | ne
  · simp [eq]
  · have := Nat.log2_self_le ne
    omega

/-- **Calling a deterministic machine** on a computed input. -/
theorem Machine.fast (h : ∀ a, M.Outputs (x a) (y a) (T a)) : Fast T y :=
  .of_outputs M.program (M.fast_modulus hx reads) hx reads .nil h

/-- **Calling a randomized machine** on a computed input. -/
theorem Machine.samples {μ : α → Law (List ℕ)} (h : ∀ a, M.OutputsLaw (x a) (μ a) (T a)) : Samples T μ :=
  (Samples.outputLaw_of_live M.program (M.fast_modulus hx reads) hx reads (fun _ s => s.2.pc < M.program.length)
    (by fast) (fun _ => le_rfl)
    (fun a r => decide_eq_false ((h a).1 r).choose_spec.1.not_gt) fun _ _ _ _ h => not_lt.1 (of_decide_eq_false h)).congr
    fun a => (h a).2.symm

/-- What a machine prints in `t` steps with a given stream. -/
theorem Machine.fast_output (hr : Fast T r) (ht : Fast T t) (le : ∀ a, t a ≤ T a) :
    Fast T fun a => (M.program.run (M.wordLength (x a)) (x a) (r a) (t a)).output :=
  (Fast.run M.program (M.fast_modulus hx reads) hx reads hr ht le).output fun a => (M.program.length_output_le ..).trans (le a)

/-- What a randomized machine prints in `t` steps. -/
theorem Machine.samples_output (ht : Fast T t) (le : ∀ a, t a ≤ T a) :
    Samples T fun a => M.program.outputLaw (M.wordLength (x a)) (x a) (t a) :=
  .outputLaw M.program (M.fast_modulus hx reads) hx reads ht le

end Complexity.WordRAM

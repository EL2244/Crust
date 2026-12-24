import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators
import ThreeXors.PublicKeys.PathHiding.EncodingWithPolynomialLoss
import Foundations.PolyTime.Circuit.RichAdvice

/-! # Path-hiding encodings as circuits

Theorem 14.10(a) and (b) for fixed parameters, with sizes of circuits in place of running times
(`exists_path_hiding_circuits`). We derive it from the polynomial-time form: the index of the family ranges over all
instances of the hypothesis, and the given circuits are supplied as advice. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Pke.Path Unif Filter

/-- What is known before the obfuscator is chosen: a tree program of depth `d` and a generator, both with circuits of
size `c`, and the number `l` of inputs of the obfuscator. -/
structure EncodingTask : Type where
  /-- The lengths of a state and an output, the depth, the number of inputs of the obfuscator, the length of a seed, and
  the size of the three circuits. -/
  (σ o d l n c : ℕ)
  P : Program (V σ) (V o)
  G : V n → V n × F2
  next : HasCirc P.next c
  out : HasCirc P.out c
  step : HasCirc G c

/-- The size of a task: the sum of its numerical parameters, plus two. -/
def EncodingTask.size (a : EncodingTask) : ℕ := a.σ + a.o + a.d + a.l + a.n + a.c + 2

/-- A task together with an obfuscator for `s` gates, given by its circuit `C` and an evaluator of size `R`. The number
`s` is at least the size of the task, and `C` is no larger than the truth table. -/
structure TaskWithObfuscator : Type where
  task : EncodingTask
  /-- The size of the obfuscated circuits, the numbers of coins, output bits and gates of the obfuscator, and the size
  of its evaluator. -/
  (s r b g R : ℕ)
  C : Gates (Fin (4 * (task.l + s + s) ^ 2 + r)) (Fin b) g
  eval : V (b + task.l) → V s
  circ : HasCirc eval R
  large : task.size ≤ s
  few : r + g + b ≤ 2 ^ task.l

/-- A bound on all the parameters of a task and its obfuscator. -/
def TaskWithObfuscator.size (a : TaskWithObfuscator) : ℕ := 2 ^ a.task.l + a.s + a.R

/-- The theorem for programs whose states are strings. Everything that takes polynomial time with advice has circuits
whose size is a fixed power of the size of the instance. -/
theorem exists_encoding_of_task : ∃ k, ∀ a : TaskWithObfuscator, a.task.size ^ k ≤ a.s →
    4 * (a.task.d + 1) * (4 * (a.task.l + a.s + a.s) ^ 2 + a.r + a.g + a.b) ≤ 2 ^ a.task.l →
    (∀ (x : Notions.Description a.task.l a.s a.s) ρ z,
      a.eval (Fin.append (a.C.run (Fin.append x ρ)) z) = x.run z) →
    ∃ (r' b' : ℕ) (B : Encoding (V a.task.σ) (V a.task.o) (V r') (V b') a.task.d), r' + b' ≤ a.size ^ k ∧
      HasCirc (fun p : _ × V r' => B.enc p.1 p.2) (a.size ^ k) ∧
      HasCirc (fun p : V b' × _ => B.read p.1 p.2) (a.size ^ k) ∧
      (∀ x ρ z, B.read (B.enc x ρ) z = a.task.P.value x z) ∧
      ∀ S S' ε, Pseudorandom S ε a.task.G → (∀ x x' : Notions.Description a.task.l a.s a.s, x.run = x'.run →
        (law fun ρ => a.C.run (Fin.append x ρ)) ≈[S, ε] law fun ρ => a.C.run (Fin.append x' ρ)) →
        (S' + 1) * a.size ^ k ≤ S → B.Hiding a.task.P S' ((a.size ^ k : ℕ) * ε) := by
  -- A code `e` of each task holds its numbers and its circuits as advice, so all of them take polynomial time.
  have number {n : EncodingTask → ℕ} (le : ∀ a, n a ≤ a.size := by intro a; unfold EncodingTask.size; omega) :=
    eventually_ptime_of_le le
  have circuit {X Y : Type} [Bits X] [Bits Y] {f : X → Y} {a : EncodingTask} (h : HasCirc f a.c) : HasCirc f a.size :=
    h.mono (by unfold EncodingTask.size; omega)
  have hσ := number (n := EncodingTask.σ)
  have ho := number (n := EncodingTask.o)
  have hn := number (n := EncodingTask.n)
  obtain ⟨e, small, ⟨⟨hσ, ho, hn⟩, hd, hl⟩, next, out, step⟩ := exists_smallAdvice
    (((hσ.and (ho.and hn)).and ((number (n := EncodingTask.d)).and (number (n := EncodingTask.l)))).and
    ((eventually_ptime_of_hasCirc (fun a => circuit a.next) (hσ.mono fun _ h => ⟨.cube h, by ptime⟩)).and
    ((eventually_ptime_of_hasCirc (fun a => circuit a.out) ((hσ.and ho).mono fun _ h => ⟨.cube h.1, .cube h.2⟩)).and
    (eventually_ptime_of_hasCirc (fun a => circuit a.step) (hn.mono fun _ h => ⟨.cube h, by ptime⟩)))))
  -- The polynomial-time theorem says how many gates `c` the obfuscator has to handle.
  obtain ⟨c, hc, encode⟩ := Pass.exists_encoding hn step hσ ho hd hl (P := EncodingTask.P) ⟨by ptime, out⟩
  obtain ⟨k₀, hk₀⟩ := (hc.pull_of_size id small).exists_le_pow fun a => Nat.le_add_left ..
  -- A longer code `e'` holds the obfuscator as well.
  have le_size (a : TaskWithObfuscator) : a.task.size ≤ a.size :=
    a.large.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have two (a : TaskWithObfuscator) : 2 ≤ a.size := (Nat.le_add_left ..).trans (le_size a)
  have number {n : TaskWithObfuscator → ℕ} (le : ∀ a, n a ≤ a.size := by
    intro a; have := a.large; have := a.few; unfold TaskWithObfuscator.size EncodingTask.size at *; omega) :=
      eventually_ptime_of_le le
  have hs := number (n := TaskWithObfuscator.s)
  have hr := number (n := TaskWithObfuscator.r)
  have hb := number (n := TaskWithObfuscator.b)
  have hl' := number (n := fun a => a.task.l)
  have task : ∀ᶠ e' in richAdvice TaskWithObfuscator.size, PTree e' fun a => e a.task := eventually_ptree
    (small.pull_of_size TaskWithObfuscator.task ((PTime.pbound PTree.self).of_le le_size).size_enc_nat)
  obtain ⟨e', small', ⟨⟨hφ, hs, hr, hb⟩, few⟩, hC, heval⟩ := exists_smallAdvice
    (((task.and (hs.and (hr.and hb))).and (number (n := fun a => 2 ^ a.task.l))).and
    ((eventually_uGates TaskWithObfuscator.C (fun a => by have := a.few; unfold TaskWithObfuscator.size; omega)
      ((hl'.and (hs.and (hr.and hb))).mono fun _ ⟨_, _, _, _⟩ => ⟨by ptime, by ptime⟩)).and
    (eventually_ptime_of_hasCirc (fun a => a.circ.mono (Nat.le_add_left ..))
      ((hl'.and (hs.and hb)).mono fun _ ⟨_, _, _⟩ => ⟨by ptime, by ptime⟩))))
  -- The encoding takes polynomial time in this code, so it has circuits of polynomial size.
  obtain ⟨r', b', B, hr', hb', ⟨enc, read⟩, X, hX, good⟩ :=
    encode TaskWithObfuscator.task hφ hs hr hb few.pbound hC heval
  have := hσ.pull _ hφ
  have := ho.pull _ hφ
  have := hd.pull _ hφ
  obtain ⟨T₁, h₁, enc⟩ := enc.hasCirc (f := fun a (p : _ × _) => (B a).enc p.1 p.2) (by ptime) (by ptime)
  obtain ⟨T₂, h₂, read⟩ := read.hasCirc (f := fun a (p : _ × _) => (B a).read p.1 p.2) (by ptime) (by ptime)
  obtain ⟨k₁, hk₁⟩ := (((((hr'.pbound.add hb'.pbound).add h₁).add h₂).add hX).pull_of_size id small').exists_le_pow two
  -- One exponent serves for all the bounds.
  refine ⟨k₀ + k₁, fun a large room correct => ?_⟩
  have bound := (hk₁ a).trans (Nat.pow_le_pow_right (by have := two a; omega) (Nat.le_add_left k₁ k₀))
  dsimp only [id] at bound
  obtain ⟨exact, hides⟩ := good a
    ((hk₀ _).trans ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right ..)).trans large)) room correct
  exact ⟨r' a, b' a, B a, by omega, (enc a).mono (by omega), (read a).mono (by omega), exact,
    fun S S' ε step indist size x x' z agree =>
      (hides S S' ε step indist (le_trans (by gcongr; omega) size) x x' z agree).mono le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) step.nonneg)⟩

/-- **A form of Theorem 14.10.** Let a perfectly correct obfuscator handle large enough circuits and be 8 (d + 1) times
smaller than its truth table. Then a tree program of depth `d` has a perfectly correct path-hiding encoding, whose size
and loss `X` are polynomial. -/
theorem exists_path_hiding_circuits : ∃ k, ∀ {St Out : Type} [Bits St] [AddCommGroup St] [LinearBits St] [Bits Out]
    [AddCommGroup Out] [LinearBits Out] {d l s r b n c M R S S' X : ℕ} {ε : ℝ} (P : Program St Out) (O : Obf l s r b)
    {G : V n → V n × F2}, HasCirc P.next c → HasCirc P.out c → Step n c S ε G → O.Errs 0 → O.Hides S ε → O.Sized M R →
    (len St + len Out + d + l + n + c + 2) ^ k ≤ s → 8 * (d + 1) * M ≤ 2 ^ l → X = (2 ^ l + s + R) ^ k →
    (S' + 1) * X ≤ S → ∃ (r' b' : ℕ) (B : Encoding St Out (V r') (V b') d), r' + b' ≤ X ∧
      HasCirc (fun p : St × V r' => B.enc p.1 p.2) X ∧ HasCirc (fun p : V b' × V d => B.read p.1 p.2) X ∧
      B.Correct P 0 ∧ B.Hiding P S' (X * ε) := by
  obtain ⟨k, h⟩ := exists_encoding_of_task
  refine ⟨k + 1, fun {St Out} _ _ _ _ _ _ d l s r b n c M R S S' X ε P O G next out step errs hides
    ⟨⟨g, maker, few⟩, reader⟩ large room hX size => ?_⟩
  -- Write the states and outputs as strings, and the obfuscator as a list of gates.
  obtain ⟨φ, hφ⟩ := exists_isRenaming St
  obtain ⟨ψ, hψ⟩ := exists_isRenaming Out
  obtain ⟨C, hC⟩ := hasCirc_iff_gates.1
    (maker.comp_proj (f := fun z : V (4 * (l + s + s) ^ 2 + r) => (left z, right z)) (by fun_prop))
  have run (x ρ) : (C.rename Sigma.fst fun j => ⟨j, ()⟩).run (Fin.append x ρ) = O.obf (x, ρ) := by
    rw [Gates.run_rename]
    simpa only [left_append, right_append] using! funext fun j => congrFun (hC (Fin.append x ρ)) ⟨j, ()⟩
  let a : TaskWithObfuscator := ⟨⟨_, _, d, l, n, c, P.recode φ ψ, G,
      IsProj.comp_circ (g := fun (y : F2 → St) b => φ (y b)) (by have := hφ.proj; fun_prop)
        (next.comp_proj hφ.proj_symm),
      hψ.proj.comp_circ (out.comp_proj hφ.proj_symm), step.circ⟩, s, r, b, g, R, C.rename Sigma.fst fun j => ⟨j, ()⟩,
    fun z => O.eval (left z, right z), reader.comp_proj (by fun_prop),
    (Nat.le_self_pow k.succ_ne_zero _).trans large, by nlinarith⟩
  -- Encode the renamed program.
  have grow : a.size ^ k ≤ X :=
    hX ▸ Nat.pow_le_pow_right (Nat.add_pos_left (Nat.add_pos_left (by positivity) _) _) k.le_succ
  obtain ⟨r', b', B, lens, enc, read, exact, hidden⟩ := h a
    ((Nat.pow_le_pow_right (Nat.succ_pos _) k.le_succ).trans large) (le_trans (by dsimp only [a]; gcongr; omega) room)
    fun x ρ z => funext fun j => by
      simp only [a, run, left_append, right_append]
      exact errs.eq x ρ z j
  -- Renaming back takes no gates.
  refine ⟨r', b', B.pullback φ ψ, lens.trans grow,
    (enc.comp_proj (f := fun p : St × V r' => (φ p.1, p.2)) (by have := hφ.proj; fun_prop)).mono grow,
    (hψ.proj_symm.comp_circ read).mono grow, Encoding.correct_pullback exact, fun x x' z agree => ?_⟩
  exact ((hidden S S' ε step.secure (by simpa only [a, run] using! hides) (le_trans (by gcongr) size)).pullback x x' z
    agree).mono le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 grow) step.secure.nonneg)

end Pke.Keys

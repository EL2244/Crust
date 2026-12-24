import PathHiding.FunctionalEncryption.Basic
import PathHiding.FunctionalEncryption.FromObfuscation.OneTime
import Shared.Cryptography.PublicKey.Obfuscation
import Shared.Probability.Birthday

/-!
# A functional encryption scheme from an obfuscator

The master key is the key of a puncturable pseudorandom function, which gives each nonce a one-time key. A ciphertext is a
random nonce and a sealed message. The key for `f` is an obfuscated program that opens a ciphertext and applies `f`.

The proof changes one message at a time. It punctures the master key at that message's nonce, and gives the programs a
fake verifier there. After that the programs compute the same functions for both messages.
-/

noncomputable section
namespace PathHiding.FunctionalEncryption
open Complexity Cryptography OneTime

variable {τ m n q s t c S : ℕ} {ε δ : ℝ} {K K' P : Type}

/-- Indistinguishable data stay so when they are wired into several obfuscated programs. -/
theorem indist_programs {X Y H W : Type} [Bits X] [Bits Y] [Bits H] [Bits W] [Bits P] {O : ProgramObfuscator X Y P}
    (hides : O.Hides s S ε) (cost : O.HasCost s t) {program : Fin m → H → X → Y}
    (small : ∀ i, HasCirc (Function.uncurry (program i)) s) {rest : H → W} (cheap : HasCirc rest c) {μ ν : Law H}
    (h : μ ≈[S + (m * t + c), δ] ν) :
    (μ.bind fun h => (Law.pi fun i => O.ofFunction (program i h)).map (·, rest h)) ≈[S, m * ε + δ + m * ε]
      ν.bind fun h => (Law.pi fun i => O.ofFunction (program i h)).map (·, rest h) := by
  choose C implements r _ g circ samples using fun i => cost (program i) (small i)
  have switch (π : Law H) : (π.bind fun h => law fun ρ : ∀ i, Str (r i) => (fun i => g i (h, ρ i), rest h)) ≈[S, m * ε]
      π.bind fun h => (Law.pi fun i => O.ofFunction (program i h)).map (·, rest h) := .bind π fun h => by
    have := Indist.pi fun i => hides.ofFunction (implements i h).1 (implements i h).2
    rw [funext fun i => samples i h, ← law_pi_eq_pi] at this
    exact (this.map_proj (IsProj.id.prodMk (.const (rest h)))).mono le_rfl (by simp)
  exact ((switch μ).symm.trans (Indist.bind_unif fun ρ => h.map (f := fun h => (fun i => g i (h, ρ i), rest h))
    ((HasCirc.pi_const fun i => (circ i).comp_proj (IsProj.id.prodMk (.const (ρ i)))).prodMk cheap) (by simp))).trans (switch ν)

abbrev Ciphertext (τ : ℕ) : Type := Str τ × Sealed τ

variable (O : ProgramObfuscator (Ciphertext τ) F2 P) (G : Str τ → Str τ × Str τ) (F : Puncturable K K' (Str τ) (Key τ))

/-- What the functional key for `f` computes. -/
def program (k : K) (f : Gates (Fin τ) Unit τ) (c : Ciphertext τ) : F2 := evaluate G f (verifier G (F.eval k c.1)) c.2

/-- The same from a key punctured at `r` and a verifier for that nonce. The third part of `h` is not read. -/
def puncturedProgram (r : Str τ) (f : Gates (Fin τ) Unit τ) (h : K' × Verifier τ × Sealed τ) (c : Ciphertext τ) : F2 :=
  evaluate G f (if c.1 = r then h.2.1 else verifier G (F.evalPunctured h.1 c.1)) c.2

theorem program_eq_puncturedProgram (k : K) (r : Str τ) (f : Gates (Fin τ) Unit τ) (c : Sealed τ) :
    program G F k f = puncturedProgram G F r f (F.puncture k r, verifier G (F.eval k r), c) := funext fun c' => by
  by_cases h : c'.1 = r
  · simp only [program, puncturedProgram, h, ite_true]
  · simp only [program, puncturedProgram, ite_eq_right h, F.correct k r _ h]

variable [Finite K] [Nonempty K]

/-- The scheme. `C (k, f)` is a circuit for `program k f`. -/
def ofObfuscator (C : K × Gates (Fin τ) Unit τ → Netlist (Idx (Ciphertext τ)) (Idx F2)) :
    FunctionalEncryption τ K P (Ciphertext τ) where
  setup := unif K
  keyGen k f := O.obf (C (k, f))
  enc k x := law fun r => (r, sealed (F.eval k r) x)
  dec := O.eval

/-- The attacker's view for fixed nonces `r`, with programs that depend only on their functions. -/
def idealView (f : Fin m → Gates (Fin τ) Unit τ) (r x : Fin n → Str τ) : Law ((Fin m → P) × (Fin n → Ciphertext τ)) :=
  (unif K).bind fun k => (Law.pi fun i => O.ofFunction (program G F k (f i))).map
    (·, fun j => (r j, sealed (F.eval k (r j)) (x j)))

/-- The sizes of the reductions, and the security that they need against attackers of size `q`. -/
structure Assumptions [Bits P] [Bits K'] (s t c q : ℕ) (ε : ℝ) : Prop where
  cost : O.HasCost s t
  program : ∀ r f, HasCirc (Function.uncurry (puncturedProgram G F r f)) s
  others : ∀ r x, HasCirc (fun k' => sealed (F.evalPunctured k' r) x) c
  challenge : ∀ x, HasCirc (fun u => (verifier G u, sealed u x)) c
  hides : O.Hides s q ε
  function : F.Secure (q + (q * t + q * c) + c) ε
  generator : Pseudorandom (law G) (q + (q * t + q * c)) ε
  long : 1 / 2 ^ τ ≤ ε

variable {O G F} {C : K × Gates (Fin τ) Unit τ → Netlist (Idx (Ciphertext τ)) (Idx F2)}

theorem ofObfuscator_correct (hC : ∀ p, (C p).1 ≤ s ∧ Implements (C p) (program G F p.1 p.2)) (correct : O.Correct s 0) :
    (ofObfuscator O F C).Correct := fun k _ f x p issued c encrypted => by
  obtain ⟨r, rfl⟩ := mem_support_law.1 encrypted
  have keeps : O.eval p = program G F k f := not_not.1 <|
    Law.pr_eq_zero_iff.1 ((correct _ _ (hC (k, f)).1 (hC (k, f)).2).antisymm (Law.pr_nonneg _ _)) p issued
  exact (congrFun keeps _).trans (evaluate_sealed G f _ x)

variable [Bits P] [Bits K'] (h : Assumptions O G F s t c q ε) {f : Fin m → Gates (Fin τ) Unit τ} {r x x' : Fin n → Str τ}
include h

theorem change_one_message (hm : m ≤ q) (hn : n ≤ q) (distinct : Function.Injective r) (j : Fin n)
    (agree : ∀ j' ≠ j, x' j' = x j') (same : ∀ i, (f i).run (x j) = (f i).run (x' j)) :
    idealView O G F f r x ≈[q, (4 * m + 3 * τ + 2) * ε] idealView O G F f r x' := by
  let rest (h : K' × Verifier τ × Sealed τ) (j' : Fin n) : Ciphertext τ :=
    (r j', if j' = j then h.2.2 else sealed (F.evalPunctured h.1 (r j')) (x j'))
  have cheap : HasCirc rest (n * c) := (HasCirc.pi_const (s := 0 + c) fun j' => (IsProj.const (r j')).hasCirc.prodMk <| by
    by_cases here : j' = j
    · simpa only [ite_eq_left here] using IsProj.id.snd.snd.hasCirc
    · simpa only [ite_eq_right here] using (h.others (r j') (x j')).comp_proj IsProj.id.fst).mono (by simp)
  let reduction (h : K' × Verifier τ × Sealed τ) :=
    (Law.pi fun i => O.ofFunction (puncturedProgram G F (r j) (f i) h)).map (·, rest h)
  let simulation (y : Str τ) :=
    (unif K).bind fun k => (unif (FakeCoins τ)).bind fun p => reduction (F.puncture k (r j), fake G p y, p.2)
  have simulate (y : Fin n → Str τ) (agree : ∀ j' ≠ j, y j' = x j') :
      idealView O G F f r y ≈[q, m * ε + (ε + τ * ε) + m * ε] simulation (y j) := by
    have punctured : idealView O G F f r y = (unif K).bind fun k =>
        reduction (F.puncture k (r j), verifier G (F.eval k (r j)), sealed (F.eval k (r j)) (y j)) := by
      refine congrArg (unif K).bind (funext fun k => ?_)
      simp only [reduction, ← program_eq_puncturedProgram]
      refine congrArg (fun w => Law.map _ (·, w)) (funext fun j' => ?_)
      by_cases here : j' = j
      · simp only [rest, here, ite_true]
      · simp only [rest, ite_eq_right here, F.correct k _ _ (distinct.ne here), agree j' here]
    have random := Indist.map (s' := q + (q * t + q * c)) (h.function (r j))
      ((IsProj.id.fst.hasCirc (s := 0)).prodMk ((h.challenge (y j)).comp_proj IsProj.id.snd)) (by omega)
    have faked := (indist_fake h.generator (y j)).prod_right (law fun k => F.puncture k (r j))
    rw [punctured]
    exact indist_programs h.hides h.cost (fun i => h.program (r j) (f i)) cheap ((random.trans faked).mono (by gcongr) le_rfl)
  have equal : simulation (x j) ≈[q, 0 + (unif (FakeCoins τ)).pr (Forgeable G)] simulation (x' j) := by
    refine Indist.bind _ fun k => Indist.bind_bad _ le_rfl fun p good => .of_eq ?_
    have programs (i : Fin m) : puncturedProgram G F (r j) (f i) (F.puncture k (r j), fake G p (x j), p.2) =
        puncturedProgram G F (r j) (f i) (F.puncture k (r j), fake G p (x' j), p.2) := funext fun c => by
      unfold puncturedProgram
      split_ifs
      exacts [evaluate_fake good (same i) _, rfl]
    simp only [reduction, programs, rest]
  refine (((simulate x fun _ _ => rfl).trans equal).trans (simulate x' agree).symm).mono le_rfl ?_
  linarith [pr_forgeable G, mul_le_mul_of_nonneg_left h.long (Nat.cast_nonneg τ)]

theorem change_all_messages (hm : m ≤ q) (hn : n ≤ q) (distinct : Function.Injective r)
    (same : ∀ i j, (f i).run (x j) = (f i).run (x' j)) :
    idealView O G F f r x ≈[q, n * ((4 * m + 3 * τ + 2) * ε)] idealView O G F f r x' := by
  have := Indist.chain (H := fun k => idealView O G F f r fun j => if j < k then x' j else x j) fun k (hk : k < n) =>
    change_one_message h hm hn distinct ⟨k, hk⟩
      (fun j ne => by simp only [show j.val < k + 1 ↔ j.val < k by have := Fin.val_ne_of_ne ne; simp only at this; omega])
      fun i => by simpa using same i _
  simpa using this

theorem ofObfuscator_secure (hC : ∀ p, (C p).1 ≤ s ∧ Implements (C p) (program G F p.1 p.2)) :
    (ofObfuscator O F C).Secure q ((2 * q + q * (4 * q + 3 * τ + 2) + q ^ 2 : ℕ) * ε) := fun m hm n hn f x x' same => by
  have nonneg : 0 ≤ ε := Indist.nonneg h.generator
  have ideal (y : Fin n → Str τ) :
      (ofObfuscator O F C).view f y ≈[q, m * ε] (unif (Fin n → Str τ)).bind fun r => idealView O G F f r y := by
    unfold idealView
    rw [Law.bind_comm]
    refine Indist.bind _ fun k => ?_
    have keys := Indist.pi fun i => h.hides.ofFunction (hC (k, f i)).1 (hC (k, f i)).2
    have nonces := law_pi_eq_pi fun j r => (r, sealed (F.eval k r) (y j))
    have order := (Law.pi fun i => O.ofFunction (program G F k (f i))).bind_comm (unif (Fin n → Str τ))
      fun p r => Law.pure (p, fun j => (r j, sealed (F.eval k (r j)) (y j)))
    exact ((keys.prod (.of_eq nonces.symm)).trans (.of_eq order)).mono le_rfl (by simp)
  have collision := pr_not_injective (ι := Fin n) (α := Str τ)
  rw [Fintype.card_fin, show (Fintype.card (Str τ) : ℝ) = 2 ^ τ by simp, ← mul_one_div] at collision
  refine (((ideal x).trans (Indist.bind_bad _ (bad := fun r => ¬Function.Injective r) (by positivity) fun r distinct =>
    change_all_messages h hm hn (not_not.1 distinct) same)).trans (ideal x').symm).mono le_rfl ?_
  calc _ ≤ (2 * m + n * (4 * m + 3 * τ + 2) + n ^ 2 : ℕ) * ε := by
        push_cast
        linarith [mul_le_mul_of_nonneg_left h.long (sq_nonneg (n : ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by gcongr)) nonneg

end PathHiding.FunctionalEncryption

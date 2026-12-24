import RefutingSat.Encryption.Juntas
import RefutingSat.Forger.Cipher

/-!
# A chain of ciphers (Lemma 8.8)

The forger's cipher reads a message that is polynomially longer than its key, and each bit of the message is a short sum
of juntas of the key. We encrypt the key with a smaller cipher of the same kind, and substitute. The number of bits that
a junta reads grows by a constant factor, and a constant number of such steps gives any polynomial stretch.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset

variable {T K Key Mid K' : Type} [Fintype T] [Fintype K] [Fintype Key] [Fintype K'] {k n m J out N d : ℕ}

variable (T K Key) in
/-- For messages of up to `out` bits there is a cipher whose ciphertext lists one sum of juntas for each bit. Decryption
evaluates them at the key. -/
def JuntaCipher (out N d : ℕ) : Prop :=
  ∀ (Out : Type) [Fintype Out], Fintype.card Out ≤ out →
    ∃ ideal : Law (Out → T → Junta K Key), IsCipher values ideal (budget N d) (1 / budget N d)

theorem JuntaCipher.mono {out' d' : ℕ} (h : JuntaCipher T K Key out N d) (shorter : out' ≤ out) (weaker : d' ≤ d) :
    JuntaCipher T K Key out' N d' := fun Out _ few =>
  (h Out (few.trans shorter)).imp fun _ cipher y => (cipher y).imp fun _ h => ⟨h.1, Alike.mono h.2 weaker⟩

/-- Sums of juntas are drawn together with a key, at which their values look uniform and independent of the juntas. -/
def IsGenerator {Out : Type} [Fintype Out] (N d : ℕ) (γ : Law ((Out → T → Junta K Key) × (Key → F2)))
    (ideal : Law (Out → T → Junta K Key)) : Prop :=
  Alike N d (γ.map fun c => (c.1, values c.1 c.2)) (ideal.prod (unif _))

/-- Encrypt a uniform message. -/
theorem JuntaCipher.exists_generator (h : JuntaCipher T K Key out N d) (Out : Type) [Fintype Out]
    (few : Fintype.card Out ≤ out) : ∃ (γ : Law ((Out → T → Junta K Key) × (Key → F2))) (ideal : _),
      IsGenerator N d γ ideal := by
  obtain ⟨ideal, cipher⟩ := h Out few
  choose μ correct hides using cipher
  refine ⟨(unif _).bind μ, ideal, (Alike.bind (unif (Out → F2)) fun y _ =>
    (hides y).map_proj (f := fun F => (F, y)) (IsProj.id.prodMk (.const y))).congr ?_ (Law.bind_comm ..)⟩
  rw [Law.bind_map]
  exact Law.bind_congr _ fun y => (μ y).map_congr_support fun c mem => by rw [correct y c mem]

/-- A message that is no longer than the key can be the key. -/
theorem juntaCipher_self : JuntaCipher Unit Unit Key (Fintype.card Key) N d := by
  intro Out _ few
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le few
  let F : Out → Unit → Junta Unit Key := fun a _ => ⟨fun _ => e a, (· ())⟩
  refine ⟨Law.pure F, fun y => ⟨Law.pure (F, Function.extend e y 0), fun c mem => funext fun a => ?_,
    (Indist.refl _).mono le_rfl (by positivity)⟩⟩
  rw [Law.support_pure, mem_singleton] at mem
  simp [mem, values, Junta.eval, F, e.injective.extend_apply]

variable [Nonempty T]

/-- One of the juntas that arise when sums of juntas are substituted for the arguments of `table`. -/
def Junta.substitute (table : (K' → F2) → F2) (choice : K' → T) (inner : K' → Junta K Key) : Junta (K' × K) Key where
  reads p := (inner p.1).reads p.2
  table u := part table choice fun l => (inner l).table fun i => u (l, i)

theorem Junta.sum_substitute [DecidableEq K'] (j : Junta K' Mid) (F : Mid → T → Junta K Key) (x : Key → F2) :
    ∑ choice : K' → T, (substitute j.table choice fun l => F (j.reads l) (choice l)).eval x = j.eval (values F x) :=
  sum_part j.table fun l t => (F (j.reads l) t).eval x

/-- The star of a clause in the turn `t` reads the flag of that turn and `k` variables. -/
def starJunta (t : Fin J) (C : Clause k n) : Junta (Option (Fin k)) (Fin J × Option (Fin k × Fin n)) where
  reads o := (t, o.map fun l => (l, (C l).1))
  table u := truth (Distinct C) * u none * ∏ l, (u (some l) + (C l).2 + 1)

/-- One link of the chain. -/
theorem JuntaCipher.step [NeZero n] (inner : JuntaCipher T K Key out N (d + 2))
    (outer : IsCipher decrypt (unif (Fin J → Formula k n m)) (budget N (d + 2)) (1 / budget N (d + 2)))
    (fits : J * (k * n + 1) ≤ out) (deep : k + 2 ≤ d) (few_variables : n ≤ N)
    (few_juntas : juntaCount (Fintype.card K) (Fintype.card Key) ≤ N) :
    JuntaCipher (Fin J × (Option (Fin k) → T)) (Option (Fin k) × K) Key m N d := by
  intro Out _ few
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (few.trans (Fintype.card_fin m).ge)
  obtain ⟨ideal, cipher⟩ := inner (Fin J × Option (Fin k × Fin n)) (by simpa using fits)
  choose ν correct hides using cipher
  let compose (p : (Fin J → Formula k n m) × (Fin J × Option (Fin k × Fin n) → T → Junta K Key)) (a : Out)
      (t : Fin J × (Option (Fin k) → T)) :=
    Junta.substitute (starJunta t.1 (p.1 t.1 (e a))).table t.2 fun l =>
      p.2 ((starJunta t.1 (p.1 t.1 (e a))).reads l) (t.2 l)
  have easy : Bitwise N (k + 2) compose := by
    refine .pi fun a => .pi fun t => Easy.bitwise ?_
    have read (l) : IsProj fun p : (Fin J → Formula k n m) × (Fin J × Option (Fin k × Fin n) → T → Junta K Key) =>
        p.1 t.1 (e a) l := by fun_prop
    have clause := Easy.tuple fun l => (Easy.fin (d := 0) (read l).fst few_variables).pair (.bit (read l).snd)
    refine (clause.mono (d := k + 1) (by simp; omega)).bind
      (g := fun C p => Junta.substitute (starJunta t.1 C).table t.2 fun l => p.2 ((starJunta t.1 C).reads l) (t.2 l))
      fun C => Easy.map ?_ (Junta.substitute (starJunta t.1 C).table t.2)
    exact (Easy.tuple fun l => Easy.junta (d := 0) (by fun_prop) few_juntas).mono (by simp)
  refine ⟨((unif _).prod ideal).map compose, fun y => ?_⟩
  obtain ⟨μ, reads, looks⟩ := outer (Function.extend e y 0)
  refine ⟨μ.bind fun c => (ν (Function.uncurry c.2)).map fun i => (compose (c.1, i.1), i.2), fun c mem => ?_, ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map] at mem
    obtain ⟨c, hc, i, hi, rfl⟩ := mem
    funext a
    rw [← e.injective.extend_apply y 0 a, ← reads c hc, values, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ((starJunta t (c.1 t (e a))).sum_substitute i.1 i.2).trans ?_
    rw [correct _ i hi]
    rfl
  · exact (Alike.of_steps (n := 2) (by omega) ((Indist.pair μ looks fun c => hides (Function.uncurry c.2)).mono le_rfl
      (by push_cast; linarith))).map easy.mono

variable (Key) in
/-- There is such a cipher with at most `terms` juntas for each bit, which read at most `reads` bits of the key. -/
def HasJuntaCipher (out terms reads N d : ℕ) : Prop :=
  ∃ (T K : Type) (_ : Fintype T) (_ : Fintype K) (_ : Nonempty T),
    Fintype.card T ≤ terms ∧ Fintype.card K ≤ reads ∧ JuntaCipher T K Key out N d

/-- **The chain.** With formulas of `n ^ (1 + 1 / D)` clauses, `2 D + 1` links square the length of the message. -/
theorem hasJuntaCipher_chain {D q e r : ℕ} (pos : 0 < D) (links : (2 * D + 1) * e = r) (deep : k + 2 ≤ d)
    (turns : 0 < J) (few_turns : (k + 1) * J ≤ 2 ^ q) (few_outputs : 2 ^ ((2 * D + 1) * (2 ^ e * q)) ≤ N)
    (few_juntas : juntaCount (2 ^ (k * r)) (2 ^ ((2 * D + 1) * q)) ≤ N)
    (ciphers : ∀ v m, q ≤ v → 2 ^ v ≤ N → m ≤ N → m ≤ 2 ^ (v + v / D) → ∀ d' ≤ d + 2 * r,
      IsCipher decrypt (unif (Fin J → Formula k (2 ^ v) m)) (budget N d') (1 / budget N d')) :
    HasJuntaCipher (Fin (2 ^ ((2 * D + 1) * q))) (2 ^ ((2 * D + 1) * (2 ^ e * q))) (J ^ (k + 2) ^ r)
      (2 ^ (k * r)) N d := by
  -- After `i` links, messages have `2 ^ w` bits.
  let Reached (i w : ℕ) := i ≤ r → 2 ^ w ≤ N →
    HasJuntaCipher (Fin (2 ^ ((2 * D + 1) * q))) (2 ^ w) (J ^ (k + 2) ^ i) (2 ^ (k * i)) N (d + 2 * (r - i))
  have link (i v p) (large : q ≤ p) (dense : 2 * D * p ≤ v) (h : Reached i (v + p)) : Reached (i + 1) (v + p + p) := by
    intro few small
    have below (u) (le : u ≤ v + p + p) : 2 ^ u ≤ N := (Nat.pow_le_pow_right two_pos le).trans small
    obtain ⟨T, K, _, _, _, terms, reads, inner⟩ := h (by omega) (below _ (by omega))
    rw [show d + 2 * (r - i) = d + 2 * (r - (i + 1)) + 2 by omega] at inner
    have terms' : J * Fintype.card T ^ (k + 1) ≤ J ^ (k + 2) ^ (i + 1) := by
      rw [pow_succ (k + 2), pow_mul, pow_succ' _ (k + 1)]
      exact Nat.mul_le_mul (Nat.le_self_pow (by positivity) J) (Nat.pow_le_pow_left terms _)
    have reads' : (k + 1) * Fintype.card K ≤ 2 ^ (k * (i + 1)) := by
      rw [mul_add_one k, add_comm (k * i), pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self reads
    have gain : 2 * p ≤ v / D := (Nat.le_div_iff_mul_le pos).2 (by linarith)
    refine ⟨_, _, inferInstance, inferInstance, ⟨(⟨0, turns⟩, fun _ => Classical.arbitrary T)⟩, ?_, ?_,
      inner.step (ciphers v _ (by nlinarith) (below _ (by omega)) small (Nat.pow_le_pow_right two_pos (by omega)) _
        (by omega)) ?_ (by omega) (below _ (by omega)) ?_⟩
    · simpa using terms'
    · simpa using reads'
    · have := few_turns.trans (Nat.pow_le_pow_right two_pos large)
      rw [pow_add]
      linarith [Nat.mul_le_mul_left (2 ^ v) this, Nat.le_mul_of_pos_right J (Nat.two_pow_pos v)]
    · rw [Fintype.card_fin]
      exact (juntaCount_mono (Nat.two_pow_pos _)
        (reads.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k (by omega))))).trans few_juntas
  have several (i p) (large : q ≤ p) (h : Reached i ((2 * D + 1) * p)) (s) : Reached (i + s) ((2 * D + s) * p + p) := by
    induction s with
    | zero => rwa [add_one_mul] at h
    | succ s ih =>
      rw [← add_assoc (2 * D), add_one_mul]
      exact link _ _ p large (Nat.mul_le_mul_right p (by omega)) ih
  have squares (s) : Reached ((2 * D + 1) * s) ((2 * D + 1) * (2 ^ s * q)) := by
    induction s with
    | zero =>
      exact fun _ _ => ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, Nat.one_le_pow _ _ turns, by simp,
        by simpa using juntaCipher_self (Key := Fin (2 ^ ((2 * D + 1) * q)))⟩
    | succ s ih =>
      have := several _ _ (Nat.le_mul_of_pos_left q (Nat.two_pow_pos s)) ih (2 * D + 1)
      rwa [show (2 * D + (2 * D + 1)) * (2 ^ s * q) + 2 ^ s * q = (2 * D + 1) * (2 ^ (s + 1) * q) by ring] at this
  simpa [links] using squares e links.le few_outputs

end RefutingSat

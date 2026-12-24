import Shared.Complexity.Computability.Minsky
import Shared.Cryptography.Exponential
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Conversions
import Shared.Cryptography.PublicKey.Guessing
import Shared.Cryptography.PublicKey.Notions
import Shared.Cryptography.PublicKey.ProtocolOperations
import Shared.Cryptography.Sanity

/-!
# Encryption: correctness, passive security and efficiency

Tests of `Encryption.Correct`, `CorrectForMostKeys`, `Hides`, `CPA`, `HasSize`, `IsEfficient` and `EncryptionExists`.
ElGamal fits the definitions, and schemes with recoverable or fixed keys fail them. For long messages the notions that fix
the message before the key are weaker than those that do not. A scheme without keys shows at which sizes and lengths
security says nothing.
-/

noncomputable section
namespace Cryptography.Sanity.EncryptionChosenPlaintext
open Complexity Filter Shared

variable {PK SK M C X : Type} {S T : ℕ} {ε δ : ℝ}

/-! ## Correctness -/

/-- Error 0 is perfect correctness: every key pair that can occur decrypts every ciphertext that can occur. -/
theorem correct_zero_iff (E : Encryption PK SK M C) :
    E.Correct 0 ↔ ∀ k ∈ E.gen.support, ∀ m, ∀ c ∈ (E.enc k.1 m).support, E.dec k.2 c = some m := by
  have nonneg (m : M) (k : PK × SK) : 0 ≤ E.error k m := Law.pr_nonneg _ _
  have zero (k : PK × SK) (m : M) : E.error k m = 0 ↔ ∀ c ∈ (E.enc k.1 m).support, E.dec k.2 c = some m := by
    simp only [Encryption.error, Law.pr_eq_zero_iff, not_not]
  refine ⟨fun h k hk m => (zero k m).1 ?_, fun h m => ?_⟩
  · exact (E.gen.ex_eq_zero_iff (nonneg m)).1 (le_antisymm (h m) (E.gen.ex_nonneg _ (nonneg m))) k hk
  · exact ((E.gen.ex_eq_zero_iff (nonneg m)).2 fun k hk => (zero k m).2 (h k hk m)).le

/-- At error 0 the two notions of correctness agree. -/
theorem correctForMostKeys_zero_iff (E : Encryption PK SK M C) : E.CorrectForMostKeys 0 ↔ E.Correct 0 := by
  refine ⟨fun h => h.correct, fun h => (Law.pr_eq_zero_iff.2 fun k hk ⟨m, errs⟩ => errs ?_).le⟩
  exact Law.pr_eq_zero_iff.2 fun c hc wrong => wrong ((correct_zero_iff E).1 h k hk m c hc)

/-- For one bit the order does not matter: a message that is chosen for the key at most doubles the error. -/
theorem correct_worst_bit {E : Encryption PK SK F2 C} (h : E.Correct δ) :
    (E.gen.ex fun k => max (E.error k 0) (E.error k 1)) ≤ 2 * δ := by
  have : (E.gen.ex fun k => max (E.error k 0) (E.error k 1)) ≤ E.gen.ex fun k => E.error k 0 + E.error k 1 :=
    E.gen.ex_mono fun k => max_le (le_add_of_nonneg_right (Law.pr_nonneg _ _)) (le_add_of_nonneg_left (Law.pr_nonneg _ _))
  rw [Law.ex_add] at this
  linarith [h 0, h 1]

/-- A scheme for one bit whose ciphertexts do not depend on the message has an error of at least `1 / 2`. -/
theorem half_le_error_of_constant {E : Encryption PK SK F2 C} (same : ∀ pk, E.enc pk 0 = E.enc pk 1)
    (correct : E.Correct δ) : 1 / 2 ≤ δ := by
  have both (k : PK × SK) : 1 ≤ E.error k 0 + E.error k 1 := by
    rw [Encryption.error, Encryption.error, same, ← (E.enc k.1 1).pr_true]
    exact Law.pr_le_add _ fun c _ => by
      by_contra none
      simp only [not_or, not_not] at none
      exact absurd (none.1.symm.trans none.2) (by decide)
  have := E.gen.const_le_ex both
  rw [Law.ex_add] at this
  linarith [correct 0, correct 1]

/-! ## Security against chosen plaintexts -/

section
variable [Bits PK] [Bits C]

/-- The bit that a decryption returns, with 0 for a rejection, is a wire. -/
theorem isProj_getD : IsProj fun o : Option F2 => o.getD 0 := fun _ =>
  .inl ⟨.inr (), funext fun o => by cases o <;> rfl⟩

/-- How much more often `sk` decrypts to 1 from an encryption of 1 than from an encryption of 0. -/
def gap (E : Encryption PK SK F2 C) (pk : PK) (sk : SK) : ℝ :=
  ((E.enc pk 1).pr fun c => (E.dec sk c).getD 0 = 1) - (E.enc pk 0).pr fun c => (E.dec sk c).getD 0 = 1

omit [Bits PK] [Bits C] in
/-- In a correct scheme the right key has an average gap of at least `1 - 2 δ`. -/
theorem le_gap {E : Encryption PK SK F2 C} (h : E.Correct δ) : 1 - 2 * δ ≤ E.gen.ex fun k => gap E k.1 k.2 := by
  have each (k : PK × SK) : 1 - E.error k 1 - E.error k 0 ≤ gap E k.1 k.2 := by
    have one : 1 - E.error k 1 ≤ (E.enc k.1 1).pr fun c => (E.dec k.2 c).getD 0 = 1 := by
      rw [Encryption.error, ← Law.pr_not]
      exact Law.pr_mono _ fun c right => by rw [not_not.1 right]; rfl
    have zero : ((E.enc k.1 0).pr fun c => (E.dec k.2 c).getD 0 = 1) ≤ E.error k 0 :=
      Law.pr_mono _ fun c wrong right => by rw [right] at wrong; exact absurd wrong (by decide)
    rw [gap]
    linarith
  have := E.gen.ex_mono each
  rw [Law.ex_sub, Law.ex_sub, Law.ex_const] at this
  linarith [h 0, h 1]

/-- An attacker who decrypts with a key of its own choice has that key's gap as its advantage. -/
theorem gap_le {E : Encryption PK SK F2 C} (h : E.Hides S ε) {f : PK → SK}
    (circ : HasCirc (fun p : PK × C => E.dec (f p.1) p.2) S) : (E.gen.ex fun k => gap E k.1 (f k.1)) ≤ ε := by
  have := h 1 0 _ (isProj_getD.comp_circ circ)
  simp only [Encryption.view, Law.pr_bind, Law.pr_map, ← Law.ex_sub] at this
  exact (le_abs_self _).trans this

/-- **Key recovery breaks a scheme.** If `S` gates find the secret key from the public key and `T` gates decrypt, then
`S + T` gates have advantage `1 - 2 δ`. With `S = 0`: a key generator without coins gives no security. -/
theorem broken_of_key_recovery [Bits SK] {E : Encryption PK SK F2 C} (correct : E.Correct δ) {f : PK → SK}
    (hf : HasCirc f S) (finds : ∀ k ∈ E.gen.support, f k.1 = k.2) (dec : HasCirc (Function.uncurry E.dec) T)
    (h : E.Hides (S + T) ε) : 1 - 2 * δ ≤ ε := by
  refine (le_gap correct).trans (le_trans (E.gen.ex_congr_support fun k hk => by rw [finds k hk]).le (gap_le h (f := f) ?_))
  exact (dec.comp ((hf.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono (by omega)

/-- A scheme of size `T` whose keys are fixed in advance is broken at size `T`: what is wired into the honest circuits is
no secret. -/
theorem broken_of_fixed_keys [Bits SK] {E : Encryption PK SK F2 C} (size : E.HasSize T) {k : PK × SK}
    (fixed : E.gen = .pure k) (correct : E.Correct δ) (h : E.Hides T ε) : 1 - 2 * δ ≤ ε :=
  broken_of_key_recovery correct (f := fun _ => k.2) (S := 0) (IsProj.const _).hasCirc
    (fun k' hk => by rw [fixed, Law.support_pure, Finset.mem_singleton] at hk; rw [hk]) size.dec (by rwa [zero_add])

/-- **No scheme is secure against every size.** A circuit that holds a table has advantage `1 - 2 δ`. -/
theorem broken_by_table [Fintype PK] [Fintype C] [Faithful PK] [Faithful C] {E : Encryption PK SK F2 C}
    (correct : E.Correct δ) (h : E.Hides (Fintype.card (PK × C) * (len (PK × C) + 4)) ε) : 1 - 2 * δ ≤ ε := by
  choose best _ isBest using fun pk => E.gen.support.exists_max_image (fun k => gap E pk k.2) E.gen.support_nonempty
  refine (le_gap correct).trans (le_trans (E.gen.ex_mono_support fun k hk => isBest k.1 k hk)
    (gap_le h (f := fun pk => (best pk).2) ((HasCirc.table _).mono (by simp))))

/-- `CPA` covers the textbook game, in which the first stage passes a state to the second. -/
theorem two_stages [Bits M] [Bits X] {E : Encryption PK SK M C} (h : E.CPA (S + T) ε) {choose : PK → (F2 → M) × X}
    {guess : X × C → F2} (first : HasCirc choose S) (second : HasCirc guess T) :
    |(E.ccaGame (fun _ => choose) (fun _ => guess) 0).pr (· = 1) -
      (E.ccaGame (fun _ => choose) (fun _ => guess) 1).pr (· = 1)| ≤ ε := by
  have message (b : F2) : HasCirc (fun pk => (choose pk).1 b) (S + T) :=
    (((IsProj.apply b).comp IsProj.id.fst).comp_circ first).mono (by omega)
  have test : HasCirc (fun p : PK × C => guess ((choose p.1).2, p.2)) (S + T) :=
    (second.comp (((IsProj.id.snd.comp_circ first).comp_proj IsProj.id.fst).prodMk
      (IsProj.id.snd.hasCirc (s := 0)))).mono (by omega)
  exact h _ _ (message 0) (message 1) _ test

end

/-- An advantage is a difference of two probabilities. It is twice the advantage over `1/2` in guessing the bit. -/
theorem advantage_eq_twice (game : F2 → Law F2) :
    |(game 0).pr (· = 1) - (game 1).pr (· = 1)| = 2 * |((unif F2).ex fun b => (game b).pr (· = b)) - 1 / 2| := by
  have flip : (game 0).pr (· = 0) = 1 - (game 0).pr (· = 1) := by
    rw [← Law.pr_not]
    exact Law.pr_congr _ (by decide)
  rw [ex_unif_F2, flip, abs_sub_comm, ← abs_two, ← abs_mul]
  congr 1
  ring

/-! ## A textbook scheme -/

section ElGamal
variable {G : Type} [CommGroup G] (g : G) (q : ℕ) [NeZero q]

/-- The scheme of ElGamal, with exponents below `q`. -/
def elGamal : Encryption G (Fin q) G (G × G) where
  gen := law fun x => (g ^ x.val, x)
  enc h m := law fun y : Fin q => (g ^ y.val, h ^ y.val * m)
  dec x c := some (c.2 / c.1 ^ x.val)

/-- ElGamal never errs. -/
theorem elGamal_correct : (elGamal g q).CorrectForMostKeys 0 := by
  refine ((unif (Fin q)).pr_eq_zero fun x ⟨m, wrong⟩ => wrong ((unif (Fin q)).pr_eq_zero fun y ne => ne ?_)).le
  refine congrArg some ?_
  show (g ^ x.val) ^ y.val * m / (g ^ y.val) ^ x.val = m
  rw [← pow_mul, ← pow_mul, mul_comm y.val, mul_div_cancel_left]

/-- The tuple of Diffie and Hellman. -/
def diffieHellmanTuple : Law ((G × G) × G) :=
  law fun p : Fin q × Fin q => ((g ^ p.1.val, g ^ p.2.val), g ^ (p.1.val * p.2.val))

/-- ElGamal hides fixed messages under the decisional Diffie–Hellman assumption. -/
theorem elGamal_hides [Finite G] [Bits G] (ddh : PseudorandomGiven (diffieHellmanTuple g q) (S + T) ε)
    (mul : ∀ m : G, HasCirc (· * m) T) : (elGamal g q).Hides S (ε + ε) := by
  let mask (m : G) (p : (G × G) × G) : G × G × G := (p.1.1, p.1.2, p.2 * m)
  have circ (m : G) : HasCirc (mask m) T :=
    ((IsProj.id.fst.fst.hasCirc (s := 0)).prodMk ((IsProj.id.fst.snd.hasCirc (s := 0)).prodMk
      ((mul m).comp_proj IsProj.id.snd))).mono (by omega)
  have real (m : G) : ((elGamal g q).view fun _ => m) = (diffieHellmanTuple g q).map (mask m) := by
    rw [diffieHellmanTuple, law_map, law_prod]
    simp only [Encryption.view, elGamal, law_bind, law_map]
    exact Law.bind_congr _ fun x => law_congr fun y => by simp [mask, pow_mul]
  have ideal (m : G) : (((diffieHellmanTuple g q).map Prod.fst).prod (unif G)).map (mask m) =
      (((diffieHellmanTuple g q).map Prod.fst).prod (unif G)).map (mask 1) :=
    Law.bind_congr ((diffieHellmanTuple g q).map Prod.fst) (f := fun v => law fun u => (v.1, v.2, u * m))
      (g := fun v => law fun u => (v.1, v.2, u * 1)) fun v => (law_comp (law_mul_right m) fun u => (v.1, v.2, u)).trans
        (law_comp (law_mul_right 1) fun u => (v.1, v.2, u)).symm
  intro m m'
  rw [real, real]
  have left := Indist.map ddh (circ m) le_rfl
  have right := Indist.map ddh (circ m') le_rfl
  rw [ideal] at left right
  exact left.trans right.symm

end ElGamal

/-! ## Messages that depend on the key -/

section Marked
variable [Fintype M] [Nonempty M] [DecidableEq M]

/-- The public key names a random message `r`, and a ciphertext shows whether it holds `r`. -/
def marked (E : Encryption PK SK M C) : Encryption (PK × M) SK M (C × F2) where
  gen := E.gen.bind fun k => law fun r : M => ((k.1, r), k.2)
  enc pk m := (E.enc pk.1 m).map fun c => (c, if m = pk.2 then 1 else 0)
  dec sk c := E.dec sk c.1

/-- The mark does not affect decryption. -/
theorem marked_correct {E : Encryption PK SK M C} (h : E.Correct δ) : (marked E).Correct δ := fun m =>
  le_trans (E.gen.ex_congr fun k => (unif M).ex_const (E.error k m)).le (h m)

/-- The marked scheme still hides any two fixed messages, with a loss of 2 over the number of messages. -/
theorem marked_hides [Bits PK] [Bits C] [Bits M] {E : Encryption PK SK M C} (h : E.Hides S ε) :
    (marked E).Hides S (1 / Fintype.card M + ε + 1 / Fintype.card M) := by
  let plain (m : M) : Law ((PK × M) × C × F2) :=
    (unif M).bind fun r => (E.view fun _ => m).map fun v => ((v.1, r), v.2, 0)
  have near (m : M) : Close (1 / Fintype.card M) ((marked E).view fun _ => m) (plain m) := by
    have swap : ((marked E).view fun _ => m) =
        (unif M).bind fun r => (E.view fun _ => m).map fun v => ((v.1, r), v.2, if m = r then 1 else 0) :=
      E.gen.bind_comm (unif M) fun k r => (E.enc k.1 m).map fun c => ((k.1, r), c, if m = r then (1 : F2) else 0)
    rw [swap, ← pr_unif_eq m]
    exact Close.of_bad _ fun r ne => by rw [ite_eq_right (Ne.symm ne)]
  exact fun m m' => ((near m).indist.trans (Indist.bind _ fun r => (h m m').map_proj (by fun_prop))).trans
    (near m').symm.indist

/-- **For long messages, `Hides` is weaker than `CPA`.** An attacker without gates breaks the marked scheme by choosing a
message after it has seen the key. -/
theorem marked_not_cpa [Bits PK] [Bits C] [Bits M] {E : Encryption PK SK M C} (h : (marked E).CPA 0 ε) :
    1 - 1 / Fintype.card M ≤ ε := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have close := h Prod.snd (fun _ => m₀) IsProj.id.snd.hasCirc (IsProj.const _).hasCirc (fun v => v.2.2)
    IsProj.id.snd.snd.hasCirc
  have named : (((marked E).view Prod.snd).pr fun v => v.2.2 = 1) = 1 := by
    simp [marked, Encryption.view]
  have fixed : (((marked E).view fun _ => m₀).pr fun v => v.2.2 = 1) = 1 / Fintype.card M := by
    refine (E.gen.ex_congr fun k => ?_).trans (E.gen.ex_const _)
    rw [← pr_unif_eq m₀, Law.pr_eq]
    refine (unif M).ex_congr fun r => ?_
    by_cases eq : r = m₀ <;> simp [marked, eq, eq_comm (a := m₀)]
  rw [named, fixed] at close
  exact (le_abs_self _).trans close

/-- The keys name a random message `r`, which decryption refuses to output. -/
def spoiled (E : Encryption PK SK M C) : Encryption (PK × M) (SK × M) M C where
  gen := E.gen.bind fun k => law fun r : M => ((k.1, r), k.2, r)
  enc pk := E.enc pk.1
  dec sk c := (E.dec sk.1 c).filter (· ≠ sk.2)

/-- The spoiled scheme is nearly as correct on each fixed message. -/
theorem spoiled_correct {E : Encryption PK SK M C} (h : E.Correct δ) : (spoiled E).Correct (δ + 1 / Fintype.card M) := by
  intro m
  have each (k : PK × SK) : ((unif M).ex fun r => (spoiled E).error ((k.1, r), k.2, r) m) ≤ E.error k m + 1 / Fintype.card M := by
    rw [← pr_unif_eq m]
    exact Law.ex_le_add_pr _ (Law.pr_nonneg _ _) (fun _ => Law.pr_le_one _ _) fun r ne =>
      Law.pr_mono _ fun c wrong right => wrong (by simp [spoiled, right, Ne.symm ne])
  have := E.gen.ex_mono each
  rw [Law.ex_add, Law.ex_const] at this
  exact this.trans (add_le_add (h m) le_rfl)

/-- **For long messages, `Correct` says nothing about a message that depends on the key.** Every key of the spoiled scheme
fails, always, on a message that its public part names. -/
theorem spoiled_fails (E : Encryption PK SK M C) :
    ∀ k ∈ (spoiled E).gen.support, (spoiled E).error k k.1.2 = 1 := by
  intro k hk
  obtain ⟨k, -, r, rfl⟩ : ∃ k' ∈ E.gen.support, ∃ r, ((k'.1, r), k'.2, r) = k := by simpa [spoiled] using hk
  exact Law.pr_eq_one _ fun c => by simp [spoiled]

/-- The spoiled scheme has no key free of errors, so `CorrectForMostKeys` is stronger than `Correct`. -/
theorem spoiled_not_correctForMostKeys {E : Encryption PK SK M C} (h : (spoiled E).CorrectForMostKeys δ) : 1 ≤ δ :=
  (Law.pr_eq_one_iff.2 fun k hk => ⟨_, (spoiled_fails E k hk).trans_ne one_ne_zero⟩).ge.trans h

end Marked

/-! ## Efficiency -/

/-- An efficient scheme for bits has keys and ciphertexts of polynomial length, and these lengths carry no advice. -/
theorem lengths_of_isEfficient {p s c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))}
    (h : Encryption.IsEfficient E) : PolyTime p ∧ PolyTime s ∧ PolyTime c := by
  obtain ⟨k, hk, -⟩ := (samplable_iff.1 h.gen).exists_ptime
  exact ⟨polyTime_iff_ptime.2 (PSample.pure hk.fst).length, polyTime_iff_ptime.2 (PSample.pure hk.snd).length,
    polyTime_iff_ptime.2 (h.enc.call₂ .self hk.fst (.const 0)).length⟩

/-- An efficient scheme on strings has circuits, keys and ciphertexts of polynomial size. -/
theorem hasSize_of_isEfficient {p s c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))}
    (h : Encryption.IsEfficient E) : ∃ t, PolyBounded t ∧ ∀ n, (E n).HasSize (t n) := by
  obtain ⟨k, hk, -⟩ := (samplable_iff.1 h.gen).exists_ptime
  have hp : PTime enc p := (PSample.pure hk.fst).length
  have hs : PTime enc s := (PSample.pure hk.snd).length
  have hc : PTime enc c := (h.enc.call₂ .self hk.fst (.const 0)).length
  have gen : PPT fun n (_ : Str 0) => (E n).gen := by efficient [h.gen.call]
  obtain ⟨t₁, h₁, gen⟩ := gen.hasRandomCirc
  obtain ⟨t₂, h₂, enc⟩ := h.enc.hasRandomCirc
  obtain ⟨t₃, h₃, dec⟩ := h.dec.polySize
  refine ⟨_, ((((h₁.add h₂).add h₃).add (polyBounded_of_pbound hp.pbound)).add
    (polyBounded_of_pbound hs.pbound)).add (polyBounded_of_pbound hc.pbound), fun n => ⟨?_, (enc n).mono (by omega),
      (dec n).mono (by omega), by simp; omega, by simp; omega, by simp⟩⟩
  obtain ⟨r, hr, g, circ, eq⟩ := gen n
  exact ⟨r, by omega, fun x => g (0, x.2), (circ.comp_proj (by fun_prop)).mono (by omega), fun _ => eq 0⟩

/-- An efficient scheme whose key generator tosses no coins is not correct and secure, not even for infinitely many `n`. -/
theorem not_secure_of_fixed_keys {p s c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))}
    (h : Encryption.IsEfficient E) {k : ∀ n, Str (p n) × Str (s n)} (fixed : ∀ n, (E n).gen = .pure (k n)) :
    ¬InfinitelyOften fun n S ε => (E n).Correct ε ∧ (E n).Hides S ε := fun secure => by
  obtain ⟨t, ht, size⟩ := hasSize_of_isEfficient h
  obtain ⟨d, hd⟩ := polyBounded_iff_eventually.1 ht
  obtain ⟨n, ⟨h, large⟩, four⟩ := (((secure (d + 1)).and_eventually hd).and_eventually (eventually_ge_atTop 4)).exists
  have small : (1 / (n ^ (d + 1) : ℕ) : ℝ) ≤ 1 / (4 : ℕ) :=
    one_div_natCast_le (by omega) (four.trans (Nat.le_self_pow d.succ_ne_zero n))
  have := broken_of_fixed_keys (size n) (fixed n) (h.1.mono small)
    (h.2.mono (large.trans (Nat.pow_le_pow_right (by omega) d.le_succ)) small)
  norm_num at this

/-- `HasSize` allows advice, and `IsEfficient` does not. -/
theorem exists_hasSize_not_isEfficient :
    ∃ E : ℕ → Encryption Bool Bool F2 F2, (∀ n, (E n).HasSize 1) ∧ ¬Encryption.IsEfficient E := by
  classical
  obtain ⟨A, -, undecidable, -⟩ := exists_undecidable_enumerable
  refine ⟨fun n => ⟨.pure (decide (n ∈ A), false), fun _ m => .pure m, fun _ c => some c⟩, fun n => ⟨?_, ?_, ?_, by simp⟩,
    fun h => undecidable ?_⟩
  · exact ⟨0, by omega, fun _ => _, (IsProj.const _).hasCirc, fun _ => (law_const _).symm⟩
  · exact ⟨0, by omega, fun x => x.1.2, IsProj.id.fst.snd.hasCirc, fun _ => (law_const _).symm⟩
  · refine IsProj.hasCirc ?_
    rintro (_ | _)
    exacts [const_mem_inputs 1, IsProj.id.snd ()]
  · obtain ⟨k, hk, mem⟩ := (samplable_iff.1 h.gen).exists_ptime
    have eq : (fun n => (k n).1) = fun n => decide (n ∈ A) :=
      funext fun n => congrArg Prod.fst (by simpa using mem n : k n = (decide (n ∈ A), false))
    obtain ⟨machine, d, computes⟩ := polyTime_iff_ptime.2 hk.fst
    exact ⟨machine, _, eq ▸ computes⟩

/-! ## Where security says nothing -/

/-- A circuit with `S` gates and one output reads at most `2 S + 1` positions of its input. -/
theorem exists_read_positions [Bits X] {D : X → F2} (h : HasCirc D S) :
    ∃ I : Finset (Idx X), I.card ≤ 2 * S + 1 ∧ ∀ x y, (∀ i ∈ I, bit i x = bit i y) → D x = D y := by
  classical
  have input {w : X → F2} (hw : w ∈ inputs X) :
      ∃ I : Finset (Idx X), I.card ≤ 1 ∧ ∀ x y, (∀ i ∈ I, bit i x = bit i y) → w x = w y := by
    rcases hw with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨{i}, by simp, fun x y same => same i (by simp)⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  have one {I : Finset (Idx X)} {w : X → F2}
      (hw : w ∈ inputs X ∨ ∀ x y, (∀ i ∈ I, bit i x = bit i y) → w x = w y) :
      ∃ J : Finset (Idx X), J.card ≤ 1 ∧ ∀ x y, (∀ i ∈ I ∪ J, bit i x = bit i y) → w x = w y := by
    rcases hw with hw | hw
    · obtain ⟨J, small, reads⟩ := input hw
      exact ⟨J, small, fun x y same => reads x y fun i hi => same i (Finset.mem_union_right _ hi)⟩
    · exact ⟨∅, by simp, fun x y same => hw x y fun i hi => same i (Finset.mem_union_left _ hi)⟩
  have all {n : ℕ} {U : Set (X → F2)} (hU : AddGates (inputs X) n U) : ∃ I : Finset (Idx X), I.card ≤ 2 * n ∧
      ∀ w ∈ U, w ∈ inputs X ∨ ∀ x y, (∀ i ∈ I, bit i x = bit i y) → w x = w y := by
    induction hU with
    | start => exact ⟨∅, by simp, fun _ hw => .inl hw⟩
    | gate op _ ha hb ih =>
      obtain ⟨I, small, reads⟩ := ih
      obtain ⟨J, hJ, left⟩ := one (reads _ ha)
      obtain ⟨J', hJ', right⟩ := one (reads _ hb)
      refine ⟨I ∪ J ∪ J', ?_, ?_⟩
      · have := Finset.card_union_le (I ∪ J) J'
        have := Finset.card_union_le I J
        omega
      · rintro w (rfl | hw)
        · exact .inr fun x y same => congrArg₂ op (left x y fun i hi => same i (Finset.mem_union_left _ hi))
            (right x y fun i hi => same i (by
              rcases Finset.mem_union.1 hi with hi | hi <;> simp [hi]))
        · exact (reads w hw).imp_right fun h x y same => h x y fun i hi => same i (by simp [hi])
  obtain ⟨n, le, U, hU, mem⟩ := hasCirc_F2.1 h
  obtain ⟨I, small, reads⟩ := all hU
  obtain ⟨J, hJ, read⟩ := one (reads _ mem)
  exact ⟨I ∪ J, (Finset.card_union_le I J).trans (by omega), read⟩

/-- The bit `m`, split into `N + 1` bits that add up to it. -/
def shares {N : ℕ} (m : F2) (r : Str N) : Str (N + 1) := Fin.cons (m + ∑ i, r i) r

/-- The shares add up to the bit. -/
theorem sum_shares {N : ℕ} (m : F2) (r : Str N) : ∑ j, shares m r j = m := by
  simp [shares, Fin.sum_univ_succ, add_assoc, CharTwo.add_self_eq_zero]

/-- Flipping any one share gives shares of the other bit. -/
theorem shares_flip {N : ℕ} (m : F2) (r : Str N) (j : Fin (N + 1)) :
    shares (m + 1) (r + Fin.tail (Pi.single j 1 : Str (N + 1))) = shares m r + Pi.single j 1 := by
  have total : (Pi.single j 1 : Str (N + 1)) 0 + ∑ i, Fin.tail (Pi.single j 1 : Str (N + 1)) i = 1 :=
    (Fin.sum_univ_succ _).symm.trans (by simp)
  funext i
  refine Fin.cases ?_ (fun i => rfl) i
  simp only [shares, Fin.cons_zero, Pi.add_apply, Finset.sum_add_distrib]
  generalize (Pi.single j 1 : Str (N + 1)) 0 = a, ∑ i, Fin.tail (Pi.single j 1 : Str (N + 1)) i = b, ∑ i, r i = c at total
  revert m a b c
  decide

/-- A scheme without keys: anyone who reads the whole ciphertext decrypts. -/
def sharing (N : ℕ) : Encryption (Str 0) (Str 0) F2 (Str (N + 1)) where
  gen := .pure (0, 0)
  enc _ m := law (shares m)
  dec _ c := some (∑ j, c j)

/-- The scheme without keys never errs. -/
theorem sharing_correct (N : ℕ) : (sharing N).Correct 0 := fun m =>
  ((unif (Str N)).pr_eq_zero fun r ne => ne (congrArg some (sum_shares m r))).le

/-- **At one length, security can be empty against circuits that are smaller than the scheme.** A scheme without
keys hides the bit perfectly from circuits that are too small to read the ciphertext. -/
theorem sharing_hides {N : ℕ} (small : 2 * S + 1 ≤ N) : (sharing N).Hides S 0 := by
  classical
  have step (m : F2) : ((sharing N).view fun _ => m + 1) ≈[S, 0] (sharing N).view fun _ => m := fun D hD => by
    have circ : HasCirc (fun c : Str (N + 1) => D (0, c)) S := hD.comp_proj (by fun_prop)
    obtain ⟨I, few, reads⟩ := exists_read_positions circ
    obtain ⟨j, unread⟩ : ∃ j : Fin (N + 1), j ∉ I.image Sigma.fst := by
      by_contra all
      have := Finset.card_le_card (show Finset.univ ⊆ I.image Sigma.fst from fun j _ => not_not.1 (not_exists.1 all j))
      have := Finset.card_image_le (s := I) (f := Sigma.fst)
      simp only [Finset.card_univ, Fintype.card_fin] at *
      omega
    refine (abs_eq_zero.2 (sub_eq_zero.2 ?_)).le
    show ((unif (Str N)).pr fun r => D (0, shares (m + 1) r) = 1) = (unif (Str N)).pr fun r => D (0, shares m r) = 1
    rw [← pr_unif_comp (law_add_right (Fin.tail (Pi.single j 1 : Str (N + 1))))]
    refine Law.pr_congr _ fun r => Eq.congr_left (reads _ _ fun i hi => ?_)
    have ne : i.1 ≠ j := fun eq => unread (eq ▸ Finset.mem_image_of_mem _ hi)
    show shares (m + 1) _ i.1 = shares m r i.1
    rw [shares_flip, Pi.add_apply, Pi.single_eq_of_ne ne, add_zero]
  intro m m'
  rcases (by decide : ∀ m m' : F2, m = m' ∨ m = m' + 1) m m' with rfl | rfl
  exacts [.refl _, step m']

/-- **For the existence of a scheme, the size `2 ^ n` is the same as subexponential security,** because the security parameter
can be replaced by a power of it. -/
theorem encryptionExists_atSize_two_pow_iff : EncryptionExists (AtSize (2 ^ ·)) ↔ EncryptionExists Subexponentially := by
  refine ⟨EncryptionExists.of_exponential, fun ⟨p, s, c, E, fast, secure⟩ => ?_⟩
  obtain ⟨q, hq⟩ := (subexponentially_iff (by monotonic)).1 secure
  have power : PTime (enc : ℕ → Tree) fun n => n ^ (q + 1) := PTime.self.powConst _
  refine ⟨_, _, _, fun n => E (n ^ (q + 1)), ⟨samplable_iff.2 (fast.gen.call power),
    ppt_iff.2 (fast.enc.call power.weaken .var), efficient_iff.2 (fast.dec.call power.weaken .var)⟩, ?_⟩
  filter_upwards [(tendsto_atTop_mono (fun n => Nat.le_self_pow q.succ_ne_zero n) tendsto_id).eventually hq,
    eventually_gt_atTop 0] with n holds pos
  exact holds n (Nat.pow_le_pow_right pos q.le_succ)

/-- **A fixed polynomial size is no security.** At the level `AtSize (· ^ c)`, encryption exists without any assumption,
because the honest parties may take more time than `n ^ c`. -/
theorem encryptionExists_atSize_pow (c : ℕ) : EncryptionExists (AtSize (· ^ c)) := by
  refine ⟨_, _, _, fun n => sharing (2 * n ^ c + 1), ?_, .of_forall fun n =>
    ⟨(sharing_correct _).mono (by positivity), (sharing_hides le_rfl).mono le_rfl (by positivity)⟩⟩
  unfold sharing shares
  constructor <;> efficient

/-- The scheme without keys has linear size. -/
theorem sharing_hasSize (N : ℕ) : (sharing N).HasSize (2 * N + 2) := by
  have sum {X : Type} [Bits X] {n : ℕ} {f : X → Str n} (hf : IsProj f) : HasCirc (fun x => ∑ i, f x i) n :=
    (HasCirc.sum Finset.univ fun i _ => ((IsProj.apply i).comp hf).hasCirc (s := 0)).mono (by simp)
  refine ⟨⟨0, by omega, fun _ => (0, 0), (IsProj.const _).hasCirc, fun _ => (law_const _).symm⟩,
    ⟨N, by omega, fun p => shares p.1.2 p.2, ?_, fun _ => rfl⟩, ?_, by simp, by simp, by simp; omega⟩
  · have head : HasCirc (fun p : (Str 0 × F2) × Str N => p.1.2 + ∑ i, p.2 i) (0 + N + 1) :=
      (IsProj.id.fst.snd.hasCirc (s := 0)).op (· + ·) (sum IsProj.id.snd)
    have join : HasCirc (fun p : ((Str 0 × F2) × Str N) × F2 => (Fin.cons p.2 p.1.2 : Str (N + 1))) 0 :=
      IsProj.hasCirc (by fun_prop)
    exact (head.share join).mono (by omega)
  · have wrap : IsProj fun b : F2 => some b := by
      rintro (_ | _)
      exacts [const_mem_inputs 1, bit_mem_inputs (α := F2) ()]
    exact (wrap.comp_circ (sum IsProj.id.snd)).mono (by omega)

/-- Each of `l` bits is split into `l + 1` shares. -/
def sharingEach (l : ℕ) : Encryption Unit Unit (Str l) (Fin l → Str (l + 1)) where
  gen := .pure ((), ())
  enc _ m := law fun (r : Fin l → Str l) i => shares (m i) (r i)
  dec _ c := some fun i => ∑ j, c i j

/-- **Time is measured in the length of the message too.** For messages of any length `l n`, however large, a scheme without
keys is efficient, never errs, and hides its messages from circuits with fewer than `l n / 2` gates. So a statement has to
bound the length of the messages by a polynomial. -/
theorem long_messages_are_free (l : ℕ → ℕ) : (Encryption.IsEfficient fun n => sharingEach (l n)) ∧
    ∀ n, (sharingEach (l n)).Correct 0 ∧ ∀ S, 2 * S + 1 ≤ l n → (sharingEach (l n)).Hides S 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, fun n => ⟨fun m => ((unif _).pr_eq_zero fun r ne =>
    ne (congrArg some (funext fun i => sum_shares (m i) (r i)))).le, fun S small m m' => ?_⟩⟩
  · dsimp only [sharingEach]
    efficient
  · have split {α : Type} {e : α → Tree} {k : α → ℕ} {m : ∀ a, Str (k a)} (hm : PTime e m) :
        PSample e fun a => (sharingEach (k a)).enc () (m a) := by
      have hk : PTime e k := .of_listed_fin hm.listed
      unfold sharingEach shares
      ptime
    exact ppt_iff.2 (split PTime.var.snd)
  · have join {α : Type} {e : α → Tree} {k : α → ℕ} {c : ∀ a, Fin (k a) → Str (k a + 1)} (hc : PTime e c) :
        PTime e fun a => (sharingEach (k a)).dec () (c a) := by
      have hk : PTime e k := .of_listed_fin hc.listed
      unfold sharingEach
      ptime
    exact efficient_iff.2 (join PTime.var.snd)
  · have view (x : Str (l n)) : ((sharingEach (l n)).view fun _ => x) =
        (Law.pi fun i => (sharing (l n)).view fun _ => x i).map fun v => ((), fun i => (v i).2) := by
      show (law fun (r : Fin (l n) → Str (l n)) i => shares (x i) (r i)).map _ = _
      rw [law_pi_eq_pi fun i => shares (x i)]
      exact (congrArg (Law.map · fun v => ((), fun i => (v i).2)) (Law.pi_map (fun i => law (shares (x i))) fun _ c => ((0 : Str 0), c))).symm
    rw [view, view]
    simpa using (Indist.pi fun i => sharing_hides small (m i) (m' i)).map_proj (by fun_prop)

/-- A bit that is presented to circuits as the empty string. -/
structure Unseen where
  val : F2

instance : Bits Unseen := ⟨Empty, fun i => i.elim⟩

/-- **Security is relative to the way in which keys and ciphertexts are written.** If the `Bits` instance drops information,
then sending the message in the clear is secure. Strings are written faithfully. -/
theorem unfaithful_bits_hide_everything :
    ∃ E : Encryption Unit Unit F2 Unseen, E.Correct 0 ∧ ∀ S, E.Hides S 0 := by
  refine ⟨⟨.pure ((), ()), fun _ m => .pure ⟨m⟩, fun _ c => some c.val⟩, fun m => by simp [Encryption.error, Law.pr],
    fun S m m' D hD => ?_⟩
  obtain ⟨I, -, reads⟩ := exists_read_positions hD
  have same : D ((), ⟨m⟩) = D ((), ⟨m'⟩) := reads _ _ (by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩))
  show |(Law.pure (D ((), ⟨m⟩))).pr (· = 1) - (Law.pure (D ((), ⟨m'⟩))).pr (· = 1)| ≤ 0
  rw [same, sub_self, abs_zero]

end Cryptography.Sanity.EncryptionChosenPlaintext

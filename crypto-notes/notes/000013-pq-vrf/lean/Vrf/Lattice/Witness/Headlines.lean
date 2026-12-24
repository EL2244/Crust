import Vrf.Lattice.Witness.Secrecy
/-! # Pins: Lemmas 1 and 2 and Theorems 1 to 3, read from the theorems and written out set by set -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core

/-- A claim on each attacker with no honest party, at the counts that it uses. W c is its work with c classical calls. -/
def Alone (P : Params) (α : Type) (claim : Hashing P α → (W : ℝ → ℝ) → ℕ → Prop) : Prop :=
  ∀ (A : Attacker Unit Bytes (fun _ => P.Stream) α) (q d h : ℕ), Uses A (fun _ => true) q d h 0 →
    claim (A.shadow ()) (fun c => (√c + 2 * √(q * d)) ^ 2) h
/-- A claim at each set with its number T of challenge bits. -/
def Four (claim : Params → ℕ → Prop) : Prop := claim cat1 128 ∧ claim cat3 192 ∧ claim cat5 256 ∧ claim tight 128
/-- A key, an input and a proof. -/
abbrev Offer := Bytes × Input × Bytes

/-- **Theorem 1:** wrong outputs. -/
def WrongPin : Prop := Four fun P T => Alone P (List Offer) fun A W h => ∀ l : ℕ, Leaves (·.length ≤ l) A →
  (rom P).Pr (do anyOf (← A) fun c => do
    let v ← verify P c.1 c.2.1 c.2.2; let t ← trueOutput P c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)) ≤ W (h + 2 * l) / 2 ^ T
/-- Two outputs for one key and input. -/
def ForkPin : Prop := Four fun P T => Alone P (Offer × Bytes) fun A W h => (rom P).Pr (do
    let (c, p) ← A; let v ← verify P c.1 c.2.1 c.2.2; let w ← verify P c.1 c.2.1 p
    pure (v ≠ none ∧ w ≠ none ∧ v ≠ w)) ≤ W (h + 4) / 2 ^ T
/-- **Honest keys:** a chosen seed, and honest users under every rule. -/
def SeedPin : Prop := Four fun P T => Alone P (Seed × Input × Bytes) fun A W h => (rom P).Pr (do
    let c ← A; let k ← expandSeed P c.1; let v ← verify P k.pk c.2.1 c.2.2; let y ← evaluate P k c.2.1
    pure (v ≠ none ∧ v ≠ some y)) ≤ W (h + 3) / 2 ^ T
def UsersPin : Prop := Four fun P _ => ∀ rule, Truthful P (scheme P rule)
/-- **Theorem 2:** any list of distinct pairs, under one key or several. -/
def FreePin : Prop := Four fun P _ => ∀ (n : ℕ) (pk : Fin n → Bytes) (x : Fin n → Input), (∀ i j, pk i = pk j → x i = x j → i = j) →
  (∀ i, (pk i).length = P.offset 7) →
  (rom P).law (each n fun i => trueOutput P (pk i) (x i)) = (unif (Fin n → Output)).map fun o i => some (o i)
/-- An owner who aims at sets of density ε, and inputs that come after the keys. -/
def HitPin : Prop := Four fun P _ => Alone P Offer fun A W h => ∀ (T : Bytes → Input → Set Output) (ε : ℝ),
  (∀ pk x, mass (unif Output) (T pk x) ≤ ε) →
  (rom P).Pr (do let c ← A; let v ← verify P c.1 c.2.1 c.2.2; pure (∃ y ∈ v, y ∈ T c.1 c.2.1)) ≤ W (h + 1) * ε
def LatePin : Prop := Four fun P _ => ∀ rule, Late P (scheme P rule).toVerifier (unif Output)
/-- **Lemma 1,** for one row as on the page. -/
def RowPin : Prop := ∀ (q n : ℕ) [NeZero q] (X E : ℝ) (x : Fin n → Digest.Poly 256 ℤ), 0 ≤ E → x ≠ 0 → (∀ l v, |(x l v : ℝ)| ≤ X) →
  Torus.chance {A : Fin 1 → Fin n → Digest.Poly 256 (ZMod q) | ∀ v, |((Torus.dot (A 0) x v).valMinAbs : ℝ)| ≤ E} ≤
    2 * ((2 * E + 35 * X) / q) ^ 256
/-- **Lemma 2:** the shares of exceptions, and the common ratio. -/
def SharePin : Prop := Exceptions cat1 2751 ∧ Exceptions cat3 2449 ∧ Exceptions cat5 1934 ∧ Exceptions tight 2751
def RatioPin : Prop := ∀ (n rows T q Δ : ℕ) (Body : Type) (D : Binding.Decoder 256 n T Body) (t : Fin rows → R) A,
  (∀ y j, |(D y j).1| ≤ 8) → ¬ Binding.Loose D q Δ A → ∀ x,
    Binding.Difference D x → Binding.Fits q Δ t A x → (J : ℤ) • x.2 = x.1 • Binding.ratio D J q Δ t A
/-- **Theorem 3,** first sentence: on every table, and in the game with any number of users. -/
def CorrectPin : Prop := Four fun P _ => ∀ rule (g : Bytes → P.Stream) seed x rnd,
  fixed g (do let k ← expandSeed P seed; (scheme P rule).fails false k.pk (k, k) x rnd) = pure False
def FalseProofPin : Prop := Four fun P _ => ∀ rule n A, let U := (scheme P rule).lasting n true
  ((scheme P rule).system U).chance (rom P) (Scheme.errs U) A = 0
/-- The attempt as specified against the law of the ends, under each short key of the right weight. -/
def AttemptPin : Prop := Each (fun P (e : ℝ) => ∀ rule, Precise P rule → ∀ S : Secrets P, S.Short P.a → S.s0.inner S.s0 = P.weight →
  statDist (do
    let s ← unif P.Stream; let ch ← unif P.Stream
    pure (walk rule S (challenge ch) (fun j => coin P s (P.draws + j)) (drawState P s))) (ends P) ≤ 2⁻¹ ^ e) 103.1 102.3 102 135
/-- The walk survives, and the attempt gives a body. -/
def RatePin : Prop := Each (fun P (r : ℝ × ℝ) => r.1 ≤ mass (ends P) {e | e ≠ none} ∧ ∀ S : Secrets P,
  mass (do pure (← sharedLaw P, ← bindingLaw P, ← inputLaw P)) {u | ∃ claim, ClaimOk P claim ∧
    mass ((ends P).map (judge (.make u.1 S) (.make u.2.1 S) u.2.2 claim)) {v | v.body.isSome} < r.2} ≤ 2⁻¹ ^ 300)
  (0.608, 0.174) (0.688, 0.282) (0.607, 0.175) (0.608, 0.152)
/-- Unclear claims, key by key. -/
def UnclearPin : Prop := Each (fun P (e : ℝ) => mass (Streams.idealSecrets P) {S | Math.Negacyclic.Deep P.m S.k} ≤ 2⁻¹ ^ 5000 ∧
  ∀ k, ¬ Math.Negacyclic.Deep P.m k → mass (inputLaw P) {b | claimOf P (dot P b k) = none} ≤ 2⁻¹ ^ e) 132.5 194.5 258.5 156.5
/-- The conjunctions over the sets name each set once. -/
def SetsPin : Prop := (∀ c, Sets c ↔ ∀ P ∈ [cat1, cat3, cat5, tight], c P) ∧
  ∀ (α : Type) (c : Params → α → Prop) a b d e, Each c a b d e ↔ ∀ u ∈ [(cat1, a), (cat3, b), (cat5, d), (tight, e)], c u.1 u.2
def Headlines : Prop := (WrongPin ∧ ForkPin) ∧ (SeedPin ∧ UsersPin) ∧ (FreePin ∧ HitPin ∧ LatePin) ∧ (RowPin ∧ SharePin ∧ RatioPin) ∧
  (CorrectPin ∧ FalseProofPin ∧ AttemptPin ∧ RatePin ∧ UnclearPin) ∧ SetsPin

theorem four {c : Params → Prop} {e : Params → ℕ → Prop} (h : Sets c) (f : ∀ P, c P → e P P.T) : Four e :=
  ⟨f _ h.1, f _ h.2.1, f _ h.2.2.1, f _ h.2.2.2⟩
theorem wrongPin : WrongPin := four theorem1 fun P h A q d c u l s => (h (exactRule P)).1.2 A q d c u.caps l s
theorem forkPin : ForkPin := four theorem1 fun P h A q d c u => (h (exactRule P)).2 A q d c u.caps
theorem seedPin : SeedPin := four honestKeys fun _ h A q d c u => h.1 A q d c u.caps
theorem usersPin : UsersPin := four honestKeys fun _ h => h.2
theorem freePin : FreePin := four theorem2 fun _ h n pk x inj l =>
  h.1 n (fun i => (pk i, x i)) (fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e)) l
theorem hitPin : HitPin := four theorem2 fun P h A q d c u => (h.2 (exactRule P)).1 A q d c u.caps
theorem latePin : LatePin := four theorem2 fun _ h rule => (h.2 rule).2
theorem rowPin : RowPin := fun q n _ X E x hE h0 hX => by
  simpa only [pow_one, Fin.forall_fin_one, Torus.Small] using lemma1 q 1 n X E hE x h0 hX
theorem sharePin : SharePin := lemma2.2.2
theorem ratioPin : RatioPin := fun n rows T q Δ B D t A h => lemma2.2.1 256 n rows T J q Δ 8 B D t A h fun c o l => by
  obtain ⟨l, u⟩ := abs_lt.1 l
  norm_num at l u
  interval_cases c <;> first | decide | exact absurd o (by decide)
theorem correctPin : CorrectPin :=
  four (c := Params.Sized) theorem3.1.1 fun P h rule g seed x rnd => theorem3.1.2.2.1 P rule g seed x rnd h
theorem falseProofPin : FalseProofPin := four (c := Params.Sized) theorem3.1.1 fun P h rule n A => theorem3.1.2.2.2 P rule n A h
theorem attemptPin : AttemptPin := theorem3.2.1.1
theorem ratePin : RatePin := by
  obtain ⟨-, ⟨a, b, c, d, -⟩, s⟩ := theorem3.2.1
  have e (P) : mass (ends P) {e | e ≠ none} = Walk.survival P := by simp [Walk.survival, Option.isSome_iff_ne_none]
  refine ⟨⟨?_, s.1⟩, ⟨?_, s.2.1⟩, ⟨?_, s.2.2.1⟩, ?_, s.2.2.2⟩ <;> rw [e] <;> simp only <;> linarith [a.1, b.1, c.1, d]
theorem unclearPin : UnclearPin := let ⟨a, b, c, d⟩ := theorem3.2.2.1; ⟨a.2.symm, b.2.symm, c.2.symm, d.2.symm⟩
theorem setsPin : SetsPin := ⟨fun _ => by simp [Sets], fun _ _ _ _ _ _ => by simp [Each]⟩
theorem headlines : Headlines := ⟨⟨wrongPin, forkPin⟩, ⟨seedPin, usersPin⟩, ⟨freePin, hitPin, latePin⟩, ⟨rowPin, sharePin, ratioPin⟩,
  ⟨correctPin, falseProofPin, attemptPin, ratePin, unclearPin⟩, setsPin⟩
end Vrf.Lattice.Witness

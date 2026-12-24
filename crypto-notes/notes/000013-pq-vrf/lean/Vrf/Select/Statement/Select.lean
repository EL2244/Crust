import Vrf.Qrom.Statement.Plant
/-! # Selection and chains of digests

These are parts (a) and (b) of the selection lemma in designs/d-symmetric/proofs.md, section 2. Part (b) is here called the chain lemma.

Random oracles on any set Z of points stand beside a side world E, which may keep a state and holds tables for the calls
that a marks. The mark o names the points whose calls count. The player p includes the honest parties and the verifier,
and ends with an output that a test passes or fails. The work counts one more classical call, for a point that is output
and was not asked. -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
variable {Z G Y K α : Type} {V : Z → Type} {RG : G → Type}

/-- The player on the table g, as a program of the side world. -/
def given (g : Table V) (p : Prog (Z ⊕ G) (Two V RG) α) : Prog G RG α := p.via fun | .inl z => pure (g z) | .inr x => call x
/-- The chance that the output passes the test. -/
def passes (ν : (z : Z) → PMF (V z)) (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α) (test : α → Prop) : ℝ≥0∞ :=
  (Core.beside (.random ν) E).law (test <$> p) True
/-- On each table, an output that p can give passes the test only if it wins against that table. -/
def Implies (ν : (z : Z) → PMF (V z)) (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α) (test : α → Prop)
    (win : Table V → α → Prop) : Prop := ∀ g, Fits ν g → ∀ y ∈ (E.law (given g p)).support, test y → win g y
/-- A quantum player with these counts at the points that o marks. A query reads one such point at most. Other points
and the side world are free. -/
def Player (a : G → Bool) (o : Z → Bool) (q d h : ℕ) (p : Prog (Z ⊕ G) (Two V RG) α) : Prop :=
  Counted (Sum.elim all a) (Sum.elim o fun _ => false) 1 q d h p
/-- A side world of tables is a mean over its draw, so each set below may read that draw. Random oracles on two families
stand beside each other. -/
def Sides : Prop := ∀ (Z G α : Type) (V : Z → Type) (RG : G → Type) (ν : (z : Z) → PMF (V z))
  (p : Prog (Z ⊕ G) (Two V RG) α),
  (∀ (Ω : Type) (ω : PMF Ω) (tab : Ω → Table RG), (Core.beside (.random ν) (Core.table ω tab)).law p =
    ω.bind fun w => (Core.beside (.random ν) (.fixed (tab w))).law p) ∧
  ∀ (ρ : (x : G) → PMF (RG x)) (ν' : (c : Z ⊕ G) → PMF (Two V RG c)), (∀ z, ν' (.inl z) = ν z) → (∀ x, ν' (.inr x) = ρ x) →
    (Env.random ν').law p = (Core.beside (.random ν) (.random ρ)).law p

/-! ## Selection -/
/-- Place i of a tuple reads an answer in Y. A point fits place i if it counts and its reading has masses μ i at most. -/
structure Places (V : Z → Type) (Y : Type) (t : ℕ) where
  (fits : Fin t → Z → Prop) (read : Fin t → (z : Z) → V z → Y) (μ : Fin t → Y → ℝ≥0∞)
namespace Places
variable {t : ℕ} (P : Places V Y t)
def Ok (ν : (z : Z) → PMF (V z)) (o : Z → Bool) : Prop :=
  ∀ i z, P.fits i z → o z ∧ ∀ y, (ν z).map (P.read i z) y ≤ P.μ i y
/-- The density of a set of tuples. -/
def density (S : Set (Fin t → Y)) : ℝ≥0∞ := ∑' y : Fin t → Y, (∏ i, P.μ i (y i)) * ind (y ∈ S)
/-- The points are distinct, they fit, and their answers lie in S. -/
def Hit (S : Set (Fin t → Y)) (g : Table V) (z : Fin t → Z) : Prop :=
  Injective z ∧ (∀ i, P.fits i (z i)) ∧ (fun i => P.read i (z i) (g (z i))) ∈ S
end Places
/-- **The selection lemma.** The side world, the player and the set may follow a draw w, and ε is the mean density. -/
def Tuples : Prop := ∀ (Ω Z G Y α : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (ω : PMF Ω)
  (E : Ω → Env G RG) a o (t : ℕ) (P : Places V Y t) (S : Ω → Set (Fin t → Y)) (p : Ω → Prog (Z ⊕ G) (Two V RG) α)
  (test : Ω → α → Prop) (points : α → Fin t → Z) (q d h : ℕ) (ε : ℝ), P.Ok ν o →
  (∀ w, Tabled (E w) a ∧ Player a o q d h (p w) ∧ Implies ν (E w) (p w) (test w) fun g y => P.Hit (S w) g (points y)) →
  mean ω (fun w => P.density (S w)) ≤ .ofReal ε →
  mean ω (fun w => passes ν (E w) (p w) (test w)) ≤ .ofReal (Core.work q d (h + 1) ^ t * ε)
/-- The plain case: one random function from X to Y beside further random oracles, whose calls are free here. The game
asks the t points, and the work counts these calls. -/
def TuplesPlain : Prop := ∀ (X Y G : Type) (RG : G → Type) [Fintype Y] [Nonempty Y] (ν : (c : X ⊕ G) → PMF (Two (fun _ => Y) RG c))
  (t : ℕ) (S : Set (Fin t → Y)) (A : Attacker Unit (X ⊕ G) (Two (fun _ => Y) RG) (Fin t → X)) (q d c : ℕ),
  (∀ x, ν (.inl x) = unif Y) → A.Meets Sum.isLeft (Reads all Sum.isLeft · 1) q d c →
  (Env.random ν).Pr (do
      let x ← A.shadow (); let y ← each t fun i => call (R := Two (fun _ => Y) RG) (.inl (x i)); pure (Injective x ∧ y ∈ S)) ≤
    Core.work q d (c + t) ^ t * Core.mass (unif _) S

/-! ## Chains of digests -/
/-- Independent answers at finitely many points. -/
def tables [Fintype Z] [∀ z, Fintype (V z)] (ν : (z : Z) → PMF (V z)) : PMF (Table V) :=
  .ofFintype (fun g => ∏ z, ν z (g z)) (by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]; exact Finset.prod_eq_one fun z _ => by
      rw [← (ν z).tsum_coe, tsum_fintype])
/-- A transcript has a last call k and points m i for the digests i that k uses, out of J. The last call reads a cell, which
is one point or a finite set of points, such as the two hashes of a counter.
kind z i says that z is a point for digest i. want i m k is the part of
a later input that holds digest i. lucky may read the whole table. -/
structure Chain (V : Z → Type) (K : Type) {J : ℕ} (D : Fin J → Type) where
  (cell : Z → K) (uses : K → Fin J → Prop) (kind : Z → Fin J → Prop) (digest : (i : Fin J) → (z : Z) → V z → D i)
  (want : (i : Fin J) → (Fin J → Z) → K → D i) (lucky : Table V → (Fin J → Z) → K → Prop)
namespace Chain
variable {J : ℕ} {D : Fin J → Type} (C : Chain V K D)
abbrev Cell (k : K) := {z // C.cell z = k}
/-- The table with new answers in a cell. -/
def put (g : Table V) (k : K) (w : (z : C.Cell k) → V z) : Table V := fun z => if e : C.cell z = k then w ⟨z, e⟩ else g z
/-- Digests are uniform, and later points alone say which is wanted. For each setting of all other points, a share ε at
most of the answers in a cell is lucky for a transcript. The cells that o marks count. Several challenges of one proof
are last calls that use different digests, and ε is then the largest of their shares. -/
structure Ok [∀ z, Fintype (V z)] [∀ k, Fintype (C.Cell k)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (ν : (z : Z) → PMF (V z)) (o : K → Bool) (ε : ℝ) : Prop where
  counts : ∀ z i, C.kind z i → o (C.cell z) ∧ (ν z).map (C.digest i z) = unif (D i) ∧ ∀ z', C.cell z' = C.cell z → z' = z
  later : ∀ i m m' k, (∀ l, C.uses k l → i < l → m l = m' l) → C.want i m k = C.want i m' k
  used : ∀ g m m' k, (∀ l, C.uses k l → m l = m' l) → C.lucky g m k → C.lucky g m' k
  last : ∀ g m k, C.lucky g m k → o k ∧ ∀ i, C.uses k i → C.cell (m i) ≠ k
  rare : ∀ g m k, mean (tables fun z : C.Cell k => ν z) (fun w => ind (C.lucky (C.put g k w) m k)) ≤ .ofReal ε
/-- The calls chain up in the table g, and the last answer is lucky. -/
def Hit (g : Table V) (m : Fin J → Z) (k : K) : Prop :=
  (∀ i, C.uses k i → C.kind (m i) i ∧ C.digest i (m i) (g (m i)) = C.want i m k) ∧ C.lucky g m k
/-- The digests come from different oracles. -/
def Apart : Prop := ∀ z i i', C.kind z i → C.kind z i' → i = i'
end Chain
/-- The bound of the chain lemma for digests with M = N² values or more. -/
def chainBound (W ε M : ℝ) (J : ℕ) : ℝ := (1 + 8 * W ^ 2 / M) ^ J * W * (√ε + J * √W / √M) ^ 2
/-- The bound for digests that may share an oracle. The first term of the sum gives 1 + 2^J J 8 W² / M. -/
def sharedBound (W ε M : ℝ) (J : ℕ) : ℝ :=
  (1 + J * ∑ r ∈ Finset.Icc 2 (max J 2), (r : ℝ) ^ J / r.factorial * ((4 * W) ^ r / M ^ (r - 1))) * W * (√ε + J * √W / √M) ^ 2
/-- A claim on each chain and each player. If apart holds, it is on chains whose digests come from different oracles.
Tables that are bad on a finite set F of points are excepted, at their chance β. -/
def OnChains (apart : Prop) (who : {Z G α : Type} → {V : Z → Type} → {RG : G → Type} → (G → Bool) → (Z → Bool) →
    Prog (Z ⊕ G) (Two V RG) α → Prop) (bound : (ε M : ℝ) → ℕ → ℝ) : Prop :=
  ∀ (Z G K α : Type) (V : Z → Type) (RG : G → Type) (J : ℕ) (D : Fin J → Type) (C : Chain V K D) [∀ z, Fintype (V z)]
    [∀ k, Fintype (C.Cell k)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] ν (E : Env G RG) a o
    (p : Prog (Z ⊕ G) (Two V RG) α) test (script : α → (Fin J → Z) × K) (F : Finset Z) (bad : ((z : F) → V z) → Prop)
    (ε M β : ℝ), 0 ≤ ε → 0 < M → 0 ≤ β → mean (tables fun z : F => ν z) (fun w => ind (bad w)) ≤ .ofReal β →
    (∀ i, M ≤ Fintype.card (D i)) → C.Ok ν o ε → (apart → C.Apart) → Tabled E a → who a (o ∘ C.cell) p →
    Implies ν E p test (fun g y => bad (fun z => g z) ∨ C.Hit g (script y).1 (script y).2) →
    passes ν E p test ≤ .ofReal (bound ε M J + β)
/-- **The chain lemma.** -/
def Digests : Prop := ∀ q d h : ℕ,
  OnChains True (fun a o p => Player a o q d h p) (chainBound (Core.work q d (h + 1)))
/-- One point may serve several digests. -/
def DigestsShared : Prop := ∀ q d h : ℕ,
  OnChains False (fun a o p => Player a o q d h p) (sharedBound (Core.work q d (h + 1)))
/-- A classical player with h counted calls. With n = h + J + 1 the bound is n ε + 3 n² / (2 M), and the second term
grows by the factor J if digests may share an oracle. -/
def DigestsClassical : Prop := ∀ (h : ℕ) (apart : Prop), OnChains apart (fun _ o p => Law.Calls (Sum.elim o fun _ => false) p h)
  fun ε M J => (h + J + 1) * ε + (if apart then 1 else J) * (3 * (h + J + 1) ^ 2 / (2 * M))
/-- At 256-bit digests and N = 2^128 the bound has this form. -/
def DigestsAt : Prop := ∀ (W ε : ℝ) (J : ℕ), let N : ℝ := 2 ^ 128
  chainBound W ε (2 ^ 256) J = (1 + 8 * W ^ 2 / N ^ 2) ^ J * W * (√ε + J * √W / N) ^ 2
end Vrf.Select

import Vrf.Lattice.Main
import Vrf.Lattice.Witness.Basics
import Vrf.Lattice.Witness.Numbers
import Vrf.Lattice.Witness.Terms
/-! # Pins for Lemmas 5 to 7, Theorems 3 to 5 and several keys -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core Claims Claims.Step6

/-! ## The walk and the responses -/
/-- The repeats that are shown are those of the key's tries. -/
def Repeats : Prop := ∀ (P : Params) (s : P.Stream), Secrets.repeats P s = (tries s P.afterWeight 255).map fun t => decide (255 ≤ t)
/-- The tolerance of SPEC.md section 7 and of proofs.md section 9, on coins of `e.2` bytes. -/
def Tolerance : Prop := Each (fun P (e : ℕ × ℕ) => ∀ rule, Precise P rule ↔ ∀ (N I : ℤ) (u : ℕ), ∃ u' a b : ℝ,
    |u' - u * P.μ / 256 ^ e.2| ≤ 2⁻¹ ^ e.1 ∧ |a - away P N I| ≤ 2⁻¹ ^ e.1 ∧ |b - back P N I| ≤ 2⁻¹ ^ e.1 ∧ rule N I u = .of u' a b)
  (114, 16) (114, 16) (114, 16) (146, 20)
/-- Lemma 6 bounds the draw and the walk, each by the figure of its set. -/
def Within (P : Params) (e : ℝ) : Prop := Draw.Close P (2⁻¹ ^ e) ∧ ∀ rule, Precise P rule → ∀ S : Secrets P, S.Short P.a →
  S.s0.inner S.s0 = P.weight → ∀ ch y,
    statDist ((each P.T fun _ => Streams.anyWord P.coin).map fun u => walk rule S ch u y) (exactWalk S ch y) ≤ 2⁻¹ ^ e
/-- The figures, set by set. -/
def Figures : Prop := (Within cat1 103.1 ∧ Within cat3 102.3 ∧ Within cat5 102 ∧ Within tight 135) ∧
  (ShortKeys cat1 134.5 ∧ ShortKeys cat3 128.1 ∧ ShortKeys cat5 131 ∧ ShortKeys tight 134.5) ∧
  (Unpredictable cat1 1020 ∧ Unpredictable cat3 1530 ∧ Unpredictable cat5 2040 ∧ Unpredictable tight 1020) ∧
  (Succeeds cat1 0.174 ∧ Succeeds cat3 0.282 ∧ Succeeds cat5 0.175 ∧ Succeeds tight 0.152) ∧
  (Unclear cat1 132.5 ∧ Unclear cat3 194.5 ∧ Unclear cat5 258.5 ∧ Unclear tight 156.5) ∧
  (Complete cat1 132 ∧ Complete cat3 128 ∧ Complete cat5 130 ∧ Complete tight 134) ∧
  NoGaps cat1 132 ∧ NoGaps cat3 128 ∧ NoGaps cat5 130 ∧ NoGaps tight 134
/-- Lemma 7 speaks of z, of both results of Stretch, of every vector of Fan and of the cells, and a sure event has the chance 1. -/
def Clauses : Prop := ∀ P S c, twice P S c (fun _ _ _ _ => True) = 1 ∧ ∀ e, Unpredictable P e →
  let same {α : Type} (f : Head P → Binding P → State P → α) := twice P S c (fun K K7 y y' => f K K7 y = f K K7 y') ≤ 2⁻¹ ^ e
  let four {n : ℕ} (f : Head P → State P → Vec n) := twice P S c (fun K _ y y' => ∀ i k, f K y i k % 4 = f K y' i k % 4) ≤ 2⁻¹ ^ e
  four (fun _ y => y.2.1) ∧ four (fun K y => y.first K) ∧ same (fun K _ y => y.stretch K) ∧
  (∀ j : Fin 4, same fun K _ y => fan3 K (low c) (y.stretch K) j) ∧ (∀ j : Fin 16, same fun K _ y => fan4 K (low c) (y.stretch K) j) ∧
  (∀ j : Fin 64, same fun K _ y => fan5 K (low c) (y.stretch K) j) ∧ (∀ j : Fin P.T, four fun K y => y.expand K j) ∧
  same fun K K7 y => bindCells K7 c (y.expand K)

/-! ## Theorems 4 and 5 -/
/-- The seven terms and nothing else, with the problem of step 6 written out. -/
def Seven : Prop := ∀ (S : Step6) [NeZero S.P.q] A, S.lattices A = keyTerms S.P A + max |S.term True A| |S.term False A| ∧
  ∀ v, ∃ D, S.term v A = mlweShown (rom S.P) (ternaryVec S.Q' S.P.n6) (ternaryVec S.Q' (S.P.bind + S.M))
    (fun u => (fun i : Fin S.P.bind => u (.castAdd _ i), fun (n : Fin S.M) (i : Fin S.P.m) => u (.natAdd _ n) (Fin.ofNat 256 i))) D
/-- After N ≤ 2^64 requests, at work 2^w and with a number of quantum queries that meets `ok`, the terms beside the lattice problems
are at most ε in Theorem 4, 2ε for pseudorandomness, and ε + 2^w/2^T in Theorem 5. -/
def Gives (S : Step6) [NeZero S.P.q] (w : ℕ) (ok : ℕ → Prop) (ε : ℝ) : Prop := ∀ rule, Precise S.P rule → ∀ q d h N : ℕ, ok q → N ≤ 2 ^ 64 →
  let U := user S.P rule; let μ := fun _ => unif Output
  (work q d (h + 2 * N + 8 : ℕ) ≤ 2 ^ w →
    (∀ A : Attacker _ _ (Reply S.P) Prop, Uses A Sum.isLeft q d h N →
      (simulator S.P rule).delta (rom S.P) μ A.shadow ≤ S.lattices A.shadow + ε) ∧
    ∀ A : Attacker _ _ U.Tests Prop, Uses A Sum.isLeft q d h N → |U.pseudorandom (rom S.P) μ A.shadow| ≤
      S.lattices ((U.answers μ true).run A.shadow) + S.lattices ((U.answers μ false).run A.shadow) + 2 * ε) ∧
  (work q d (h + 2 * N + 18 : ℕ) ≤ 2 ^ w → ∀ A : Attacker _ _ (Reply S.P) _, Uses A Sum.isLeft q d h N →
    U.chance (rom S.P) (Scheme.mauls _) A.shadow ≤ S.lattices ((tester S.P).run A.shadow) + ε + 2 ^ w / 2 ^ S.P.T)
/-- The seven rows of `Moduli`, and the last for classical attackers. -/
def Rows7 : Prop := let any (_ : ℕ) := True
  Gives ⟨cat1, 144, 11180⟩ 70 any (1 / 2 ^ 32) ∧ Gives ⟨cat1, 132, 10830⟩ 70 any (1.012 / 2 ^ 26) ∧
  Gives ⟨cat3, 140, 15390⟩ 130 any (1 / 2 ^ 33) ∧ Gives ⟨cat3, 128, 14900⟩ 130 any (1.03 / 2 ^ 29) ∧
  Gives ⟨cat5, 148, 20480⟩ 186 any (1 / 2 ^ 33) ∧ Gives ⟨cat5, 136, 19860⟩ 186 any (1.03 / 2 ^ 29) ∧
  Gives ⟨tight, 172, 13220⟩ 67 any (1.0001 / 2 ^ 34) ∧ Gives ⟨tight, 172, 13220⟩ 66 (· = 0) (1.07 / 2 ^ 65)
/-- The calls of the reductions, around an attacker at the counts that it uses. -/
def LiftCounts : Prop := ∀ (S : Step6) [NeZero S.P.q] (q d h N : ℕ), N ≤ 2 ^ 64 → let all {Q : Type} (_ : Q) := true
  (∀ J c, S.KeyLifts (J := J) c → ∀ A, Uses A Sum.isLeft q d h N →
    (A.inside c).Within all (Law.Plain all · 1) q d (h + 2 * N + 7) ∧ ∀ z, Same (c.run A.shadow z) ((A.inside c).shadow z)) ∧
  (S.Lifts → (S.KeyLifts (red1 S.P) ∧ S.KeyLifts (red2 S.P) ∧ S.KeyLifts (red3 S.P) ∧ S.KeyLifts (red4 S.P) ∧ S.KeyLifts (red5 S.P) ∧
      S.KeyLifts (red6 S.P)) ∧
    (∀ A v, Uses A Sum.isLeft q d h N →
      ((A.inside S.around).through (S.rerand.reduction _ (some v))).Within all (Law.Plain all · 2) q d (2 * h + 3 * N + 7)) ∧
    ∀ A, Uses A Sum.isLeft q d h N →
      (A.inside (tester S.P)).Caps Sum.isLeft 1 q d (h + 10) ∧ Sends Sum.isLeft (A.inside (tester S.P)).shadow N) ∧
  (TestLifts S.P → ∀ rule b A, Uses A Sum.isLeft q d h N → let B := A.inside ((user S.P rule).answers (fun _ => unif Output) b)
    B.Caps Sum.isLeft 1 q d h ∧ Sends Sum.isLeft B.shadow N)

/-! ## Several keys -/
/-- A claim under `Crowds` speaks of an attacker at the counts that it uses and all larger ones, up to 2^64 requests. For all counts
some attacker on n + 1 users uses them. -/
def CrowdBudget : Prop := (∀ (Q α : Type) (R : Bytes ⊕ Q → Type) n (A : Attacker (Fin n → Bytes) _ R α) q d h N,
    Uses A Sum.isLeft q d h N → ∀ f : ℕ → ℕ → ℕ → ℕ → Prop, Crowds n (fun B q d h N => B = A → f q d h N) ↔
      ∀ q' ≥ q, ∀ d' ≥ d, ∀ h' ≥ h, ∀ N' ≥ N, N' ≤ 2 ^ 64 → f q' d' (8 * n + 8193 * N' + h') N') ∧
  ∀ P rule n, let all := (scheme P rule).system (crowd P rule (n + 1))
    Busy (Fin (n + 1) → Bytes) _ all.Tests Prop Sum.isLeft .univ ∧
    Busy (Fin (n + 1) → Bytes) _ (Two (fun _ : Bytes => P.Stream) all.Reply) (Fin (n + 1) × Input × Bytes) Sum.isLeft .univ
/-- The circuit of a hybrid is the attacker inside the code, cut at its count of classical calls, which is 8n + 8193N + h around an
attacker at the counts that it uses. It keeps the slots, layers and requests, and plays as the code does. -/
def ManyCounts : Prop := let left {Q : Type} := Sum.isLeft (α := Bytes) (β := Q)
  (∀ (I J Q G α β : Type) (R : Bytes ⊕ Q → Type) (RG : Bytes ⊕ G → Type) (c : Code I R α J RG β) b (A : Attacker I _ R α) q d h N,
    let B : Attacker J _ RG β := ⟨A.S, A.start, fun z => ((A.inside c).tree z).cut left b h⟩
    Carries c b A q d h N ↔ B.Caps left 1 q d h ∧ Sends left B.shadow N ∧ ∀ z, Same (c.run A.shadow z) (B.shadow z)) ∧
  Sets fun P => ManyLifts P ∧ (ManyLifts P → ∀ rule n (j : Fin n) (q d h N : ℕ), N ≤ 2 ^ 64 → let H := 8 * n + 8193 * N + h
    (∀ A, Uses A left q d h N → let c := single P rule j; let B := (A.inside c).trimmed left False H
      B.Caps left 1 q d H ∧ Sends left B.shadow N ∧ ∀ z, Same (c.run A.shadow z) (B.shadow z)) ∧
    ∀ A, Uses A left q d h N → let c := forger P rule j; let B := (A.inside c).trimmed left (0, ⟨[], by simp⟩, []) H
      B.Caps left 1 q d H ∧ Sends left B.shadow N ∧ ∀ z, Same (c.run A.shadow z) (B.shadow z))
/-- After 2^64 requests in all, the terms beside the lattice problems pass 1 at 2^28 keys against one quantum query, and at 2^34 keys
against none. At the smaller modulus of category 1 they do so at 2^25 keys. -/
def ManyVoid : Prop := ∀ q d h : ℕ,
  (q ≠ 0 → 1 ≤ (2 ^ 28 : ℕ) * (2 * rest 135 99 q d (8 * 2 ^ 28 + 8193 * 2 ^ 64 + h + 2 * 2 ^ 64 + 8) (2 ^ 64))) ∧
  1 ≤ (2 ^ 34 : ℕ) * (2 * rest 135 99 q d h (2 ^ 64)) ∧ 1 ≤ (2 ^ 25 : ℕ) * (2 * rest 135 90 q d h (2 ^ 64))
def WalkPins : Prop := Repeats ∧ Tolerance ∧ Figures ∧ Clauses
def SecrecyPins : Prop := Seven ∧ Rows7 ∧ LiftCounts
def CrowdPins : Prop := CrowdBudget ∧ ManyCounts ∧ ManyVoid

theorem Uses.caps {I Q α : Type} {R : Q → Type} {A : Attacker I Q R α} {o q d h N} (u : Uses A o q d h N) : A.Caps o 1 q d h :=
  (u.1 ..).2 ⟨le_rfl, le_rfl, le_rfl⟩
theorem Uses.sends {I Q α : Type} {R : Q → Type} {A : Attacker I Q R α} {o q d h N} (u : Uses A o q d h N) : Sends o A.shadow N :=
  (u.2 _).2 le_rfl
theorem within {P : Params} {e : ℝ} (h : Precision P e)
    (k : ∀ a ∈ [0, 1], let S := levelKey P a; S.Small ∧ S.s0.inner S.s0 = P.weight ∧ (S.Short P.a ↔ a = 0)) : Within P e := by
  obtain ⟨a, b, s, c, w⟩ := h
  have := (statDist_nonneg ..).trans c
  have := (statDist_nonneg ..).trans (w _ (rules.1 P) _ ((k 0 (by simp)).2.2.2 rfl) (k 0 (by simp)).2.1 0 0)
  exact ⟨le_trans c (by linarith), fun rule p S x y ch z => (w rule p S x y ch z).trans (by linarith)⟩
theorem walkPins : WalkPins := by
  obtain ⟨a, b, c, d⟩ := lemma6; obtain ⟨k, l, m, n⟩ := keys; obtain ⟨a', b', c', d'⟩ := lemma7
  obtain ⟨-, ⟨-, -, s⟩, ⟨u, v, x, y⟩, e, f, g, h⟩ := theorem3
  refine ⟨fun _ _ => rfl, ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, fun _ => .rfl⟩,
    ⟨⟨within a k, within b l, within c m, within d n⟩, lemma5.2.2, ⟨a'.1, b'.1, c'.1, d'.1⟩, s, ⟨u.1, v.1, x.1, y.1⟩,
      ⟨e.1, f.1, g.1, h.1⟩, e.2, f.2, g.2, h.2⟩, fun P S c => ⟨?_, fun e h => ?_⟩⟩
  · exact congrArg ENNReal.toReal ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ _ => trivial)
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := h S c
    exact ⟨a, b, c, fun j => d j j.2, fun j => e j j.2, fun j => f j j.2, fun j => g j j.2, h⟩
theorem gives {S : Step6} [NeZero S.P.q] {root last w ok ε} (a : S.Secrecy root last ∧ S.Pseudorandom root last ∧ S.Lifts ∧ TestLifts S.P)
    (b : S.Unaltered root last ∧ S.Lifts) (r : RestLe root last w ok ε) : Gives S w ok ε := fun rule p q d h N o n =>
  ⟨fun l => have := r q d _ N o n l
    ⟨fun A u => ((a.1 rule p).2 A q d h N u.caps u.sends n).trans (by linarith),
      fun A u => (a.2.1 rule p A q d h N u.caps u.sends n).trans (by linarith)⟩, fun l A u => by
    have := r q d _ N o n l
    have : work q d (h + 2 * N + 18) / 2 ^ S.P.T ≤ 2 ^ w / 2 ^ S.P.T := by gcongr; exact_mod_cast l
    linarith [b.1 rule p A q d h N u.caps u.sends n]⟩
theorem secrecyPins : SecrecyPins := by
  obtain ⟨a, b, c, d, e, f, g⟩ := theorem4; obtain ⟨a', b', c', d', e', f', g'⟩ := theorem5
  obtain ⟨r, l, s, t, u, v, w, -⟩ := secrecyAt
  exact ⟨fun _ _ _ => ⟨rfl, fun _ => ⟨_, rfl⟩⟩, ⟨gives a a' fun q d c N o n x => (r q d c N o n x).trans l.le, gives b b' s, gives c c' t,
      gives d d' v, gives e e' u, gives f f' w, gives g g' tightAt.2.1, gives g g' tightAt.1⟩,
    fun S _ q d h N n => ⟨fun _ _ k A u => k A q d h N u.caps u.sends n, fun ⟨a, b, c, d, e, f, x, y⟩ => ⟨⟨a, b, c, d, e, f⟩,
      fun A v u => (x A _ _ _ _ u.caps u.sends n v).1, fun A u => let k := y A _ _ _ _ u.caps u.sends n; ⟨k.1, k.2.1⟩⟩,
      fun t rule b A u => let k := t rule b A _ _ _ _ u.caps u.sends; ⟨k.1, k.2.1⟩⟩⟩
theorem manyCounts : ManyCounts := by
  obtain ⟨a, -, b, -, c, -, d⟩ := manyKeys
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .rfl, ⟨a.2.2, ?_⟩, ⟨b.2.2, ?_⟩, ⟨c.2.2, ?_⟩, d.2.2, ?_⟩ <;>
    exact fun m rule n j q d h N l => ⟨fun A u => (m rule n j).1 A q d h N u.caps u.sends l, fun A u => (m rule n j).2 A q d h N u.caps u.sends l⟩
theorem crowdPins : CrowdPins := by
  refine ⟨⟨fun _ _ _ _ A _ _ _ _ u _ => ⟨fun H _ a _ b _ c _ e n => H A _ _ _ _ ((u.1 ..).2 ⟨a, b, c⟩) ((u.2 _).2 e) n rfl,
    fun H _ _ _ _ _ c s n e => let ⟨a, b, c⟩ := (u.1 ..).1 (e ▸ c); H _ a _ b _ c _ ((u.2 _).1 (e ▸ s)) n⟩, fun P rule n => ?_⟩,
    manyCounts, fun q d h => ⟨fun hq => ?_, ?_, ?_⟩⟩
  · let x : Input := ⟨[], by simp⟩
    have r : ∀ c, Nonempty (((scheme P rule).system (crowd P rule (n + 1))).Reply c) := fun
      | .output _ | .act (.corrupt _) => ⟨none⟩ | .act (.prove ..) => ⟨none, [], none, []⟩ | .peek e => e.elim
    exact ⟨busy_two (fun | .inl c => r c | .inr _ => ⟨none⟩) (.inr (Fin.last n, x)) True,
      busy_two r (.act (.prove (Fin.last n) x 0)) (0, x, [])⟩
  · generalize e : 8 * 2 ^ 28 + 8193 * 2 ^ 64 + h + 2 * 2 ^ 64 + 8 = H
    have hH : (2 : ℝ) ^ 77 ≤ H := by exact_mod_cast (by omega : 2 ^ 77 ≤ H)
    have w : (H : ℝ) ≤ work q d H := by
      unfold work; nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) H), Real.sqrt_nonneg H, Real.sqrt_nonneg (q * d)]
    have : (1 / 2 ^ 29 : ℝ) ≤ √(work q d H / 2 ^ 135) := Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith)
    rw [rest, if_neg hq]
    norm_num at *; linarith
  · have := rest_ge 135 99 q d h (2 ^ 64); norm_num at this ⊢; linarith
  · have := rest_ge 135 90 q d h (2 ^ 64); norm_num at this ⊢; linarith
end Vrf.Lattice.Witness

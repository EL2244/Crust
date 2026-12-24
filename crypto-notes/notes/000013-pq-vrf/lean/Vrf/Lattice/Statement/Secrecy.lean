import Vrf.Lattice.Statement.Simulator
import Vrf.Lattice.Statement.Step6
import Vrf.Core.Statement.Laws
/-! # Secrecy and strong unforgeability (proofs.md, sections 6 and 7)

Each reduction is code around the attacker, which it runs once. It solves module-LWE beside the random oracle. -/
noncomputable section
namespace Vrf.Lattice
open Classical Common Core Quantum Streams Vrf.Streams
variable (P : Params) [NeZero P.q]

/-! ## The problems -/
def modq (q : ℕ) {n : ℕ} (v : Vec n) : Fin n → Ring q := fun i => Digest.Poly.map (Int.castRingHom _) (v i)
def ternaryVec (q n : ℕ) : PMF (Fin n → Ring q) := (vecLaw tern n).map (modq q)
/-- Ternary, of the weight of s_0. -/
def weightVec : PMF (Fin P.n0 → Ring P.L1.q) := (idealSecrets P).map fun S => modq _ S.s0
abbrev Instance (q m k : ℕ) := Matrix (Fin m) (Fin k) (Ring q) × (Fin m → Ring q)

/-! ## Step 5: the key -/
/-- Layers up to i from U, and the later ones honest. -/
def Head.mix {P : Params} (i : ℕ) (U K : Head P) : Head P :=
  ⟨if 1 ≤ i then U.K1 else K.K1, if 2 ≤ i then U.K2 else K.K2, if 3 ≤ i then U.K3 else K.K3, if 4 ≤ i then U.K4 else K.K4,
    if 5 ≤ i then U.K5 else K.K5, if 6 ≤ i then U.K6 else K.K6⟩
/-- The game in which t_1 to t_i are uniform, after `put` has changed one of them. The stream at each point p passes through `patch j p`. -/
def hybrid {J : Type} (i : ℕ) (patch : J → Bytes → P.Stream → P.Stream) (put : J → Secrets P → Head P → Head P) :
    Code (Fin 1 → Bytes) (Reply P) Prop J (fun _ : Bytes => P.Stream) Prop :=
  let H (j : J) (p : Bytes) : Hashing P P.Stream := patch j p <$> call p
  simCode (D := J × Vec P.n6) (fun j => do
      let A ← (shared P).via (H j); let S ← sample (idealSecrets P)
      let K := Head.mix i (put j S (← sample (uniformHead P A))) (.make A S)
      pure (⟨K, .make (.draw _ _ _ P.q (← xof P 2 K.bytes)) S, ← sample (repeatsLaw P)⟩, j, S.k))
    (fun d => H d.2.1) fun d x => do
      let w := dot P (inputVec P (← hash P d.1.pk x 0 [])) d.2.2
      pure (claimOf P w, digits P w)
/-- The reduction for layer i. From (M, u) it puts -M into XOF(0, LE_1(i)), and `set` makes t_i the message plus u. -/
def keyReduction (i q r n n' : ℕ) [NeZero q] (msg : Secrets P → Blocks r n) (set : Head P → Blocks r n → Head P) :=
  hybrid P (J := Instance q (r * n) n') i
    (fun z p s => if p = xofIn P 0 [Fin.ofNat 256 i] then plantMat s fun a l => -z.1 (finProdFinEquiv (a, l)) else s)
    fun z S U => set U fun a l => coef (· % q) (msg S a l + liftVec z.2 (finProdFinEquiv (a, l)))
def red1 := keyReduction P 1 P.L1.q _ _ P.n0 (fun S => P.L1.message S.s1) fun U t => { U with K1.t := t }
def red2 := keyReduction P 2 P.L2.q _ _ P.n1 (fun S => P.L2.message S.s2) fun U t => { U with K2.t := t }
def red3 := keyReduction P 3 P.q _ _ P.n2 (fun S => fanMessage P.Δ 1 4 S.s3) fun U t => { U with K3.t := t }
def red4 := keyReduction P 4 P.q _ _ P.n2 (fun S => fanMessage P.Δ 4 4 S.s4) fun U t => { U with K4.t := t }
def red5 := keyReduction P 5 P.q _ _ P.n2 (fun S => fanMessage P.Δ 16 4 S.s5) fun U t => { U with K5.t := t }
def red6 := keyReduction P 6 P.q _ _ P.n2 (fun S => fanMessage P.Δ 64 P.r6 S.k) fun U t => { U with K6.t := t }
/-- ε_0 + ε_1 + 4ε_2, at these reductions. Layers 3 to 5 use as many samples as they have rows. -/
def keyTerms (A : Player P Prop) : ℝ :=
  |mlwe (rom P) (weightVec P) (ternaryVec _ _) ((red1 P).run A)| + |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red2 P).run A)| +
  |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red3 P).run A)| + |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red4 P).run A)| +
  |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red5 P).run A)| + |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red6 P).run A)|
end Vrf.Lattice

/-! ## Step 6: the function -/
namespace Vrf.Lattice.Claims.Step6
open Classical Common Core Quantum Streams Qrom
variable (S : Step6) [NeZero S.P.q]
/-- The first m coefficients. -/
def shown : Ring S.Q' →+ S.Low := .mk' (fun a i => a (pos S.P i)) fun _ _ => rfl
/-- The setting of `Qrom.Rerand`. Only its coin, its maps and its fragile set enter the reduction. -/
def rerand : Rerand.Setting := S.setting (K := S.Wide) (I := Instance S.Q' S.P.bind S.P.n6) (X := Input)
  (do let s ← ternaryVec _ _; let e ← ternaryVec _ (S.P.bind + S.M); let M ← unif (Matrix _ _ (Ring S.Q'))
      pure (s, (M, M.mulVec s + fun i => e (.castAdd _ i)), fun n => S.shown (e (.natAdd _ n))))
  (unif _) (fun s => S.shown.comp (dotProductBilin (Ring S.Q') (Ring S.Q') s).toAddMonoidHom)
  (fun s l => .of fun u => (s l u).valMinAbs) fun _ _ claim digits => (claim, digits)
/-- Reduction modulo q. -/
def down (a : Ring S.Q') : Ring S.P.q := .of fun u => (a u).val
/-- The attacker's surroundings: eight samples modulo q give A_7 and t_7, and H(0, ·) under this key returns the b of `Rerand`. -/
def around : Code (Fin 1 → Bytes) (Reply S.P) Prop S.rerand.I (Two (fun _ : Bytes => S.P.Stream) S.rerand.Reply) Prop :=
  let T := Two (fun _ : Bytes => S.P.Stream) S.rerand.Reply
  let plant (z : S.rerand.I) (σ : S.P.Stream) := plantMat σ fun (_ : Fin 1) i l => -S.down (z.1 i l)
  simCode (D := S.rerand.I) (fun z => do
      let K ← sample (uniformHead S.P (← left (shared S.P)))
      let A7 := Mat.draw _ _ _ S.P.q (plant z (← left (xof S.P 2 K.bytes)))
      pure (⟨K, ⟨fun _ => liftVec fun i => S.down (z.2 i), A7⟩, ← sample (repeatsLaw S.P)⟩, z))
    (fun d p => do
      let σ ← call (R := T) (.inl p)
      match inputOf S.P d.1.pk 0 (fun _ => []) p with
      | some x => plantVec σ <$> call (R := T) (.inr (.hash x))
      | none => pure (if p = xofIn S.P 2 d.1.K.bytes then plant d.2 σ else σ))
    fun _ x => call (R := T) (.inr (.request x))
/-- The advantage of the reduction that says `v` at a fragile value: all of `bind` samples, and m coefficients of each of M more. -/
def term (v : Prop) (A : Player S.P Prop) : ℝ :=
  mlweShown (rom S.P) (ternaryVec S.Q' S.P.n6) (ternaryVec _ (S.P.bind + S.M))
    (fun u => (fun i => u (.castAdd _ i), fun n => S.shown (u (.natAdd _ n)))) fun z =>
    (S.rerand.reduction _ (some v)).run (S.around.run A) ((z.1.submatrix (.castAdd _) id, z.2.1), fun n => (z.1 (.natAdd _ n), z.2.2 n))
/-- The seven advantages. The last has one reduction for each sign of δ. -/
def lattices (A : Player S.P Prop) : ℝ := keyTerms S.P A + max |S.term True A| |S.term False A|

/-! ## The theorems -/
/-- An attacker with q quantum queries in d rounds, h classical ones and N ≤ 2^64 requests. The work counts two honest calls for
each request and eight for the key. -/
def Honest (P : Params) {α : Type} (claim : Attacker (Fin 1 → Bytes) _ (Reply P) α → (q d h N : ℕ) → Prop) : Prop :=
  ∀ A q d h N, A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N → N ≤ 2 ^ 64 → claim A q d h N
/-- The terms beside the lattice problems, and their form for a classical attacker. -/
def rest (root last : ℕ) (q d h N : ℕ) : ℝ :=
  (if q = 0 then work q d h / 2 ^ root else √(work q d h / 2 ^ root)) + (N + 1) / 2 ^ last
/-- **Theorem 4.** -/
def Secrecy (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → (simulator S.P rule).Still (fun _ => unif Output) 3 ∧
  Honest S.P fun A q d h N => (simulator S.P rule).delta (rom S.P) (fun _ => unif Output) A.shadow ≤
    S.lattices A.shadow + rest root last q d (h + 2 * N + 8) N
/-- Pseudorandomness costs twice as much. N counts requests and challenges. -/
def Pseudorandom (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → let U := user S.P rule; let μ := fun _ => unif Output
  ∀ (A : Attacker _ _ U.Tests Prop) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N → N ≤ 2 ^ 64 →
    |U.pseudorandom (rom S.P) μ A.shadow| ≤ S.lattices ((U.answers μ true).run A.shadow) +
      S.lattices ((U.answers μ false).run A.shadow) + 2 * rest root last q d (h + 2 * N + 8) N
/-- Notes the proofs that the attacker is given, and tests its last word by Verify. -/
def tester (P : Params) : Code (Fin 1 → Bytes) (Reply P) (Fin 1 × Input × Bytes) (Fin 1 → Bytes) (Reply P) Prop where
  σ := Bytes × List (Input × Option Bytes)
  first pk := pure (pk, pk 0, [])
  host
    | .inr (.act (.prove i x rnd)), s => (fun r => (r, s.1, (x, r.1) :: s.2)) <$> call (R := Reply P) (.inr (.act (.prove i x rnd)))
    | c, s => (·, s) <$> call c
  last g s := (fun v => v ≠ none ∧ (g.2.1, some g.2.2) ∉ s.2) <$> left (verify P s.1 g.2.1 g.2.2)
/-- **Theorem 5.** The verifier's ten calls count too. -/
def Unaltered (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → Honest S.P fun A q d h N =>
  (user S.P rule).chance (rom S.P) (Scheme.mauls _) A.shadow ≤ work q d (h + 2 * N + 18) / 2 ^ S.P.T +
    S.lattices ((tester S.P).run A.shadow) + rest root last q d (h + 2 * N + 18) N
/-- A reduction of step 5 is a circuit with the attacker's queries and rounds, one call for each query. -/
def KeyLifts {J : Type} (c : Code (Fin 1 → Bytes) (Reply S.P) Prop J (fun _ : Bytes => S.P.Stream) Prop) : Prop :=
  Honest S.P fun A q d h N => (A.inside c).Within (fun _ => true) (Law.Plain (fun _ => true) · 1) q d (h + 2 * N + 7) ∧
    ∀ z, Same (c.run A.shadow z) ((A.inside c).shadow z)
/-- **The lifts.** The last reduction makes two calls for a query: the hash, and its private oracle of subsets. The tester adds ten. -/
def Lifts : Prop := S.KeyLifts (red1 S.P) ∧ S.KeyLifts (red2 S.P) ∧ S.KeyLifts (red3 S.P) ∧ S.KeyLifts (red4 S.P) ∧
  S.KeyLifts (red5 S.P) ∧ S.KeyLifts (red6 S.P) ∧
  (Honest S.P fun A q d h N => ∀ v, let L := S.rerand.reduction (fun _ : Bytes => S.P.Stream) (some v)
    ((A.inside S.around).through L).Within (fun _ => true) (Law.Plain (fun _ => true) · 2) q d (2 * h + 3 * N + 7) ∧
    ∀ z, Same (L.run (S.around.run A.shadow) z) (aside L.ν (((A.inside S.around).through L).shadow z))) ∧
  Honest S.P fun A q d h N => (A.inside (tester S.P)).Caps Sum.isLeft 1 q d (h + 10) ∧ Sends Sum.isLeft (A.inside (tester S.P)).shadow N ∧
    ∀ z, Same ((tester S.P).run A.shadow z) ((A.inside (tester S.P)).shadow z)
/-- The two players that `Pseudorandom` makes of a tester keep its counts, so `Lifts` applies to them. -/
def TestLifts (P : Params) : Prop := ∀ rule b, let U := user P rule; let c := U.answers (fun _ => unif Output) b
  ∀ (A : Attacker _ _ U.Tests Prop) (q d h N : ℕ), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow N →
    (A.inside c).Caps Sum.isLeft 1 q d h ∧ Sends Sum.isLeft (A.inside c).shadow N ∧ ∀ z, Same (c.run A.shadow z) ((A.inside c).shadow z)
end Vrf.Lattice.Claims.Step6

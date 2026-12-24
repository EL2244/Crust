import Vrf.Lattice.Statement
import Vrf.Lattice.Proof.Claims.Setting
import Vrf.Lattice.Proof.Walk.Plan
import Vrf.Lattice.Proof.Bytes.Main
import Vrf.Qrom.Statement.Played
/-! # The games between the two ends of Theorem 4, and one claim for each hop -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Quantum Streams Qrom Claims
variable (P : Params)

/-- One quantum attacker plays D, with q queries in d rounds, h classical ones and N requests. -/
def Fair (D : Player P Prop) (q d h N : ℕ) : Prop := Played Sum.isLeft Sum.isLeft 1 q d h D ∧ Sends Sum.isLeft D N
/-- What the hops use of the parameters. -/
structure Ok : Prop where
  (sized : P.Sized) (long : Long P) (fits : Claims.Fits P) (μ : P.logμ ≤ 8) (big : 2 < P.q)
/-- The price of hiding, in its additive form. -/
def gain (q d h : ℕ) (ε : ℝ) : ℝ := h * ε + 2 * √(q * d * ε)

/-! ## The honest prover, with its coins and attempts as parameters -/
abbrev Key := Public P × Secrets P
abbrev Memo := List ((Input × Seed) × Option Bytes × Leak P)
def keyFrom (S : Secrets P) (repeats : List Bool) : Hashing P (Key P) := do
  let K := Head.make (← shared P) S
  pure (⟨K, .make (.draw _ _ _ P.q (← xof P 2 K.bytes)) S, repeats⟩, S)
def idealKey : Hashing P (Key P) := do let S ← sample (idealSecrets P); keyFrom P S (← sample (repeatsLaw P))
section
variable {P} {G : Type} {RG : G → Type} (H : Bytes → Prog G RG P.Stream)
/-- An attempt on the coins s. -/
def tryOn (rule : Rule) (r : Walk.Request P) (s : P.Stream) : Prog G RG (Verdict P) := do
  let y := drawState P s
  let ch ← H (r.2.point y)
  pure (r.2.judge (walk rule r.1 (challenge ch) (fun j => coin P s (P.draws + j)) y))
variable (att : Walk.Request P → Seed → ℕ → Prog G RG (Verdict P))
def proveBy (k : Key P) (x : Input) (rnd : Seed) : Prog G RG (Option Bytes × Leak P) := do
  let b := inputVec P (← H (hashIn P k.1.pk x 0 []))
  match claimOf P (dot P b k.2.k) with
  | none => pure (none, k.1.repeats, none, [])
  | some c => do
    let r ← untilBody (att (k.2, ⟨k.1.K, k.1.K7, k.1.pk, x, b, c⟩) rnd) (List.range 4096)
    pure (r.1.map (· ++ c), k.1.repeats, some c, r.2)
/-- If memo holds, a repeated request gets the answer that was noted. -/
def honest (memo : Bool) (first : Prog G RG (Key P)) : Code (Fin 1 → Bytes) (Reply P) Prop Unit RG Prop where
  σ := Key P × Memo P
  first _ := (fun k => (fun _ => k.1.pk, k, [])) <$> first
  host
    | .inl p, s => (·, s) <$> H p
    | .inr (.output e), s => do
      let b := inputVec P (← H (hashIn P s.1.1.pk e.2 0 []))
      pure (some (output (← H (hashIn P s.1.1.pk e.2 2 (digits P (dot P b s.1.2.k))))), s)
    | .inr (.act (.prove _ x rnd)), s => match (if memo then s.2.find? (·.1 = (x, rnd)) else none) with
      | some e => pure (e.2, s)
      | none => (fun a => (a, s.1, ((x, rnd), a) :: s.2)) <$> proveBy H att s.1 x rnd
    | .inr (.act (.corrupt _)), s => pure (none, s)
    | .inr (.peek e), _ => e.elim
  last a _ := pure a
end

/-! ## The games -/
variable (rule : Rule) (D : Player P Prop)
def realGame : ℝ := (user P rule).real (rom P) D
/-- The private streams: one for the key, and one for each pk, x, rnd and attempt. -/
abbrev Cell := Option (Bytes × Input × Seed × ℕ)
abbrev Celled : Bytes ⊕ Cell → Type := Two (fun _ => P.Stream) fun _ => P.Stream
def cellCode : Code (Fin 1 → Bytes) (Reply P) Prop Unit (Celled P) Prop :=
  let H (p : Bytes) : Prog _ (Celled P) P.Stream := call (R := Celled P) (.inl p)
  honest H (fun r rnd a => do tryOn H rule r (← call (R := Celled P) (.inr (some (r.2.pk, r.2.x, rnd, a))))) false do
    let s ← call (R := Celled P) (.inr none)
    left (keyFrom P (.draw P s) (Secrets.repeats P s))
/-- The streams that depend on the seed are private. -/
def cellGame : ℝ := (rom P).Pr (aside (fun _ => unif P.Stream) ((cellCode P rule).run D ()))
/-- Ideal secrets, fresh coins for each attempt, and noted answers. -/
def freshGame : ℝ := (rom P).Pr
  ((honest (P := P) call (fun r _ _ => do tryOn call rule r (← sample (unif P.Stream))) true (idealKey P)).run D ())
abbrev Calls := Aborts.Call Bytes Bytes (Walk.Request P)
abbrev Answers : Calls P → Type := Aborts.Call.Reply (fun _ => P.Stream) P.Stream (Verdict P)
/-- The points of H(1, ·) under keys of the right length stand apart. -/
def route (p : Bytes) : Prog (Calls P) (Answers P) P.Stream :=
  if kind P p = .hash 1 then call (R := Answers P) (.hash p) else call (R := Answers P) (.other p)
/-- All that surrounds the attempts. -/
def outside (k : Key P) : Aborts.Player (fun _ : Bytes => P.Stream) Bytes P.Stream (Walk.Request P) (Verdict P) :=
  (honest (route P) (fun r _ _ => call (R := Answers P) (.attempt r)) true (pure k)).run D ()
def simGame : ℝ := Aborts.simulated (rom P) (idealKey P) (outside P D) fun r => Walk.simulate r.2
/-- The mean number of attempts in that game. -/
def tries : ℝ := Aborts.attempts (rom P) (idealKey P) (outside P D) fun r => Walk.simulate r.2
variable [NeZero P.q]
/-- t_1 to t_i are uniform. -/
def hyb (i : ℕ) : ℝ := (rom P).Pr ((hybrid P (J := Unit) i (fun _ _ s => s) fun _ _ U => U).run D ())
abbrev Valued : Bytes ⊕ Input → Type := Two (fun _ => P.Stream) fun _ => Value P
def uniformKey : Hashing P (Public P) := do
  let K ← sample (uniformHead P (← shared P))
  pure ⟨K, ⟨← sample (uniformT P.q _ _), .draw _ _ _ P.q (← xof P 2 K.bytes)⟩, ← sample (repeatsLaw P)⟩
def uniformCode : Code (Fin 1 → Bytes) (Reply P) Prop Unit (Valued P) Prop :=
  simCode (D := Unit) (fun _ => (·, ()) <$> left (uniformKey P)) (fun _ p => call (R := Valued P) (.inl p))
    fun _ x => (fun w => (claimOf P (lift P w), digits P (lift P w))) <$> call (R := Valued P) (.inr x)
/-- The game after step 6: the whole key is uniform, and a private oracle gives the scalars of each input. -/
def uniformGame : ℝ := (rom P).Pr (aside (fun _ => unif (Value P)) ((uniformCode P).run D ()))
def idealGame : ℝ := (rom P).Pr (((simulator P rule).game fun _ => unif Output).run D ())

/-! ## The hops -/
/-- A claim on each set of parameters, rule and player. -/
def Hop (claim : (P : Params) → [NeZero P.q] → Rule → Player P Prop → (q d h N : ℕ) → Prop) : Prop :=
  ∀ (P : Params) [NeZero P.q] rule D q d h N, Ok P → Fair P D q d h N → claim P rule D q d h N
/-- Step 1. -/
def Coins : Prop := Hop fun P _ rule D q d h _ => |realGame P rule D - cellGame P rule D| ≤ gain q d h (2⁻¹ ^ 256)
def Fresh : Prop := Hop fun P _ rule D _ _ _ _ => |cellGame P rule D - freshGame P rule D| ≤ 256 * P.n0 / 2 ^ 191 + 2⁻¹ ^ 3000
/-- Steps 2 to 4. -/
def Aborted : Prop := Aborts.Claim → Hop fun P _ rule D q d h N => ∀ (a b : ℝ) (c : ℕ), Precise P rule → ShortKeys P a →
  Walk.Ready P b → Tags P c → let n : ℝ := 4096 * N; let e : ℝ := 2⁻¹ ^ (c / 2)
  let gap := |freshGame P rule D - simGame P D|; let base := 2⁻¹ ^ a + 2⁻¹ ^ b * tries P D
  gap ≤ base + 3 * √((work q d h + n) * 7 * n * e) ∧ (q = 0 → gap ≤ base + (h + n) * 7 * n * e)
def Tries : Prop := Hop fun P _ _ D q d h N => ∀ r : ℝ, 0 < r → Succeeds P r →
  tries P D ≤ N / r + 4096 * N * (2⁻¹ ^ 60 + work q d (h + 2 * N) * 2⁻¹ ^ 240)
def Simulated : Prop := Hop fun P _ _ D _ _ _ _ => simGame P D = hyb P D 0
/-- Step 5. -/
def Keys : Prop := Hop fun P _ _ D _ _ _ _ => |hyb P D 0 - hyb P D 6| ≤ keyTerms P D + 6 * 2⁻¹ ^ 3000
/-- Step 6. -/
def Hop6 (claim : (S : Step6) → [NeZero S.P.q] → Player S.P Prop → (q d h N : ℕ) → Prop) : Prop :=
  ∀ (S : Step6) [NeZero S.P.q] D q d h N, Ok S.P → Fair S.P D q d h N → claim S D q d h N
def Enter : Prop := Hop6 fun S _ D _ _ _ _ => |hyb S.P D 6 - S.rerand.real (rom S.P) (S.around.run D)| ≤ 2⁻¹ ^ 3000
def Mixed : Prop := Hop6 fun S _ D q d h N => ∀ ψ lucky twice, S.Bears ψ lucky twice → let ε : ℝ := 1 / 2 ^ (4 * S.P.T + 1)
  |S.rerand.real (rom S.P) (S.around.run D) - S.rerand.ideal (rom S.P) (S.around.run D)| ≤
    max |S.termWith ψ True D| |S.termWith ψ False D| +
    N * (fragile S.P S.B : ℚ) + 2 * gain q d (h + 2 * N) (ε + 1 / 2 ^ lucky) + 2 * gain q d (h + 2 * N) ε
def Leave : Prop := Hop6 fun S _ D _ _ _ _ => S.rerand.ideal (rom S.P) (S.around.run D) = uniformGame S.P D
/-- Step 7. -/
def Outputs : Prop := Hop fun P _ rule D q d h _ => |uniformGame P D - idealGame P rule D| ≤ gain q d h (2⁻¹ ^ (P.m * P.β))

/-! ## What the hops add up to -/
/-- Both ends, for players: the game after step 6 (for Theorem 5) and the ideal game. -/
def ReachedWith (S : Step6) [NeZero S.P.q] (ψ : PMF ℤ) (root last : ℕ) : Prop :=
  ∀ rule, Precise S.P rule → ∀ D q d h N, Fair S.P D q d h N → N ≤ 2 ^ 64 →
  let b := S.latticesWith ψ D + Step6.rest root last q d (h + 2 * N + 8) N
  |realGame S.P rule D - uniformGame S.P D| ≤ b ∧ |realGame S.P rule D - idealGame S.P rule D| ≤ b
abbrev Reached (S : Step6) [NeZero S.P.q] := ReachedWith S Vrf.Streams.tern

/-! ## Ternary noise is a case -/
section
variable (S : Step6) [NeZero S.P.q]
omit [NeZero S.P.q] in
theorem noise_tern : S.noise Vrf.Streams.tern = ternaryVec _ _ := by simp only [Step6.noise, ite_self]; rfl
theorem term_tern : S.termWith Vrf.Streams.tern = S.term := by
  funext v A; rw [Step6.termWith, noise_tern]; rfl
theorem lattices_tern : S.latticesWith Vrf.Streams.tern = S.lattices := by
  funext A; rw [Step6.latticesWith, term_tern]; rfl
theorem claims_tern : S.SecrecyWith Vrf.Streams.tern = S.Secrecy ∧ S.PseudorandomWith Vrf.Streams.tern = S.Pseudorandom ∧
    S.UnalteredWith Vrf.Streams.tern = S.Unaltered := by
  refine ⟨?_, ?_, ?_⟩ <;> funext root last
  · rw [Step6.SecrecyWith, lattices_tern]; rfl
  · rw [Step6.PseudorandomWith, lattices_tern]; rfl
  · rw [Step6.UnalteredWith, lattices_tern]; rfl
end
end Vrf.Lattice.Secrecy

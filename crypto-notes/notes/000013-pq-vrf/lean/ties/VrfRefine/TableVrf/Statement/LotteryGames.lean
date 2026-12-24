import VrfRefine.TableVrf.Statement.Games
import VrfRefine.TableVrf.Statement.Lottery
import Vrf.Hash.Lottery.Statement
/-! # The lottery's games, played with the crate

Each game of Vrf.Hash.Lottery is written again at a fixed hash g, with the translated calls in place of claim, candidate and verify.
For a slot, the calls are handed the beacons up to its epoch. -/
noncomputable section
namespace VrfRefine.TableVrf.Lottery
open Classical Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash Vrf.Hash.Lottery Vrf.Core Common Quantum Quantum.Textbook lottery
variable (X : Ext) (t : terms.Terms) (T : Terms)
def rate (ρ : Rate) : terms.Rate := ⟨word ρ.num, word ρ.den⟩
/-- The beacons of the epochs below n, of which there are at most 2^20. -/
def supply (β : Beacons) (n : ℕ) : draw.Beacons := ⟨0#u32, .from ((List.range (min n (2 ^ 20))).map fun e => arr 32#usize (β e))
  (by have := Usize.bounds_eq; simp only [List.length_map, List.length_range]; scalar_tac)⟩
def verifyOf (pk account : Node) (β : Beacons) (c : Fin T.slots) (ρ : Rate) (π : Terms.Ticket) : Option Node :=
  (got (onSlice (.ofFn pk) fun k => onSlice (wire π) fun p =>
    check t (arr 32#usize account) (supply β (c / T.epoch + 1)) (rate ρ) k (word c) p)).map (Rust.fixed 32 ·.val)
def holder (s account : Node) : Result owner.SecretKey :=
  types.Seed.from_bytes (arr 32#usize s) >>= (owner.SecretKey.generate · t (arr 32#usize account))
def keyOf (s account : Node) : Node := (got do
  let k ← holder X t s account; let u ← owner.SecretKey.impl.public_key k; let b ← u.to_bytes; ok (some (Rust.fixed 32 b.val))).getD 0
/-- Runs the schedule until it reaches or passes the slot c, and returns the candidate there. -/
def reach (B : draw.Beacons) (c : U32) : owner.SecretKey → Result (Option owner.Candidate) := loop fun k =>
  k.next_candidate B >>= fun
    | (.Ok (some u), k') => owner.Candidate.impl.slot u >>= fun s =>
        ok (if s.val < c.val then .cont k' else .done (if s = c then some u else none))
    | _ => ok (.done none)
/-- An owner's calls for one slot: a new key, the start of the window, the schedule, and the claim. -/
def claimCall (s account : Node) (β : Beacons) (c : Fin T.slots) (ρ : Rate) : Result (Option (Node × Terms.Ticket)) := do
  let k ← holder X t s account; let k ← k.seek_window (word c); let u ← reach X (supply β (c / T.epoch + 1)) (word c) k
  u.elim (ok none) fun u => u.claim (rate ρ) >>= fun
    | .Ok (some (y, π)) => ok (some (full y, Chain.proof π))
    | _ => ok none
def claimOf (s account : Node) (β : Beacons) (c : Fin T.slots) (ρ : Rate) := got (claimCall X t T s account β c ρ)
/-- These calls return, and give the model's values. Every candidate wins at the cap, so a claim there shows its output. -/
def Runs : Prop := ∀ g X, Computes g X → ∀ t T, IsTerms t T → ∀ account β c,
  (∀ pk ρ π, verifyOf X t T pk account β c ρ π = T.verify (M := Id) (onDraws g) pk account β c ρ π) ∧
  ∀ s, let pk := ChainTree.key (M := Id) (onDraws g) T.shape s
    keyOf X t s account = pk ∧ (∀ ρ, claimOf X t T s account β c ρ = T.claim (M := Id) (onDraws g) s pk account β c ρ) ∧
    (∀ ρ, ∃ u, claimCall X t T s account β c ρ = ok u) ∧
    (claimOf X t T s account β c T.cap).map (·.1) =
      (T.candidate (M := Id) (T.outputs (M := Id) (onDraws g) s pk) account β c).map (·.output)

variable (g : Bytes → Node)
def accepted {ι : Type} {k : ℕ} (on : ι → Node × Node × Beacons) (l : Fin k → ι × T.Claim) : List ((ι × ℕ) × Node) :=
  (List.ofFn fun j => let c := l j; let u := on c.1
    (verifyOf X t T u.1 u.2.1 u.2.2 c.2.1 c.2.2.1 c.2.2.2).map ((c.1, (c.2.1 : ℕ)), ·)).reduceOption
def errs (A : Node → Program Bytes Node (Node × Beacons × Fin T.slots × Rate)) : ℝ := (Env.fixed g).Pr do
  let s ← sample (unif Node); let (a, β, c, ρ) ← A s
  pure (∃ u ∈ claimOf X t T s a β c ρ, verifyOf X t T (keyOf X t s a) a β c ρ u.2 ≠ some u.1)
def forks (k : ℕ) (A : Program Bytes Node ((Node × Node × Beacons) × (Fin k → Unit × T.Claim))) : ℝ := (Env.fixed g).Pr do
  let σ ← A; pure (T.Forked (accepted X t T (fun _ => σ.1) σ.2))
def steers {a : ℕ} {N : Type} (χ : Terms.Entry a N → PMF Beacons) (W : Terms.Pattern a N) (k : ℕ)
    (A : Bias.Owner Bytes Node (Terms.Entry a N) Beacons (Fin k → Fin a × T.Claim)) : ℝ := late g χ (fun f σ =>
  pure (Bias.Holds (fun l => Function.Injective f.1.1 ∧ W f l) (accepted X t T (fun i => ((f.1.1 i).1, (f.1.1 i).2, f.2)) σ))) A
/-- The real game of secrecy. -/
def game {n : ℕ} (account : Fin n → Node) : Quantum.Code (Fin n → Node) (Two (Nodes Bytes) (T.Reply n)) Prop Unit (Nodes Bytes) Prop where
  σ := (Fin n → Node) × List Node
  first _ := (fun s => (fun i => keyOf X t (s i) (account i), s, [])) <$> each n fun _ => sample (unif Node)
  host
    | .inl x, s => (·, s) <$> call x
    | .inr (.beacon b), s => pure ((), s.1, s.2 ++ [b])
    | .inr (.value i c), s =>
        pure (if T.Due s.2 c then (claimOf X t T (s.1 i) (account i) (Terms.known s.2) c T.cap).map (·.1) else none, s)
    | .inr (.claim i c ρ), s => pure (if T.Due s.2 c then claimOf X t T (s.1 i) (account i) (Terms.known s.2) c ρ else none, s)
  last a _ := pure a
/-- These four games have the model's values in the random oracle model. -/
def Plays : Prop := ∀ e : Point Node Node Draw ↪ Bytes, (∀ p, e p = Lottery.bytes p) → ∀ F : (Bytes → Node) → Ext,
  (∀ g, Computes g (F g)) → ∀ t T, IsTerms t T →
  (∀ A, avg (fun g => errs (F g) t T g A) = T.errs e A) ∧ (∀ k A, avg (fun g => forks (F g) t T g k A) = T.forks e k A) ∧
  (∀ a N χ W k A, avg (fun g => steers (a := a) (N := N) (F g) t T g χ W k A) = T.steers e χ W k A) ∧
  ∀ n (account : Fin n → Node) A, avg (fun g => (Env.fixed g).Pr ((game (F g) t T account).run A ())) = T.real e account A
/-- False tickets and forks with the code, at the model's figures. -/
def Safe : Prop := ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) → ∀ t T, IsTerms t T →
  (∀ A, let N : ℝ := T.makes + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1)); avg (fun g => errs (F g) t T g A) ≤ N ^ 2 / 2 ^ 256) ∧
  ∀ k : ℕ, Bias.Both (fun _ => true)
    (fun A q => let N : ℝ := q + k * T.checks; avg (fun g => forks (F g) t T g k A) ≤ 3 * N ^ 2 / 2 ^ 256)
    fun A q => let N : ℝ := q + k * T.checks; avg (fun g => forks (F g) t T g k A) ≤ 30 * N ^ 3 / 2 ^ 256
/-- Bias with the code, against ideal lotteries. -/
def Fair : Prop := ∀ F : (Bytes → Node) → Ext, (∀ g, Computes g (F g)) → ∀ t T, IsTerms t T → ∀ (N : Type) (a k : ℕ)
  (χ : Terms.Entry a N → PMF Beacons) (W : Terms.Pattern a N) (μ : ℝ), 0 ≤ μ → (∀ f, ∀ j < T.slots / T.epoch, ∀ b, pr (χ f) (· j = b) ≤ μ) →
  let P (b : Bool) A (q : ℕ) := Bias.Within (q + k * T.checks + a) (3 / 2 ^ 256) μ b (avg fun g => steers (F g) t T g χ W k A)
    (T.allowed χ W A + a * T.slots * T.slip)
  Bias.Both Sum.isLeft (P false) (P true)
/-- Secrecy with the code, against the model's ideal game and simulator. -/
def Secret : Prop := ∀ e : Point Node Node Draw ↪ Bytes, (∀ p, e p = Lottery.bytes p) → ∀ F : (Bytes → Node) → Ext,
  (∀ g, Computes g (F g)) → ∀ t T, IsTerms t T → ∀ (n : ℕ) (account : Fin n → Node) A (q d h : ℕ), Delay.Plays Sum.isLeft q d h A →
  let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
  |avg (fun g => (Env.fixed g).Pr ((game (F g) t T account).run A ())) - (T.named e account).ideal T A| ≤
    2 * √(q * d * δ) + h * δ + (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip
end VrfRefine.TableVrf.Lottery

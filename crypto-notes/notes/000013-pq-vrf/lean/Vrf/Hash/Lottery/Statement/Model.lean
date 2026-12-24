import Vrf.Hash.Statement.Model
/-! # The spend-on-win lottery

The algorithms of rust/src/lottery, for any monad M, in the style of the chain tree's model. A fraction is held as its
multiple of 2^-256. -/
namespace Vrf.Hash.Lottery
open Common

/-! ## Terms (terms.rs) -/
structure Rate where
  (num den : ℕ) (ok : num ≤ den ∧ 0 < den ∧ den < 2 ^ 32)
/-- What an owner registers before the beacons. The crate has 2^20 slots and 2^h chains. -/
structure Terms where
  (slots window epoch m h : ℕ) (cap : Rate)
  size : 0 < slots ∧ slots ≤ 2 ^ 30
  cuts : window ∣ slots ∧ epoch ∣ window ∧ 2 ^ h ∣ slots / window
  places : 0 < m ∧ m ≤ window
  inside : 0 < cap.num ∧ cap.num < cap.den
/-- A hash as a big-endian number. -/
def val (y : Node) : ℕ := ∑ i : Fin 32, y i * 256 ^ (31 - i : ℕ)
namespace Terms
variable (T : Terms)
/-- The number of windows on a chain. -/
def per : ℕ := T.slots / T.window / 2 ^ T.h
theorem sizes : T.h ≤ 32 ∧ 0 < T.per * T.m ∧ T.per * T.m < 2 ^ 32 := by
  obtain ⟨⟨a, ha⟩, -, b, hb⟩ := T.cuts; have := T.size; have := T.places
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have e : T.slots / T.window = a := by rw [ha, Nat.mul_div_cancel_left _ (by omega)]
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have p : T.per = b := by rw [per, hb, Nat.mul_div_cancel_left _ (by positivity)]
  have k : 2 ^ T.h * b * T.window ≤ 2 ^ 30 := by rw [← hb, e]; nlinarith
  have h1 : 0 < 2 ^ T.h := by positivity
  refine ⟨?_, by rw [p]; exact Nat.mul_pos hb0 this.1, by rw [p]; nlinarith [Nat.mul_le_mul_left b this.2]⟩
  have : 2 ^ T.h ≤ 2 ^ 30 := by nlinarith [Nat.mul_pos hb0 (show 0 < T.window by omega)]
  exact ((Nat.pow_le_pow_iff_right (by decide)).1 this).trans (by decide)
/-- The chain tree under the lottery. -/
def shape : ChainTree.Shape := ⟨T.h, T.per * T.m, T.sizes.1, T.sizes.2⟩
/-- The position that window w uses once it has spent n others. -/
def position (w n : ℕ) : T.shape.Pos :=
  (⟨w / T.per % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, ⟨(w % T.per * T.m + n) % _, Nat.mod_lt _ T.shape.hL.1⟩)
def allows (r : Rate) : Bool := r.num * T.cap.den ≤ T.cap.num * r.den
/-- Whether the value cap · y / 2^256 is below the rate. -/
def admits (r : Rate) (y : Node) : Bool := val y * (T.cap.num * r.den) / 2 ^ 256 < r.num * T.cap.den

/-! ## Gaps (gap.rs, fraction.rs) -/
/-- (1 - p)^(2^k), rounded down at each step. -/
def power : ℕ → ℕ
  | 0 => (T.cap.den - T.cap.num) * 2 ^ 256 / T.cap.den
  | k + 1 => power k ^ 2 / 2 ^ 256
def bits : ℕ := T.epoch.log2 + 1
/-- Finds k more bits of the gap g. The bound b is (1 - p) to the power of the bits found so far. -/
def search (u : ℕ) : (k g b : ℕ) → ℕ
  | 0, g, _ => g
  | k + 1, g, b => let t := if g = 0 then T.power k else b * T.power k / 2 ^ 256
    if u < t then search u k (2 * g + 1) t else search u k (2 * g) b
def gap (y : Node) : ℕ := T.search (val y) T.bits 0 0
/-- The search in 64 bits, which gives up when a comparison is too close to call. -/
def quick (u : ℕ) : (k g b : ℕ) → Option ℕ
  | 0, g, _ => some g
  | k + 1, g, b => let t := b * (T.power k / 2 ^ 192) / 2 ^ 64
    if (u + 2 ^ 64 - t) % 2 ^ 64 < 64 then none else if u < t then quick u k (2 * g + 1) t else quick u k (2 * g) b
/-- The verifier's gap. -/
def gapQuick (y : Node) : ℕ := (T.quick (val y / 2 ^ 192) T.bits 0 (2 ^ 64 - 1)).getD (T.gap y)
end Terms

/-! ## The schedule (schedule.rs) -/
/-- The first slot that is not yet decided, and the number of candidates that its window has had. -/
structure State where (slot spent : ℕ)
structure Candidate where (slot spent : ℕ) (output : Node)
namespace Terms
variable (T : Terms) {M : Type → Type _} [Monad M]
def start (w : ℕ) : State := ⟨w * T.window, 0⟩
/-- The slot on which a gap lands, unless it leaves the epoch. -/
def lands (s : State) (g : ℕ) : Option ℕ := if s.slot + g < (s.slot / T.epoch + 1) * T.epoch then some (s.slot + g) else none
/-- The state after a gap. -/
def next (s : State) (g : ℕ) : State :=
  let s' : State := match T.lands s g with
    | some t => ⟨t + 1, s.spent + 1⟩
    | none => ⟨(s.slot / T.epoch + 1) * T.epoch, s.spent⟩
  if s'.spent = T.m ∨ s'.slot / T.window ≠ s.slot / T.window then T.start (s.slot / T.window + 1) else s'
theorem lt_next (s : State) (g : ℕ) : s.slot < (T.next s g).slot := by
  have w : 0 < T.window := by have := T.places; omega
  have e : 0 < T.epoch := Nat.pos_of_dvd_of_pos T.cuts.2.1 w
  have k {n : ℕ} (h : 0 < n) : s.slot < (s.slot / n + 1) * n := by
    have := Nat.lt_mul_div_succ s.slot h; rwa [Nat.mul_comm] at this
  unfold next lands; dsimp only
  split_ifs <;> first | exact k w | exact k e | (dsimp only; omega)
/-- The candidates that the schedule finds from the state s until it reaches the slot stop. skip gives the gap of a pass,
and value the output of a candidate. -/
def run (skip : State → M ℕ) (value : State → M Node) (stop : ℕ) (s : State) : M (List Candidate) :=
  if s.slot < stop then do
    let g ← skip s
    match T.lands s g with
    | some t => do let y ← value s; (⟨t, s.spent, y⟩ :: ·) <$> run skip value stop (T.next s g)
    | none => run skip value stop (T.next s g)
  else pure []
termination_by stop - s.slot
decreasing_by all_goals have := T.lt_next s g; omega
/-- Whether the schedule spends the position last of its window in the slot t. -/
def replay (skip : State → M ℕ) (t last : ℕ) (s : State) : M Bool :=
  if s.slot ≤ t then do
    let g ← skip s
    if s.spent = last ∧ T.lands s g ≠ none then pure (T.lands s g = some t) else replay skip t last (T.next s g)
  else pure false
termination_by t + 1 - s.slot
decreasing_by have := T.lt_next s g; omega
end Terms

/-! ## Draws (draw.rs) -/
/-- The message of a draw. value tells a candidate's output from a gap. -/
structure Draw where (account : Node) (value : Bool) (epoch : Fin (2 ^ 32)) (beacon : Node)
deriving DecidableEq, Fintype
def Draw.bytes (d : Draw) : Bytes :=
  .ofFn d.account ++ be 12 0 ++ be 4 d.value.toNat ++ be 4 d.epoch ++ .ofFn d.beacon
/-- The input of SHA-256 at each point. -/
def bytes : Point Node Node Draw → Bytes
  | .output pk c j x d => Point.bytes (a := 32) (b := 32) (.output pk c j x d.bytes)
  | .salt s => Point.bytes (a := 32) (b := 32) (.salt s)
  | .secret s c => Point.bytes (a := 32) (b := 32) (.secret s c)
  | .step x => Point.bytes (a := 32) (b := 32) (.step x)
  | .leaf t c x => Point.bytes (a := 32) (b := 32) (.leaf t c x)
  | .parent l r => Point.bytes (a := 32) (b := 32) (.parent l r)
/-- The beacon of each epoch. -/
abbrev Beacons := ℕ → Node
namespace Terms
variable (T : Terms) {M : Type → Type _} [Monad M]
/-- The input of the chain tree that the state s reads. -/
def input (account : Node) (β : Beacons) (value : Bool) (s : State) : T.shape.Pos × Draw :=
  (T.position (s.slot / T.window) s.spent, ⟨account, value, ix (s.slot / T.epoch), β (s.slot / T.epoch)⟩)
/-- The schedule on the outputs out of a chain tree. -/
def schedule (out : T.shape.Pos × Draw → M Node) (account : Node) (β : Beacons) : (stop : ℕ) → State → M (List Candidate) :=
  T.run (fun s => T.gap <$> out (T.input account β false s)) fun s => out (T.input account β true s)
/-- The candidate in the slot t, if it is one. -/
def candidate (out : T.shape.Pos × Draw → M Node) (account : Node) (β : Beacons) (t : ℕ) : M (Option Candidate) :=
  (·.find? (·.slot = t)) <$> T.schedule out account β (t + 1) (T.start (t / T.window))

/-! ## Owner and verifier (owner.rs, verifier.rs) -/
variable (H : Point Node Node Draw → M Node)
abbrev Ticket := ChainTree.Proof
def outputs (seed pk : Node) (x : T.shape.Pos × Draw) : M Node := ChainTree.eval H T.shape seed pk x.1 x.2
/-- The output and the ticket, if the slot wins at the rate r. -/
def claim (seed pk account : Node) (β : Beacons) (t : Fin T.slots) (r : Rate) : M (Option (Node × Ticket)) := do
  match ← T.candidate (T.outputs H seed pk) account β t with
  | some c => if T.allows r ∧ T.admits r c.output then
      (fun π => some (c.output, π)) <$> ChainTree.prove H T.shape seed (T.position (t / T.window) c.spent) else pure none
  | none => pure none
/-- Tries k heads in turn, from x on, and counts from n those that do not lead to the root. -/
def seek (pk : Node) (c : ℕ) (path : List Node) : (k n : ℕ) → Node → M (Option ℕ)
  | 0, _, _ => pure none
  | k + 1, n, x => do
    if (← climb (ChainTree.par H) 0 c x path) = pk then pure (some n) else H (.step x) >>= seek pk c path k (n + 1)
/-- The n secrets before x, and then x. -/
def trail : ℕ → Node → M (List Node)
  | 0, x => pure [x]
  | n + 1, x => do (· ++ [x]) <$> trail n (← H (.step x))
def verify (pk account : Node) (β : Beacons) (t : Fin T.slots) (r : Rate) (π : Ticket) : M (Option Node) := do
  let w := t / T.window; let first := T.position w 0
  if T.allows r ∧ π.2.length = T.h then
    match ← ChainTree.down H (first.2 + 1) π.1 >>= seek H pk first.1 π.2 T.m 0 with
    | none => pure none
    | some n =>
      let xs ← trail H n π.1
      let out (v : Bool) (s : State) := let x := T.input account β v s; ChainTree.output H T.shape pk x.1 (xs.getD s.spent π.1) x.2
      if ← T.replay (fun s => T.gapQuick <$> out false s) t n (T.start w) then
        let y ← out true ⟨t, n⟩
        pure (if T.admits r y then some y else none)
      else pure none
  else pure none
end Terms

/-! ## The rows of the table -/
def thousandth : Rate := ⟨1, 1000, by decide⟩
def row (window epoch m h : ℕ) (cuts : window ∣ 2 ^ 20 ∧ epoch ∣ window ∧ 2 ^ h ∣ 2 ^ 20 / window := by decide)
    (places : 0 < m ∧ m ≤ window := by decide) : Terms := ⟨2 ^ 20, window, epoch, m, h, thousandth, by decide, cuts, places, by decide⟩
def oneBeacon : Terms := row (2 ^ 20) (2 ^ 20) 1498 0
def oneChain : Terms := row 8192 1 24 0
def eightChains : Terms := row 4096 1 16 3
def sixteenChains : Terms := row 256 1 6 4
end Vrf.Hash.Lottery

import RecursiveVerifier.NarrowFront
/-! The narrow front of a PLAIN shape with a region in 2^(nb-s) copies. Definitions. -/
open Finset
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
variable {K Msg Cell : Type} [Field K]
/-- rounds of degree a at the point r: coins, claim -/
def ea (dE : Msg → ℕ → K) (ch : Cell → Option K) (a : ℕ) : List K → K → IP Msg Cell (List K × K)
  | [], c => .ret ([], c)
  | r :: t, c => send (3 * a) fun m => chal ch fun y => (ea dE ch a t (c + ∑ i ∈ range a, (y ^ (i + 1) + r) * dE m i)).bind fun o => .ret (y :: o.1, o.2)
/-- region = blocks b0..b1-1; M2 sel lr x bit (word + 256 block): side sel < 3 of row 256 lr + x % 256 of block x / 256 -/
structure Fx (K Cell : Type) where
  N : Fr K Cell
  (s b0 b1 : ℕ)
  M2 : ℕ → ℕ → ℕ → ℕ → ℕ → K
namespace Fx
variable (P : Fx K Cell) (dE : Msg → ℕ → K) (x W : ℕ → K)
/-- a form in the bits of copy c -/
def fm (c : ℕ) (f : ℕ → ℕ → K) : K := ∑ b ∈ range 64, ip (8 + P.s) (f b) fun y => P.N.cd (W (y + 2 ^ (8 + P.s) * c)) b
def bl (q r blk : ℕ) : K := (if P.b0 ≤ blk % 2 ^ P.s ∧ blk % 2 ^ P.s < P.b1 then 0 else P.N.bl W q r blk) + P.fm W (blk / 2 ^ P.s) (P.M2 q (r / 256) (r % 256 + 256 * (blk % 2 ^ P.s)))
/-- the rows: bits and region, mul, lin, dot, pub -/
def Rel : Prop := let N := P.N; (∀ blk < 2 ^ N.nb, ∀ r < 16384, P.bl W 0 r blk * P.bl W 1 r blk = P.bl W 2 r blk) ∧
  (∀ r < 2 ^ (N.nb + 2), N.gl W 0 r * N.gl W 1 r = N.gl W 2 r ∧ N.gl W 3 r = 0 ∧ ∑ i ∈ range 8, N.gl W (16 + i) r * N.gl W (24 + i) r = N.gl W 8 r) ∧ ∀ j < 8, W (168 + j) = x j
variable (μ u a : K) (t : List K)
/-- the table under v3; t = the point of the rounds after the skip -/
def M3 (b y : ℕ) : K := ∑ i ∈ range 64, P.N.lag u i * ∑ k ∈ range 3, [a, a ^ 2, 1].getD k 0 * mle (t.take (8 + P.s)) (P.M2 k i · b y)
def Mh (b y : ℕ) : K := (if P.b0 ≤ y / 256 % 2 ^ P.s ∧ y / 256 % 2 ^ P.s < P.b1 then 0 else eqT (t.drop 8) (y / 256) * P.N.M u a t (y % 256 + 256 * b)) + eqT (t.drop (8 + P.s)) (y / 2 ^ (8 + P.s)) * P.M3 u a t b (y % 2 ^ (8 + P.s))
/-- w = rounds over blocks, then words -/
noncomputable def ring (w : List K × K × List K) : IP Msg Cell ((ℕ → K) × K × List K) := let N := P.N; let v := w.1.drop N.nb ++ w.1.take N.nb
  send 192 fun s => chal N.c2 fun g => let sg := fun j => if j < 32 then g.1 else g.2
  .ret (fun y => w.1.prod * N.Ag μ a t y + ∑ j ∈ range 64, (sg j * eqT v y) ^ 2 ^ j, w.2.1 + ∑ b ∈ range 64, mle v (P.Mh u a t b) * dE s b + ∑ j ∈ range 64, sg j ^ 2 ^ j * ∑ b ∈ range 64, N.be b * dE s b ^ 2 ^ j, [])
noncomputable def mid (c : K) : IP Msg Cell ((ℕ → K) × K × List K) := send 18 fun v => chal P.N.ch fun a =>
  (sr dE P.N.ch (P.N.nb + 8) (c + ∑ l ∈ range 3, μ ^ l * dE v (2 * l) * dE v (2 * l + 1) + ∑ i ∈ range 6, a ^ Fr.ex i * dE v i + a ^ 8 * mle (t.take 3) x) []).bind (P.ring dE μ u a t)
noncomputable def skip (p : K) : IP Msg Cell ((ℕ → K) × K × List K) := let N := P.N
  send 189 fun R => chal N.ch fun u => (ea dE N.ch 2 (N.r6 ++ OracleLayers.kr p (N.nb + 2)) (∑ j ∈ range 63, u ^ j * N.s6 u * dE R j)).bind fun t => P.mid dE x (p ^ 2 ^ (N.nb + 2)) u t.1 t.2
/-- ends in the claim c = <A, W>; returns A, c -/
noncomputable def frontR : IP Msg Cell ((ℕ → K) × K × List K) := chal P.N.ch (P.skip dE x)
structure OK [Fintype K] [Fintype Cell] (δ : ℝ) : Prop where
  n : P.N.OK δ
  sz : P.N.zb = 0 ∧ P.s ≤ P.N.nb
  mb : ∀ k < 3, ∀ i x b y, Bit (P.M2 k i x b y)
end Fx
end RecursiveVerifier

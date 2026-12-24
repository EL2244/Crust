import WordProgramProof.WeightForms
import RowVerifier.Blake3Verifier
/-! What R tests, on field elements; and what the text needs of the field. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
variable {K Msg Cell : Type} [Field K]
/-- a round: message, coin -/
abbrev Rv (K : Type) := (ℕ → K) × K
def runR (st : List K → K → (ℕ → K) → K → K) : List K → K → List (Rv K) → K
  | _, s, [] => s
  | rs, s, x :: l => runR st (rs ++ [x.2]) (st rs s x.1 x.2) l
/-- inverse switch rounds, bit 6 first; the first message also holds the claim -/
def stI (dK : Msg → ℕ → K) (rs : List K) (s : K) (m : Msg) (x : K) : K := let y := dK m (if rs.length = 0 then 1 else 0); s + y + x * fi (2 ^ (6 - rs.length)) y
namespace Fr
variable (F : Fr K Msg Cell) (c : Co K)
/-- this step less its pads -/
def T0 (S : K) (n Y : ℕ → K) : K := (F.out c S n).2.2 + ∑ x ∈ range F.m, (c.be * ∑ i ∈ range F.w, eqT c.u i * (F.y c).getD (F.NS - 1 - (i * F.m + x)) 0 + F.e c x) * Y (F.H + x)
def fac (z : List K) (k b : ℕ) : K := let x := c.r.getD ((b + 3) % 7) 0 + 1; let v := fi (k % 2 ^ b) (F.τ.getD ((b + 3) % 7) 0) * x + 1
  if k.testBit b then (v + x) * fi (k % 2 ^ b) (z.getD (6 - b) 0 * fi (2 ^ b) (c.sg.getD b 0)) else v
def psi (p z xi : List K) : K := ∑ k ∈ range 128, (∏ j ∈ range (6 + F.LR), (xi.getD j 0 + fi k ((p ++ c.u).getD j 0) + 1)) * ∏ b ∈ range 7, F.fac c z k b
def muE (xi : List K) : K := ∑ j ∈ range (F.P.NW / 2), eqT (xi.take 6) (j % F.m) * eqT (xi.drop 6) (j / F.m) * F.mu c j
/-- the appended rounds a: 6 plain, 7 inverse switch, 6 + LR plain rounds -/
def App (T : K) (Y : ℕ → K) (a : List (Rv K)) : Prop := let p := (a.take 6).map (·.2); let b := (a.drop 6).take 7; let v := (b.headD (0, 0)).1 0; let xi := (a.drop 13).map (·.2)
  runR (stP id) [] T (a.take 6) = (∑ x ∈ range F.m, eqT p x * Y (F.H + x)) * (c.be * v) ∧ runR (stP id) [] (runR (stI id) [] v b) (a.drop 13) = F.psi c p (b.map (·.2)) xi * F.muE c xi
/-- coins and running value of the rounds q = G', 9, 6, 1, 7, 7, LR, n, Y -/
def coOf (ta : List K) (q : List (Rv K)) : Co K := let o := fun i n => ((q.drop i).take n).map (·.2); let x := q.getD 16 (0, 0)
  ⟨ta, o 1 9, o 10 6, o 17 7, o 24 7, o 31 F.LR, x.1 0, x.1 1, x.2, (q.getD (31 + F.LR) (0, 0)).2⟩
def SOf (ta : List K) (q : List (Rv K)) : K := let o := fun i n => (q.drop i).take n; let c := F.coOf ta q
  runR (stP id) [] (runR (stS id) [] (runR (stP id) [] (runR (stP id) [] (runR (stE id ta) [] 0 (o 1 9)) (o 10 6) + c.ab * (c.bb + c.th) + c.th ^ 2 * c.bb + F.P.pubK (eqT c.rho) (F.gW c.s c.th) F.u) (o 17 7)) (o 24 7)) (o 31 F.LR)
/-- all tests but the columns' -/
def Ari (ta : List K) (q a : List (Rv K)) : Prop := let Y := (q.getD (32 + F.LR) (0, 0)).1; F.App (F.coOf ta q) (F.T0 (F.coOf ta q) (F.SOf ta q) (q.getD (31 + F.LR) (0, 0)).1 Y) Y a
end Fr
/-- both tests of a column, joined by mm -/
def PC.Jn {Qq S : Type} (P : PC K Qq Msg Cell S) (s : Fin (P.r + 1) → K × K) (G Y co : ℕ → K) (mm : K) (x : Fin P.n) (u : S) : Prop :=
  P.key u ∧ (cmb P.B P.k Y).eval (P.pt x) + ∑ i : Fin P.w, co i * P.dU u i + mm * ((cmb P.B (P.k + P.r) G).eval (P.pt x) + P.dU u P.w + ∑ i : Fin P.w, zv P.B id s i (P.pt x) * P.dU u i) = 0
end TowerProofs.SlotPrograms
namespace CompiledCircuits.BlakeRowVerifier
/-- words inside a field of 2^128 elements -/
structure Emb (F : Type) [Field F] where
  φ : TowerField.K → F
  z : F
  xor : ∀ a b, φ (a ^^^ b) = φ a + φ b
  mul : ∀ a b, φ (TowerField.kmul a b) = φ a * φ b
  one : φ 1 = 1
  zz : z * z = z + φ WW
  f64 : ∀ a, φ a ^ 2 ^ 64 = φ a
  fr : ∀ x : F, x ^ 2 ^ 128 = x
variable {F : Type} [Field F] (e : Emb F)
def Emb.k (c : KK) : F := e.φ c.1 + e.φ c.2 * e.z
def Emb.v (ρ : Env) (x : E) : F := e.k (x.1.v ρ, x.2.v ρ)
def Emb.rv (ρ : Env) (x : Rd) : TowerProofs.SlotPrograms.Rv F := (fun i => e.v ρ (g x.1 i), e.v ρ x.2)
/-- the embedding carries the verifier's program, numbers and constants -/
def Emb.Fits {Msg Cell} (c : Par) (u : ℕ → TowerField.K) (A : TowerProofs.SlotPrograms.Fr F Msg Cell) : Prop := A.P = c.P ∧ (∀ i < 4, A.u i = u i) ∧ A.w = c.s.w ∧ A.m = c.s.m ∧ A.H = c.s.t + 1 ∧ A.LR = c.s.LR ∧
  (∀ l, A.xp l = e.φ (p2 l)) ∧ A.τ = R 7 fun i => e.k (tw ((i + 4) % 7))
end CompiledCircuits.BlakeRowVerifier

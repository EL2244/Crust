import NodeHiding.PartInterfaces
/-! The hiding proof. Definitions.
Indices are naturals, low bit first; a table is W u j.  Coins are fed: c i is the coin after message i. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding

abbrev k0 : ℕ := 15872
abbrev n0 : ℕ := 393216

/-- Any fields K ⊆ F with these data; the protocol's fields, basis and code are one choice. -/
structure Setup (K F : Type) [Field K] [Field F] [Algebra K F] where
  x : K
  bits : K ≃+ (Fin 64 → ZMod 2)
  word : ∀ w, w = ∑ i : Fin 64, if bits w i = 1 then x ^ (i : ℕ) else 0
  x0 : x ≠ 0
  x1 : x ≠ 1
  ω : ℕ → K
  ω_inj : ∀ s < n0, ∀ t < n0, ω s = ω t → s = t
  X : ℕ → K[X]
  X_deg : ∀ p, (X p).degree = p
  X0 : X 0 = 1
  col : (Fin 52 → K) × F ≃+ (Fin 55 → K)

/-- 32 matrices M s row u j, and 𝖠, 𝖡, 𝖢 at ((i, j), (i', j')) (entries in F; bits are a case) -/
structure Circ (F : Type) where
  M : ℕ → ℕ → ℕ → ℕ → F
  A : ℕ → ℕ → ℕ → ℕ → F
  B : ℕ → ℕ → ℕ → ℕ → F
  C : ℕ → ℕ → ℕ → ℕ → F

/-- a round reads a, L3 also b, the round after f₁ the 48 columns (none: the tail stopped) -/
structure Coin (F : Type) where
  a : F
  b : F
  t : Option (Fin 48 ↪ Fin n0)

/-- zone and G -/
abbrev Mask (K F : Type) := (Fin 52 → Fin 256 → K) × (Fin k0 → F)

/-- the 140 padded elements, by message: N1, N2, N3, N4, L1, L2, L4 (L3 has no pad) -/
abbrev Pad := Fin 63 ⊕ (Fin 20 × Bool) ⊕ Bool ⊕ (Fin 3 × Bool) ⊕ (Fin 8 × Bool) ⊕ Unit ⊕ (Fin 6 × Bool)
@[match_pattern] abbrev n1 (i : Fin 63) : Pad := .inl i
@[match_pattern] abbrev n2 (e : Fin 20) (b : Bool) : Pad := .inr (.inl (e, b))
@[match_pattern] abbrev n3 (b : Bool) : Pad := .inr (.inr (.inl b))
@[match_pattern] abbrev n4 (l : Fin 3) (b : Bool) : Pad := .inr (.inr (.inr (.inl (l, b))))
@[match_pattern] abbrev l1 (e : Fin 8) (b : Bool) : Pad := .inr (.inr (.inr (.inr (.inl (e, b)))))
@[match_pattern] abbrev l2 : Pad := .inr (.inr (.inr (.inr (.inr (.inl ())))))
@[match_pattern] abbrev l4 (e : Fin 6) (b : Bool) : Pad := .inr (.inr (.inr (.inr (.inr (.inr (e, b))))))

/-- order of sending -/
def ord : Pad → ℕ
  | n1 i => i | n2 e b => 63 + 2 * e + b.toNat | n3 b => 103 + b.toNat | n4 l b => 105 + 2 * l + b.toNat
  | l1 e b => 111 + 2 * e + b.toNat | l2 => 127 | l4 e b => 128 + 2 * e + b.toNat
/-- N1 takes 128..190, later ones 97..127, 191..236 -/
def pos (k : Pad) : ℕ := if ord k < 63 then 128 + ord k else if ord k < 94 then 34 + ord k else 97 + ord k
/-- number of the message that holds the element (C0 is 0; L3 33, E 40, f₁ 41, columns 42) -/
def rnd : Pad → ℕ
  | n1 _ => 1 | n2 e _ => 2 + e | n3 _ => 22 | n4 _ _ => 23 | l1 e _ => 24 + e | l2 => 32 | l4 e _ => 34 + e

section generic
variable {F : Type} [Field F]
/-- eq(r, p) on n bits -/
def eqn (n : ℕ) (r : ℕ → F) (p : ℕ) : F := ∏ i ∈ range n, (1 + r i + if p.testBit i then 1 else 0)
/-- r_{a..} -/
def sh (a : ℕ) (r : ℕ → F) : ℕ → F := fun i => r (a + i)
/-- the extension of A at (y_{<e}, bits of p) -/
def ext (e : ℕ) (y A : ℕ → F) (p : ℕ) : F := ∑ j ∈ range (2 ^ e), eqn e y j * A (j + 2 ^ e * p)
/-- the extension of A at (y_{<e}, Y, bits of p) -/
def lin (e : ℕ) (y A : ℕ → F) (p : ℕ) : F[X] := (1 + X) * C (ext e y A (2 * p)) + X * C (ext e y A (2 * p + 1))
/-- true polynomial of sum round e of n on tables A l, B l; l < m are the other Boolean variables -/
def hS (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) (e : ℕ) : F[X] :=
  ∑ p ∈ range (2 ^ (n - e - 1)), ∑ l ∈ range m, lin e y (A l) p * lin e y (B l) p
/-- c after n sum rounds -/
def sumRun (y m m' : ℕ → F) (c : F) : ℕ → F
  | 0 => c
  | e + 1 => m e + y e * (sumRun y m m' c e + m' e) + y e ^ 2 * m' e
def nat {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (i : ℕ) : α := if h : i < n then f ⟨i, h⟩ else 0
/-- W_ν[p] -/
def row {α : Type} (W : ℕ → ℕ → α) (ν p : ℕ) : α := W (p / 4) (4 * ν + p % 4)
def app (A : ℕ → ℕ → ℕ → ℕ → F) (z : ℕ → ℕ → F) (i j : ℕ) : F :=
  ∑ i' ∈ range 64, ∑ j' ∈ range 256, A i j i' j' * z i' j'
/-- sums over all words and over all positions -/
def tot (f : ℕ → ℕ → F) : F := ∑ u ∈ range 4096, ∑ j ∈ range 256, f u j
def dot (a b : ℕ → F) : F := ∑ p ∈ range 16384, a p * b p
/-- the zero condition: every matrix vanishes on words below 64 -/
def Circ.Z (P : Circ F) : Prop := ∀ s r u j, u < 64 → P.M s r u j = 0

variable (c : ℕ → Coin F)
def ρ := (c 0).a
def z := (c 1).a
def y (e : ℕ) := (c (2 + e)).a
def lam1 := (c 22).a
def α := (c 23).a
def ℓ (e : ℕ) := (c (24 + e)).a
def lam2 := (c 32).a
def ς (n : ℕ) := if n < 32 then (c 33).a else (c 33).b
def ϑ (e : ℕ) := (c (34 + e)).a
def lam3 := (c 40).a
def η := ρ c ^ 2 ^ 14
def αl (l : ℕ) : F := if l = 0 then α c else if l = 1 then α c ^ 3 else α c ^ 6
def bb (u : ℕ) : F := if u < 64 then 0 else eqn 12 (sh 8 (y c)) u
def mm (u j : ℕ) : F := if 16 ≤ u ∧ u < 24 then eqn 3 (sh 8 (y c)) (u - 16) * eqn 8 (ℓ c) j else 0
def tt (u j : ℕ) : F := bb c u * eqn 8 (ℓ c) j + lam2 c * mm c u j
/-- the pad is G[p]; for n4 it is λ₁ G[p] -/
def scl : Pad → F
  | n4 _ _ => lam1 c
  | _ => 1
end generic

variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

/-- ⟨V, W⟩ -/
def ip (V : ℕ → ℕ → F) (W : ℕ → ℕ → K) : F := tot fun u j => V u j * ι (W u j)
/-- w_s at a row -/
def ww (W : ℕ → ℕ → K) (s r : ℕ) : F := ip (P.M s r) W
/-- bit i of a word -/
def bit (w : K) (i : ℕ) : F := if nat (S.bits w) i = 1 then 1 else 0
/-- z_u -/
def zb (W : ℕ → ℕ → K) (u i j : ℕ) : F := if u < 64 then 0 else bit S (W u j) i

/-- the table has the shape and satisfies the circuit at x -/
structure Sat (x : Fin 8 → K) (W : ℕ → ℕ → K) : Prop where
  shape : ∀ u j, 208 ≤ j ∨ 3968 ≤ u → W u j = 0
  call : ∀ u < 4096, ∀ i < 64, ∀ j < 256,
    app P.A (zb S W u) i j * app P.B (zb S W u) i j = app P.C (zb S W u) i j
  mul : ∀ r < 16384, ww P W 0 r * ww P W 1 r = ww P W 2 r
  lin : ∀ r < 16384, ww P W 3 r = 0
  dot : ∀ r < 16384, ∑ i ∈ range 8, ww P W (16 + i) r * ww P W (24 + i) r = ww P W 8 r
  pub : ∀ i : Fin 8, W 64 (168 + i) = x i

/-- the table with the zone drawn -/
def put (ζ : Fin 52 → Fin 256 → K) (W : ℕ → ℕ → K) (u j : ℕ) : K :=
  if u < 64 then nat (nat ζ (j / 4)) (4 * u + j % 4) else W u j

def σ6 : F[X] := Lagrange.nodal (range 64) fun i => ι (S.ω i)
def Lg (i : ℕ) : F[X] := Lagrange.basis (range 64) (fun i => ι (S.ω i)) i
def r0 (e : ℕ) : F := ι S.x ^ 2 ^ e / (1 + ι S.x ^ 2 ^ e)
def ϖ (i : ℕ) : F := 1 / eqn 3 (sh 3 (r0 S)) i
/-- lanes 1, 2 from the w_s; κ = 0, 1, 2 for a, b, c -/
def lw (w : ℕ → ℕ → F) (κ l v : ℕ) : F :=
  if l = 1 then w κ (v / 64)
  else if κ = 0 then ϖ S (v / 8 % 8) * w (16 + v / 8 % 8) (v / 64)
  else if κ = 1 then w (24 + v / 8 % 8) (v / 64)
  else if v / 8 % 8 = 0 then ϖ S 0 * w 8 (v / 64) else 0
def mat (κ : ℕ) := if κ = 0 then P.A else if κ = 1 then P.B else P.C
/-- a_l, b_l, c_l at (Z, v), v = (j, u) -/
def lane (W : ℕ → ℕ → K) (κ l v : ℕ) : F[X] :=
  if l = 0 then ∑ i ∈ range 64, Lg S i * C (app (mat P κ) (zb S W (v / 256)) i (v % 256))
  else C (lw S (ww P W) κ l v)

variable (x : Fin 8 → K) (W : ℕ → ℕ → K) (G : ℕ → F) (c : ℕ → Coin F)
def rr (e : ℕ) : F := if e < 6 then r0 S e else ρ c ^ 2 ^ (e - 6)
/-- the n1 polynomial, before division -/
def h1 : F[X] := ∑ v ∈ range (2 ^ 20), C (eqn 20 (rr S c) v) *
  ∑ l ∈ range 3, C (η c ^ l) * (lane S P W 0 l v * lane S P W 1 l v + lane S P W 2 l v)
def lz (κ l v : ℕ) : F := (lane S P W κ l v).eval (z c)
/-- the n2 polynomial -/
def h2 (e : ℕ) : F[X] := ∑ p ∈ range (2 ^ (19 - e)), C (eqn (19 - e) (sh (e + 1) (rr S c)) p) *
  ∑ l ∈ range 3, C (η c ^ l) *
    (lin e (y c) (lz S P W c 0 l) p * lin e (y c) (lz S P W c 1 l) p + lin e (y c) (lz S P W c 2 l) p)
/-- values at (z, y) -/
def va (κ l : ℕ) : F := ext 20 (y c) (lz S P W c κ l) 0
def NN (i' j' : ℕ) : F := ∑ i ∈ range 64, ∑ j ∈ range 256, (Lg S i).eval (z c) * eqn 8 (y c) j *
  (α c * P.A i j i' j' + α c ^ 2 * P.B i j i' j' + P.C i j i' j')
def Zb (i j : ℕ) : F := ∑ u ∈ range 4096, bb c u * zb S W u i j
def nn (i : ℕ) : F := ext 8 (ℓ c) (NN S P c i) 0
/-- the part of ⟨Γ, W⟩ that reads the w_s -/
def gam (w : ℕ → ℕ → F) : F :=
  ∑ l ∈ range 2, (η c ^ (l + 1) * ext 20 (y c) (lw S w 2 (l + 1)) 0 + αl c (l + 1) * ext 20 (y c) (lw S w 0 (l + 1)) 0
    + α c * αl c (l + 1) * ext 20 (y c) (lw S w 1 (l + 1)) 0) + α c ^ 5 * ext 14 (sh 6 (y c)) (w 3) 0
def Γ (u j : ℕ) : F := gam S c (fun s r => P.M s r u j)
  + if u = 64 ∧ 168 ≤ j ∧ j < 176 then α c ^ 8 * eqn 3 (y c) (j - 168) else 0
def oo (i : ℕ) : F := tot fun u j => mm c u j * bit S (W u j) i
def ss (i : ℕ) : F := tot fun u j => tt c u j * bit S (W u j) i
/-- 𝖶; row 42, position 96 is u = 24, j = 168 -/
def WW (u j : ℕ) : F := ∑ n ∈ range 64, (ς c n * tt c u j) ^ 2 ^ n + Γ S P c u j * ∏ e ∈ range 8, ℓ c e
  + if u = 24 ∧ j = 168 then lam2 c else 0
def W' (p : ℕ) : F := ext 6 (ϑ c) (fun ν => row (WW S P c) ν p) 0
def ff (p : ℕ) : F := ext 6 (ϑ c) (fun ν => ι (row W ν p)) 0

/-- true values -/
def tv : Pad → F
  | n1 i => (h1 S P W c /ₘ σ6 S).coeff i
  | n2 e b => (h2 S P W c e).coeff (if b then 2 else 1)
  | n3 false => ∑ l : Fin 3, η c ^ (l : ℕ) *
      (va S P W c 0 l * G (pos (n4 l true)) + va S P W c 1 l * G (pos (n4 l false)))
  | n3 true => ∑ l : Fin 3, η c ^ (l : ℕ) * (G (pos (n4 l false)) * G (pos (n4 l true)))
  | n4 l b => va S P W c b.toNat l
  | l1 e b => (hS 8 64 (NN S P c) (Zb S W c) (ℓ c) e).coeff (if b then 2 else 0)
  | l2 => ∑ i ∈ range 64, nn S P c i * oo S W c i + ι (row W 42 96)
  | l4 e b => (hS 6 16384 (fun p ν => row (WW S P c) ν p) (fun p ν => ι (row W ν p)) (ϑ c) e).coeff
      (if b then 2 else 0)
def sent (k : Pad) : F := tv S P W G c k + scl c k * G (pos k)

/-- the verifier's running value, from the sent m and s' -/
def runc (m : Pad → F) (s : ℕ → F) : F :=
  let c1 := (σ6 S).eval (z c) * ∑ i : Fin 63, m (n1 i) * z c ^ (i : ℕ)
  let c2 := c1 + ∑ e : Fin 20, ((rr S c e + y c e) * m (n2 e false) + (rr S c e + y c e ^ 2) * m (n2 e true))
  let c3 := c2 + lam1 c * m (n3 false) + lam1 c ^ 2 * m (n3 true)
  let c4 := c3 + ∑ l : Fin 3, (η c ^ (l : ℕ) * m (n4 l false) * m (n4 l true) + αl c l * m (n4 l false)
    + α c * αl c l * m (n4 l true)) + α c ^ 8 * ext 3 (y c) (fun i => ι (nat x i)) 0
  let c5 := sumRun (ℓ c) (nat fun e => m (l1 e false)) (nat fun e => m (l1 e true)) c4 8
  let c6 := c5 + lam2 c * m l2
  let c7 := c6 + ∑ i ∈ range 64, nn S P c i * s i
    + ∑ n ∈ range 64, ς c n ^ 2 ^ n * ∑ i ∈ range 64, ι S.x ^ i * s i ^ 2 ^ n
  sumRun (ϑ c) (nat fun e => m (l4 e false)) (nat fun e => m (l4 e true)) c7 6

/-- the factor of the pad of k in c; the identity holds for all G, so it fixes these values -/
def cf : Pad → F
  | n1 i => (σ6 S).eval (z c) * z c ^ (i : ℕ) * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e
  | n2 e b => (rr S c e + y c e ^ (b.toNat + 1)) * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e
  | n3 b => lam1 c ^ (b.toNat + 1) * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e
  | n4 l b => lam1 c * α c ^ b.toNat * αl c l * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e
  | l1 e b => (ℓ c e + ℓ c e ^ 2) ^ b.toNat * (∏ e' ∈ Ico (e + 1 : ℕ) 8, ℓ c e') * ∏ e ∈ range 6, ϑ c e
  | l2 => lam2 c * ∏ e ∈ range 6, ϑ c e
  | l4 e b => (ϑ c e + ϑ c e ^ 2) ^ b.toNat * ∏ e' ∈ Ico (e + 1 : ℕ) 6, ϑ c e'
/-- 𝖦 -/
def GG (p : ℕ) : F := ∑ k : Pad, if pos k = p then cf S c k else 0
def W1 (p : ℕ) : F := lam3 c * W' S P c p + GG S c p

/-- f̂(ω(t)) for a row of words and for a row over F -/
def hatK (g : ℕ → K) (t : ℕ) : K := ∑ p ∈ range k0, g p * (S.X p).eval (S.ω t)
def hatF (g : ℕ → F) (t : ℕ) : F := ∑ p ∈ range k0, g p * ι ((S.X p).eval (S.ω t))
/-- U_t, before it is cut into 55 words -/
def colU (t : ℕ) : (Fin 52 → K) × F := (fun ν => hatK S (row W ν) t, hatF S G t)

/-- all that is sent, f₁ counted as sent; the tail is a function of it and the coins -/
@[ext] structure Vw (K F : Type) where
  m : Pad → F
  s : Fin 64 → F
  E0 : F
  E2 : F
  f1 : Fin k0 → F
  U : Fin 48 → (Fin 52 → K) × F

def view (μ : Mask K F) : Vw K F :=
  let W := put μ.1 W
  let G := nat μ.2
  ⟨sent S P W G c, fun i => ss S W c i, dot (GG S c) (ff W c), dot (W' S P c) G,
    fun p => ff W c p + lam3 c * G p, fun j => (c 41).t.elim 0 fun t => colU S W G (t j)⟩

/-- message i -/
def part (i : ℕ) (v : Vw K F) : Vw K F :=
  ⟨fun k => if rnd k = i then v.m k else 0, if i = 33 then v.s else 0, if i = 40 then v.E0 else 0,
    if i = 40 then v.E2 else 0, if i = 41 then v.f1 else 0, if i = 42 then v.U else 0⟩

/-- the tests; spanning over 𝔽₂ is additive closure -/
def SpanTest : Prop := lam1 c * lam2 c ≠ 0 ∧
  AddSubgroup.closure {v | ∃ u j, 16 ≤ u ∧ u < 24 ∧ j < 208 ∧ v = mm c u j} = ⊤
variable (K) in
def Bad : Prop := eqn 6 (ϑ c) 42 = 0 ∨ Submodule.span K {v | ∃ ν < 16, v = eqn 6 (ϑ c) ν} ≠ ⊤
variable (K) in
def FoldTest : Prop := lam3 c ≠ 0 ∧ ¬ Bad K c
/-- the prover goes on after i coins: the tests where the protocol makes them, and the first search -/
def Live (i : ℕ) : Prop := (2 ≤ i → (σ6 S).eval (z c) ≠ 0) ∧ (8 ≤ i → ρ c ≠ 0) ∧ (33 ≤ i → SpanTest c) ∧
  (41 ≤ i → FoldTest K c) ∧ (42 ≤ i → (c 41).t ≠ none)
/-- the trace stops where the prover stops, and also at λ₁ = 0 and at a bad ϑ -/
def Cut (i : ℕ) : Prop := Live S c i ∧ (23 ≤ i → lam1 c ≠ 0) ∧ (40 ≤ i → ¬ Bad K c)

/-- coins so far (newest first), as a sequence -/
def feed (cs : List (Coin F)) (i : ℕ) : Coin F := cs.reverse.getD i ⟨0, 0, none⟩
/-- the prover: message |cs| from the coins cs -/
def prover (μ : Mask K F) (cs : List (Coin F)) : Vw K F := part cs.length (view S P W (feed cs) μ)
end NodeHiding

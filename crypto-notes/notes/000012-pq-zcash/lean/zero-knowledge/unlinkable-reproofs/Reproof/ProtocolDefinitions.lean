import Reproof.Model
/-! The protocol of Appendix F.  Definitions only.
Indices are naturals, low bit first.  A table is W q p (row, position).  c i is the challenge
after message i. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Protocol
open Law

/-- The values sent under a pad, by step.  s4 l false and s4 l true are â_l and b̂_l. -/
inductive Pad (ν k nl : ℕ)
  | s1 (i : Fin 63) | s2 (i : Fin (ν + 8)) (b : Bool) | s3 (b : Bool) | s4 (l : Fin (nl + 1)) (b : Bool)
  | s5 (i : Fin 14) (b : Bool) | s6 | s8 (i : Fin k) (b : Bool)
  deriving Fintype
open Pad

/-- The parameters: t strata of m leaves; dot l says that lane l is a dot-product lane;
pub j is the place of the public word j; pos κ is the position of the pad of κ.  In step 4 the
coefficients are the powers ea l, eb l and eL l of α for â_l, b̂_l and L_l, and ep for the public words. -/
structure Shape where
  (ν k nr nl t m pmax qs : ℕ)
  dot : ℕ → Bool
  pub : Fin 8 → ℕ × ℕ
  pos : Pad ν k nl ↪ ℕ
  (ea eb eL : ℕ → ℕ)
  ep : ℕ
  k_rng : 3 ≤ k ∧ k ≤ 8
  rows : qs < nr ∧ nr ≤ 2 ^ k
  strata_rng : t ≤ 64 ∧ 0 < m
  cube : 256 ≤ pmax ∧ pmax ≤ 2 ^ (8 - k + ν)
  pub_rng : ∀ j, (pub j).1 < nr ∧ 256 ≤ (pub j).2 ∧ (pub j).2 < pmax
  pos_rng : ∀ κ, 97 ≤ pos κ ∧ pos κ < 256
  pow_zero : ea 0 = 1 ∧ eb 0 = 2

/-- s_i and χ_p -/
def sp (R : Type) [CommRing R] : ℕ → R[X]
  | 0 => X
  | i + 1 => sp R i ^ 2 + sp R i
def χ (R : Type) [CommRing R] (p : ℕ) : R[X] := ∏ i ∈ p.bitIndices.toFinset, sp R i

/-- Fields K ⊆ F with the data that the protocol uses, and the leaves J with their points. -/
structure Setup (K F J : Type) [Field K] [Field F] [Algebra K F] extends Shape where
  x : K
  bits : K ≃+ (Fin 64 → ZMod 2)
  word : ∀ w, w = ∑ i : Fin 64, if bits w i = 1 then x ^ (i : ℕ) else 0
  tri : F ≃+ (Fin 3 → K)
  D : ℕ → K
  D_inj : ∀ i < 64, ∀ j < 64, D i = D j → i = j
  D_root : ∀ i < 64, (sp K 6).eval (D i) = 0
  ω : J ↪ K
  strata : Fin t × Fin m ≃ J

/-- mat 0, 1, 2 are 𝖠, 𝖡, 𝖢, at row j + 256 ι and column (word) + 256 (bit).  form 0, 1, 2 l v and
lin l v are the weights on W of entry v of a_l, b_l, c_l and L_l.  They vanish on the zone. -/
structure Constraints (F : Type) [Zero F] where
  mat : Fin 3 → ℕ → ℕ → ZMod 2
  form : Fin 3 → ℕ → ℕ → ℕ → ℕ → F
  lin : ℕ → ℕ → ℕ → ℕ → F
  form_off : ∀ κ l v q p, p < 256 → form κ l v q p = 0
  lin_off : ∀ l v q p, p < 256 → lin l v q p = 0

/-- A challenge.  Most rounds read a, step 7 also b, and step 10 the index j i in each stratum i. -/
structure Coin (F : Type) (t m : ℕ) where
  a : F
  b : F
  j : Fin t → Fin m

section cube
variable {F : Type} [Field F]
/-- eq(r, p) on n bits -/
def eqn (n : ℕ) (r : ℕ → F) (p : ℕ) : F := ∏ i ∈ range n, (1 + r i + if p.testBit i then 1 else 0)
/-- r_{≥a} -/
def sh (a : ℕ) (r : ℕ → F) : ℕ → F := fun i => r (a + i)
/-- the multilinear extension of A at (y_{<e}, bits of p) -/
def ext (e : ℕ) (y A : ℕ → F) (p : ℕ) : F := ∑ j ∈ range (2 ^ e), eqn e y j * A (j + 2 ^ e * p)
/-- the same at (y_{<e}, Y, bits of p) -/
def lin (e : ℕ) (y A : ℕ → F) (p : ℕ) : F[X] :=
  (1 + X) * C (ext e y A (2 * p)) + X * C (ext e y A (2 * p + 1))
/-- round e of n of the sumcheck on the sum over l < m of Ã_l B̃_l -/
def hS (n m : ℕ) (A B : ℕ → ℕ → F) (y : ℕ → F) (e : ℕ) : F[X] :=
  ∑ p ∈ range (2 ^ (n - e - 1)), ∑ l ∈ range m, lin e y (A l) p * lin e y (B l) p
/-- the claim after n rounds as in step 5 -/
def rounds {M : Type} [AddCommGroup M] [Module F M] (y : ℕ → F) (g₀ g₂ : ℕ → M) (Γ : M) : ℕ → M
  | 0 => Γ
  | e + 1 => g₀ e + y e • (rounds y g₀ g₂ Γ e + g₂ e) + y e ^ 2 • g₂ e
/-- a vector, extended by zeros -/
def nat {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (i : ℕ) : α := if h : i < n then f ⟨i, h⟩ else 0
/-- a matrix times the bits of a block -/
def app (A : ℕ → ℕ → ZMod 2) (z : ℕ → ZMod 2) (r : ℕ) : ZMod 2 := ∑ y ∈ range (2 ^ 14), A r y * z y
end cube

variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F J) (P : Constraints F)
local notation "ι" => algebraMap K F
local notation "β₂" => ZMod.castHom (dvd_refl 2) F
namespace Setup

/-- sums over the positions and over the table -/
def dotp (a b : ℕ → F) : F := ∑ p ∈ range (2 ^ (8 - S.k + S.ν)), a p * b p
def tot (f : ℕ → ℕ → F) : F := ∑ q ∈ range (2 ^ S.k), ∑ p ∈ range (2 ^ (8 - S.k + S.ν)), f q p
/-- ⟨W, Ω⟩ -/
def ip (W : ℕ → ℕ → K) (Ω : ℕ → ℕ → F) : F := S.tot fun q p => ι (W q p) * Ω q p
/-- z_β at (word) + 256 (bit) -/
def z (W : ℕ → ℕ → K) (β y : ℕ) : ZMod 2 := if 2 ^ (8 - S.k) * β < 256 then 0 else
  nat (S.bits (W (y % 256 / 2 ^ (8 - S.k)) (2 ^ (8 - S.k) * β + y % 2 ^ (8 - S.k)))) (y / 256)
def r₀ (i : ℕ) : F := ι S.x ^ 2 ^ i / (1 + ι S.x ^ 2 ^ i)
/-- entry v of a_l, b_l or c_l -/
def ent (W : ℕ → ℕ → K) (κ : Fin 3) (l v : ℕ) : F := S.ip W (P.form κ l v)

/-- the relation -/
structure Valid (x : Fin 8 → K) (W : ℕ → ℕ → K) : Prop where
  one : x 0 = 1
  zero : ∀ q p, S.nr ≤ q ∨ S.pmax ≤ p → W q p = 0
  bit : ∀ β < 2 ^ S.ν, ∀ r < 2 ^ 14,
    app (P.mat 0) (S.z W β) r * app (P.mat 1) (S.z W β) r = app (P.mat 2) (S.z W β) r
  mul : ∀ l ∈ Icc 1 S.nl, S.dot l = false → ∀ v < 2 ^ (S.ν + 2),
    S.ent P W 0 l v * S.ent P W 1 l v = S.ent P W 2 l v
  dot : ∀ l ∈ Icc 1 S.nl, S.dot l = true → ∀ v < 2 ^ (S.ν + 2), ∑ i ∈ range 8, eqn 3 (sh 3 S.r₀) i *
    (S.ent P W 0 l (i + 8 * v) * S.ent P W 1 l (i + 8 * v) + S.ent P W 2 l (i + 8 * v)) = 0
  lin : ∀ l ∈ Icc 1 S.nl, ∀ v < 2 ^ (S.ν + 2), S.ip W (P.lin l v) = 0
  pub : ∀ j, W (S.pub j).1 (S.pub j).2 = x j

/-- the masks: the zone of W in the rows below n_r, and G below p_max -/
abbrev Mask := (Fin S.nr → Fin 256 → K) × (Fin S.pmax → F)
/-- the table with its zone drawn -/
def put (Z : Fin S.nr → Fin 256 → K) (W : ℕ → ℕ → K) (q p : ℕ) : K :=
  if p < 256 then nat (nat Z q) p else W q p
abbrev Ch := Coin F S.t S.m
abbrev Pd := Pad S.ν S.k S.nl

/-! The challenges.  Messages 0, 1, 2.., ν+10, ν+11, ν+12.., ν+26, ν+27, ν+28.., ν+k+28 and ν+k+29
are steps 0 to 10, and message ν+k+30 opens the leaves. -/
variable (x : Fin 8 → K) (W : ℕ → ℕ → K) (G : ℕ → F) (c : ℕ → S.Ch)
def ϱ := (c 0).a
def ζ := (c 1).a
def ξ (i : ℕ) := (c (2 + i)).a
def lam₁ := (c (S.ν + 10)).a
def α := (c (S.ν + 11)).a
def r' (i : ℕ) := (c (S.ν + 12 + i)).a
def lam₂ := (c (S.ν + 26)).a
def σ (j : ℕ) := if j < 32 then (c (S.ν + 27)).a else (c (S.ν + 27)).b
def r'' (i : ℕ) := (c (S.ν + 28 + i)).a
def lam₃ := (c (S.ν + S.k + 28)).a
/-- the leaf opened in stratum i -/
def opn (i : Fin S.t) : J := S.strata (i, (c (S.ν + S.k + 29)).j i)
/-- the message that holds a padded value -/
def rnd : S.Pd → ℕ
  | s1 _ => 1 | s2 i _ => 2 + i | s3 _ => S.ν + 10 | s4 _ _ => S.ν + 11 | s5 i _ => S.ν + 12 + i
  | s6 => S.ν + 26 | s8 i _ => S.ν + 28 + i

def r (i : ℕ) : F := if i < 6 then S.r₀ i else S.ϱ c ^ 2 ^ (i - 6)
def μ₀ : F := S.ϱ c ^ 2 ^ (S.ν + 2)
/-- the Lagrange basis of D -/
def Lg (i : ℕ) : F[X] := Lagrange.basis (range 64) (fun i => ι (S.D i)) i
/-- a, b, c of step 1 at (Y, v), where v = j + 256 β -/
def abc (κ : Fin 3) (v : ℕ) : F[X] :=
  ∑ i ∈ range 64, C (β₂ (app (P.mat κ) (S.z W (v / 256)) (v % 256 + 256 * i))) * S.Lg i
def Pi₁ : F[X] := ∑ v ∈ range (2 ^ (S.ν + 8)), C (eqn (S.ν + 8) (S.r c) v) *
  (S.abc P W 0 v * S.abc P W 1 v + S.abc P W 2 v)
/-- lane l reads the variables from skip l on -/
def skip (l : ℕ) : ℕ := if S.dot l then 3 else 6
/-- a_l, b_l, c_l as tables on the cube of ν + 8 variables -/
def tab (κ : Fin 3) (l v : ℕ) : F :=
  if l = 0 then (S.abc P W κ v).eval (S.ζ c) else S.ent P W κ l (v / 2 ^ S.skip l)
/-- the polynomial of round i of step 2 -/
def g₂ (i : ℕ) : F[X] :=
  ∑ p ∈ range (2 ^ (S.ν + 7 - i)), C (eqn (S.ν + 7 - i) (sh (i + 1) (S.r c)) p) *
    ∑ l ∈ range (S.nl + 1), C (S.μ₀ c ^ l) * (lin i (S.ξ c) (S.tab P W c 0 l) p *
      lin i (S.ξ c) (S.tab P W c 1 l) p + lin i (S.ξ c) (S.tab P W c 2 l) p)
/-- a_l, b_l, c_l at ξ -/
def va (κ : Fin 3) (l : ℕ) : F := ext (S.ν + 8) (S.ξ c) (S.tab P W c κ l) 0
def M (y : ℕ) : F := ∑ i ∈ range 64, ∑ j ∈ range 256, (S.Lg i).eval (S.ζ c) * eqn 8 (S.ξ c) j *
  (S.α c * β₂ (P.mat 0 (j + 256 * i) y) + S.α c ^ 2 * β₂ (P.mat 1 (j + 256 * i) y)
    + β₂ (P.mat 2 (j + 256 * i) y))
def zbar (y : ℕ) : F := ∑ β ∈ range (2 ^ S.ν), eqn S.ν (sh 8 (S.ξ c)) β * β₂ (S.z W β y)
def v₁ : F := ext 14 (S.r' c) (S.M P c) 0
def ε (i : ℕ) : F := eqn 6 (sh 8 (S.r' c)) i
def urow : ℕ → F := sh (8 - S.k) (S.r' c)
def upos (i : ℕ) : F := if i < 8 - S.k then S.r' c i else S.ξ c (8 + (i - (8 - S.k)))
/-- the weights in ς, the weights ϖ (zero off I_m), and wt -/
def w₀ (q p : ℕ) : F :=
  if 256 ≤ p then eqn S.k (S.urow c) q * eqn (8 - S.k + S.ν) (S.upos c) p else 0
def ϖ (q p : ℕ) : F :=
  if 64 ≤ p ∧ p < 96 then eqn S.k (S.urow c) q * eqn 5 (S.upos c) (p - 64) else 0
def wt (q p : ℕ) : F := S.w₀ c q p + S.lam₂ c * S.ϖ c q p
/-- the sum of bit i of the words under the weights w -/
def bsum (w : ℕ → ℕ → F) (i : ℕ) : F := S.tot fun q p => w q p * β₂ (nat (S.bits (W q p)) i)
def ς' (i : ℕ) : F := S.bsum W (S.w₀ c) i + S.lam₂ c * S.bsum W (S.ϖ c) i

/-! The verifier's claim, a formal expression (θ, Ξ, Ω), from the sent values m and s = ς'. -/
abbrev _root_.Reproofs.Protocol.Expr (F : Type) := F × (ℕ → F) × (ℕ → ℕ → F)
def _root_.Reproofs.Protocol.cst (θ : F) : Expr F := (θ, 0, 0)
def _root_.Reproofs.Protocol.wts (Ω : ℕ → ℕ → F) : Expr F := (0, 0, Ω)
/-- the word W[q, p] -/
def _root_.Reproofs.Protocol.wrd (q p : ℕ) : Expr F := wts fun q' p' => if q' = q ∧ p' = p then 1 else 0
/-- pads are scaled by λ₁ in step 4 -/
def scl : S.Pd → F
  | s4 _ _ => S.lam₁ c
  | _ => 1
variable (m : S.Pd → F) (s : Fin 64 → F)
/-- the sent value plus its pad -/
def msg (κ : S.Pd) : Expr F := (m κ, Pi.single (S.pos κ) (S.scl c κ), 0)
/-- a_l, b_l, c_l and L̃_l at ξ, for l ≥ 1 -/
def lane (κ : Fin 3) (l : ℕ) : Expr F := wts fun q p =>
  ext (S.ν + 8 - S.skip l) (sh (S.skip l) (S.ξ c)) (fun v => P.form κ l v q p) 0
def laneL (l : ℕ) : Expr F := wts fun q p => ext (S.ν + 2) (sh 6 (S.ξ c)) (fun v => P.lin l v q p) 0

def Γ₁ : Expr F := (sp F 6).eval (S.ζ c) • ∑ i : Fin 63, S.ζ c ^ (i : ℕ) • S.msg c m (s1 i)
def Γ₂ : Expr F := S.Γ₁ c m + ∑ i : Fin (S.ν + 8),
  ((S.r c i + S.ξ c i) • S.msg c m (s2 i false) + (S.r c i + S.ξ c i ^ 2) • S.msg c m (s2 i true))
def Γ₄ : Expr F := S.Γ₂ c m + S.lam₁ c • S.msg c m (s3 false) + S.lam₁ c ^ 2 • S.msg c m (s3 true)
  + ∑ l : Fin (S.nl + 1), (cst (S.μ₀ c ^ (l : ℕ) * m (s4 l false) * m (s4 l true))
    + S.α c ^ S.ea l • S.msg c m (s4 l false) + S.α c ^ S.eb l • S.msg c m (s4 l true))
  + ∑ l ∈ Icc 1 S.nl, (S.μ₀ c ^ l • S.lane P c 2 l + S.α c ^ S.ea l • S.lane P c 0 l
    + S.α c ^ S.eb l • S.lane P c 1 l + S.α c ^ S.eL l • S.laneL P c l)
  + S.α c ^ S.ep • ∑ j : Fin 8, eqn 3 (S.ξ c) j • (wrd (S.pub j).1 (S.pub j).2 + cst (ι (x j)))
def Γ₅ : Expr F := rounds (S.r' c) (nat fun i => S.msg c m (s5 i false))
  (nat fun i => S.msg c m (s5 i true)) (S.Γ₄ P x c m) 14
/-- the sum of both sides of the two equations of step 7 -/
def Γ₇ : Expr F := S.Γ₅ P x c m
  + S.v₁ P c • (cst (∑ i : Fin 64, S.ε c i * s i) + S.lam₂ c • (S.msg c m s6 + wrd S.qs 96))
  + cst (∑ j ∈ range 64, S.σ c j ^ 2 ^ j * ∑ i : Fin 64, ι S.x ^ (i : ℕ) * s i ^ 2 ^ j)
  + wts fun q p => ∑ j ∈ range 64, (S.σ c j * S.wt c q p) ^ 2 ^ j
def Γ₈ : Expr F := rounds (S.r'' c) (nat fun i => S.msg c m (s8 i false))
  (nat fun i => S.msg c m (s8 i true)) ((S.Γ₇ P x c m s).1, (S.Γ₇ P x c m s).2.1, 0) S.k
def θ : F := (S.Γ₈ P x c m s).1
/-- Ω and Ξ are read off at zero messages; weights_public shows that they are the same for all. -/
def Ω : ℕ → ℕ → F := (S.Γ₇ P 0 c 0 0).2.2
def Ξ : ℕ → F := (S.Γ₈ P 0 c 0 0).2.1
def Ω' (p : ℕ) : F := ext S.k (S.r'' c) (fun q => S.Ω P c q p) 0
def Ω₁ (p : ℕ) : F := S.lam₃ c * S.Ω' P c p + S.Ξ P c p
def fW (p : ℕ) : F := ext S.k (S.r'' c) (fun q => ι (W q p)) 0

/-! The prover. -/
/-- the values under the pads -/
def plain : S.Pd → F
  | s1 i => (S.Pi₁ P W c /ₘ sp F 6).coeff i
  | s2 i b => (S.g₂ P W c i).coeff (if b then 2 else 1)
  | s3 false => ∑ l : Fin (S.nl + 1), S.μ₀ c ^ (l : ℕ) *
      (S.va P W c 0 l * G (S.pos (s4 l true)) + S.va P W c 1 l * G (S.pos (s4 l false)))
  | s3 true => ∑ l : Fin (S.nl + 1), S.μ₀ c ^ (l : ℕ) * (G (S.pos (s4 l false)) * G (S.pos (s4 l true)))
  | s4 l b => S.va P W c (if b then 1 else 0) l
  | s5 i b => (hS 14 1 (fun _ => S.M P c) (fun _ => S.zbar W c) (S.r' c) i).coeff (if b then 2 else 0)
  | s6 => ∑ i : Fin 64, S.ε c i * S.bsum W (S.ϖ c) i + ι (W S.qs 96)
  | s8 i b => (hS S.k (2 ^ (8 - S.k + S.ν)) (fun p q => ι (W q p)) (fun p q => S.Ω P c q p) (S.r'' c) i).coeff
      (if b then 2 else 0)
def sent (κ : S.Pd) : F := S.plain P W G c κ + S.scl c κ * G (S.pos κ)

/-- Enc(f)[j], for a row of words and for a vector over F -/
def encK (f : ℕ → K) (j : J) : K := ∑ p ∈ range (2 ^ (8 - S.k + S.ν)), f p * (χ K p).eval (S.ω j)
def encF (f : ℕ → F) (j : J) : F := S.dotp f fun p => ι ((χ K p).eval (S.ω j))
def col (j : J) : (Fin S.nr → K) × F := (fun q => S.encK (W q) j, S.encF G j)
/-- a leaf as n_r + 3 words -/
def words (u : (Fin S.nr → K) × F) : Fin (S.nr + 3) → K := Fin.append u.1 (S.tri u.2)

/-- all that is sent in the clear -/
@[ext] structure Sent where
  m : S.Pd → F
  s : Fin 64 → F
  e₀ : F
  e₂ : F
  f₁ : Fin S.pmax → F
  U : Fin S.t → (Fin S.nr → K) × F
instance : Inhabited S.Sent := ⟨0, 0, 0, 0, 0, 0⟩

def all (μ : S.Mask) : S.Sent :=
  let W := S.put μ.1 W
  let G := nat μ.2
  ⟨S.sent P W G c, fun i => S.ς' W c i, S.dotp (S.fW W c) (S.Ξ P c), S.dotp G (S.Ω' P c),
    fun p => S.fW W c p + S.lam₃ c * G p, fun i => S.col W G (S.opn c i)⟩

/-- message i holds the values that are sent in it, and zeros -/
def part (v : S.Sent) (i : ℕ) : S.Sent :=
  ⟨fun κ => if S.rnd κ = i then v.m κ else 0, if i = S.ν + 27 then v.s else 0,
    if i = S.ν + S.k + 28 then v.e₀ else 0, if i = S.ν + S.k + 28 then v.e₂ else 0,
    if i = S.ν + S.k + 29 then v.f₁ else 0, if i = S.ν + S.k + 30 then v.U else 0⟩

/-- the challenges so far (newest first) as a sequence -/
def feed (cs : List S.Ch) (i : ℕ) : S.Ch := cs.reverse.getD i ⟨0, 0, fun _ => ⟨0, S.strata_rng.2⟩⟩

def iop [Finite K] [Finite F] :
    IOP (Fin 8 → K) (ℕ → ℕ → K) S.Mask S.Sent S.Ch J (Fin (S.nr + 3) → K) where
  R := S.Valid P
  n := S.ν + S.k + 31
  rnd _ := 0
  coins _ _ := unif S.Mask
  msg _ W μ cs := S.part (S.all P W (S.feed cs) μ) cs.length
  leaf _ W μ _ j := S.words (S.col (S.put μ.1 W) (nat μ.2) j)
  opened _ _ cs j := cs.length = S.ν + S.k + 30 ∧ ∃ i, S.opn (S.feed cs) i = j
  ans _ ms _ j := S.words (ms.headI.U (S.strata.symm j).1)
  honest := by
    rintro x W μ cs j - - ⟨l, i, rfl⟩
    simp only [List.headI_cons, part, l, if_true, all, opn, Equiv.symm_apply_apply]

/-- the checks of step 10 -/
def Checks (v : S.Sent) : Prop :=
  S.dotp (nat v.f₁) (S.Ω₁ P c) = v.e₀ + S.lam₃ c * S.θ P x c v.m v.s + S.lam₃ c ^ 2 * v.e₂ ∧
  ∀ i, ∑ q : Fin S.nr, eqn S.k (S.r'' c) q * ι ((v.U i).1 q) + S.lam₃ c * (v.U i).2
    = S.encF (nat v.f₁) (S.opn c i)
/-- the verifier collects each value from its message -/
def gather (ms : List S.Sent) : S.Sent :=
  let a := fun i => ms.reverse.getI i
  ⟨fun κ => (a (S.rnd κ)).m κ, (a (S.ν + 27)).s, (a (S.ν + S.k + 28)).e₀, (a (S.ν + S.k + 28)).e₂,
    (a (S.ν + S.k + 29)).f₁, (a (S.ν + S.k + 30)).U⟩
def Accept (v : View S.Sent S.Ch) : Prop := S.Checks P x (S.feed v.2) (S.gather v.1)

/-- Good, on the challenges; spanning over 𝔽₂ is additive closure -/
structure GoodC : Prop where
  lam₁ : S.lam₁ c ≠ 0
  lam₂ : S.lam₂ c ≠ 0
  lam₃ : S.lam₃ c ≠ 0
  v₁ : S.v₁ P c ≠ 0
  qs : eqn S.k (S.r'' c) S.qs ≠ 0
  bits : AddSubgroup.closure {v | ∃ q < S.nr, ∃ p, 64 ≤ p ∧ p < 96 ∧ v = S.ϖ c q p} = ⊤
  rows : Submodule.span K {v | ∃ q < S.nr, v = eqn S.k (S.r'' c) q} = ⊤
def Good (_ : Fin 8 → K) (v : View S.Sent S.Ch) : Prop := S.GoodC P (S.feed v.2)
end Setup
end Reproofs.Protocol

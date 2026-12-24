import Vrf.Symmetric.Statement.Ascon
import Vrf.Vole.Gadget.Words
/-! # The Ascon VRF on bytes

The scheme of Statement/Ascon.lean as the crate in designs/d-symmetric/rust writes it: keys, outputs and proofs are strings of
bytes, and each hash is called on a string. Bit k of a string is bit k mod 8 of byte k / 8. -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vrf.Core Vrf.Ascon Vole AsconVrf
open Vrf.Math (bit Gf)
open Cipher (Blk Dg Pt)

/-! ## Bits and bytes -/
def bitAt (x : Bytes) (k : ℕ) : F2 := bit (x.getD (k / 8) 0).val (k % 8)
def number (n : ℕ) (f : ℕ → F2) : Fin (2 ^ n) := ⟨Nat.ofBits fun j : Fin n => f j = 1, Nat.ofBits_lt_two_pow _⟩
/-- The n bytes whose bit k is f k. -/
def pack (n : ℕ) (f : ℕ → F2) : Bytes := List.ofFn fun i : Fin n => number 8 fun j => f (8 * i + j)
/-- The n bytes with v i at place pos i, and zeros elsewhere. -/
def put {ι : Type} [Fintype ι] (n : ℕ) (pos : ι → ℕ) (v : Bits ι) : Bytes := pack n fun k => ∑ i with pos i = k, v i
/-- The bits at the places pos i, counted from byte a. -/
def get {ι : Type} (x : Bytes) (a : ℕ) (pos : ι → ℕ) : Bits ι := fun i => bitAt x (8 * a + pos i)
def str {n : ℕ} (v : Bits (Fin n)) : Bytes := put ((n + 7) / 8) Fin.val v
def word (n : ℕ) : Bytes := pack 4 (bit n)
def block (y : Block) : Bytes := pack 40 (flat y)
def blockAt (f : ℕ → F2) : Block := fun i j => f (64 * i + j.val)
def key (pk : AsconVrf.PK) : Bytes := str pk.1 ++ str pk.2.1 ++ str pk.2.2
def keyAt (x : Bytes) : AsconVrf.PK := (get x 0 Fin.val, get x 16 Fin.val, get x 36 Fin.val)
/-- The secret in 17 bytes from byte a. -/
def secretAt (x : Bytes) (a : ℕ) : Keys.Key := (get x a ZMod.val, get x (a + 8) ZMod.val, get x (a + 16) Fin.val)
theorem toK_bijective : Function.Bijective ((Gf.ev.toLinearMap : _ →ₗ[F2] Gf 128) ∘ₗ Crt.ofBits 128) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun a => ⟨fun i => bit a.word i, ?_⟩, by simp [Gf.card]⟩
  have : Crt.ofBits 128 (fun i => bit a.word i) = Gf.rep a := by
    ext i
    simp only [Crt.ofBits, Fintype.linearCombination_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
      Polynomial.coeff_X_pow, Gf.rep_apply, Math.coeff_poly, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases l : i < 128
    · rw [Finset.sum_eq_single ⟨i, l⟩ (fun j _ h => if_neg fun e => h (Fin.ext e.symm)) (by simp), if_pos rfl]
    · rw [Math.bit_of_lt a.word_lt (by omega)]; exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  exact (congrArg Gf.ev this).trans (Gf.ev_rep a)
/-- Bit i of a block is the coefficient of X^i. -/
def toK : Blk ≃ₗ[F2] Gf 128 := .ofBijective (Gf.ev.toLinearMap ∘ₗ Crt.ofBits 128) toK_bijective
def elements {n : ℕ} (a : Fin n → Gf 128) : Bytes := put (16 * n) (fun x : Fin n × Fin 128 => 128 * x.1 + x.2) fun x => toK.symm (a x.1) x.2
def elementsAt (x : Bytes) (a n : ℕ) : Fin n → Gf 128 := fun i => toK (get x (a + 16 * i) Fin.val)

/-! ## The three sets -/
inductive Size | recommended | fast | slow
namespace Size
variable (s : Size)
def τ : ℕ := match s with | recommended => 9 | fast => 14 | slow => 7
def b : ℕ := match s with | recommended => 112 | fast => 117 | slow => 109
/-- The bytes of a commitment. -/
def c : ℕ := match s with | recommended => 17 | fast => 19 | slow => 17
abbrev G : Gadget := Crt.even s.τ s.b
/-- The leaf with the number j. -/
def leaf (n j : ℕ) : Idx n := fun t => bit j t
/-- The commitments, tree by tree in batches of 64: the first 16 bytes of each, then byte 16 of each, and so on. -/
def coms (f : s.G.Leaves (Bits (Fin (8 * s.c)))) : Bytes := (List.finRange s.τ).flatMap fun i =>
  (List.range (2 ^ (s.G.n i + 1) / 64)).flatMap fun B =>
    let com (k : ℕ) := str (f i (leaf _ (64 * B + k)))
    ((List.range 64).flatMap fun k => (com k).take 16) ++
      (List.range (s.c - 16)).flatMap fun e => (List.range 64).map fun k => (com k).getD (16 + e) 0
/-- The bytes in a lane. -/
def lane : ℕ := s.c * (∑ i, 2 ^ (s.G.n i + 1)) / 8
end Size
/-- Lane r takes word r of each eight words of eight bytes, and the digests are woven in the same way. -/
def lane (x : Bytes) (r : Fin 8) : Bytes := (List.range (x.length / 64)).flatMap fun q => (x.drop (64 * q + 8 * r)).take 8
def weave (d : Fin 8 → Dg) : Bytes :=
  put 256 (fun x : Fin 8 × Fin 256 => 512 * (x.2 / 64) + 64 * x.1 + x.2 % 64) fun x => d x.1 x.2
variable (s : Size) (In : Type)
@[reducible] def setting : Setting where
  G := s.G
  b := s.b
  c := 8 * s.c
  Lane := Fin s.lane → Fin 256
  toK := toK
  eno := Crt.index
  sno := Fin.castLE (Nat.sub_le ..)
  lane f r k := (lane (s.coms f) r).getD k 0
abbrev P : Cipher.Params := params In (setting s)
/-- The relation, τ, b, c and the depths, as 24 words. -/
def header : Bytes :=
  ([2 + 8 * 9 + 1024 * 840, s.τ, s.b, s.c] ++ List.ofFn (Crt.depth s.τ s.b) ++ List.replicate (20 - s.τ) 0).flatMap word

/-! ## Proofs -/
def fixAt (x : {i // s.G.lead i} × Fin 712) : ℕ := 712 * x.1.1 + x.2
def garbledAt (x : s.G.E × (P s In).S.Mask) : ℕ := 12 * Crt.index x.1 + Cipher.mno _ x.2
def seedAt (x : s.G.Pos × Fin 128) : ℕ := 128 * Crt.pos x.1 + x.2
def comAt (x : Fin s.τ × Fin (8 * s.c)) : ℕ := 8 * s.c * x.1 + x.2
def chalAt (x : {p : s.G.Pos // s.G.lead p.1}) : ℕ := Crt.pos x.1
/-- The value, the corrections and the garbled bits. -/
def sent (y : Block) (fix : (P s In).S.Fix) (garbled : s.G.E → Bits (P s In).S.Mask) : Bytes :=
  block y ++ put (89 * s.τ) (fixAt s) fix.1.uncurry ++ put 468 (garbledAt s In) garbled.uncurry
abbrev Proof := Block × Vole.Proof (naming (R := (P s In).R) (Cipher.ops (P s In)) Stmt.name)
/-- The coefficients of the degree check are written from the highest. -/
def encode (π : Proof s In) : Bytes :=
  sent s In π.1 π.2.fix π.2.garbled ++ elements π.2.later.α ++ elements (π.2.later.a ∘ Fin.rev) ++
    put (16 * s.b) (seedAt s) (Function.uncurry π.2.opening) ++ put (s.c * s.τ) (comAt s) (Function.uncurry π.2.hidden) ++
    put ((s.b + 7) / 8) (chalAt s) π.2.later.c ++ word π.2.later.ctr.val
/-- Where the garbled bits, the seeds and the challenge start, and the whole length. -/
def Size.garbled : ℕ := 40 + 89 * s.τ
def Size.seeds : ℕ := s.garbled + 660
def Size.chal : ℕ := s.seeds + 16 * s.b + s.c * s.τ
def Size.len : ℕ := s.chal + (s.b + 7) / 8 + 4
/-- What the places of a proof hold. -/
def parse (x : Bytes) : Proof s In := (blockAt (bitAt x),
  { sent := (), fix := (Function.curry (get x 40 (fixAt s)), fun _ p => (p.2 trivial).elim)
    garbled := Function.curry (get x s.garbled (garbledAt s In)), opening := Function.curry (get x s.seeds (seedAt s))
    hidden := Function.curry (get x (s.seeds + 16 * s.b) (comAt s))
    later := { m0 := (), α := elementsAt x (s.garbled + 468) 4, m1 := (), msgs := fun _ => ()
               a := elementsAt x (s.garbled + 532) 8 ∘ Fin.rev, c := get x s.chal (chalAt s)
               ctr := number 32 fun k => bitAt x (8 * (s.len - 4) + k) } })
/-- A string of the wrong length, or with a bit set behind the challenge, is no proof. -/
def decode (x : Bytes) : Option (Proof s In) :=
  if x.length = s.len ∧ ∀ k, s.b ≤ k → k < 8 * ((s.b + 7) / 8) → bitAt x (8 * s.chal + k) = 0 then some (parse s In x) else none

/-! ## Oracles on strings -/
/-- The uses of SHAKE256. -/
inductive Use | point | first | second | input | output | salt | coins | one | two | three | delta
/-- The bits that a use reads. -/
@[reducible] def Use.bits : Use → ℕ | .point | .input => 320 | .delta => s.b | _ => 256
/-- A use with its string, a lane of SHAKE128, or a cipher. -/
abbrev Raw := (Use × Bytes ⊕ Bytes) ⊕ Cipher.Aes
abbrev Hashes : Use × Bytes ⊕ Bytes → Type := Two (fun z => Bits (Fin (z.1.bits s))) fun _ => Dg
abbrev Ans : Raw → Type := Two (Hashes s) Cipher.AesAns
def Hashes.law : (z : Use × Bytes ⊕ Bytes) → PMF (Hashes s z) | .inl _ => unif (Bits _) | .inr _ => unif Dg
/-- Random oracles and ideal ciphers. -/
def world : Env Raw (Ans s) := beside (.random (Hashes.law s)) (beside (idealCipher Blk Blk) (idealCipher Dg Blk))
def ask (u : Use) (x : Bytes) : Prog Raw (Ans s) (Bits (Fin (u.bits s))) := call (R := Ans s) (.inl (.inl (u, x)))
def state (v : Bits (Fin 320)) : Block := blockAt fun k => v (Fin.ofNat _ k)
variable {In} (bytes : In → Bytes)
def claim (pk : AsconVrf.PK) (x : In) (y : Block) : Bytes := key pk ++ bytes x ++ block y
/-- The hashes of the proof. -/
def proofHash : (z : Pt (P s In)) → Prog Raw (Ans s) z.Ans
  | .salt t => ask s .salt (header s ++ claim bytes t.pk t.x t.y)
  | .coins σ δ => ask s .coins (str σ ++ str δ)
  | .lane x => call (R := Ans s) (.inl (.inr (.ofFn x)))
  | .first σ d y fix garbled => ask s .one (str σ ++ weave d ++ sent s In y fix garbled)
  | .second h α β => ask s .two (str h ++ elements α ++ elements β)
  | .third h a a0 => ask s .three (str h ++ elements (a ∘ Fin.rev) ++ elements ![a0])
  | .delta h i => (fun v p => if l : chalAt s p < s.b then v ⟨_, l⟩ else 0) <$> ask s .delta (str h ++ word i.val)
/-- The hashes of keys and inputs. -/
def keyHash : (z : Hash In) → Prog Raw (Ans s) (AsconVrf.Ans expand In z)
  | .inl (.point r) => state <$> ask s .point (str r)
  | .inl (.first r) => ask s .first (str r)
  | .inl (.second r p) => ask s .second (str r ++ str p)
  | .inr (pk, x) => state <$> ask s .input (key pk ++ bytes x)
/-- Each call of the scheme as a call on a string. -/
def layer : (z : (Hash In ⊕ Cipher.Z (P s In)) ⊕ (AsconVrf.PK × In) × Block) →
    Prog Raw (Ans s) (Two (Two (AsconVrf.Ans expand In) (Cipher.V (P s In))) (fun _ => Dg) z)
  | .inl (.inl z) => keyHash s bytes z
  | .inl (.inr (.inl z)) => proofHash s bytes z
  | .inl (.inr (.inr c)) => call (R := Ans s) (.inr c)
  | .inr ((pk, x), y) => ask s .output (claim bytes pk x y)
/-- The typed scheme on these oracles. -/
@[reducible] def typed := (crate In (setting s)).via (layer s bytes)
/-- **The VRF on bytes.** A public key is any string of 56 bytes. -/
@[reducible] def scheme : Scheme Raw (Ans s) where
  PK := {x : Bytes // x.length = 56}
  In := In
  Out := Bytes
  Proof := Bytes
  verify pk x π := (decode s In π).elim (pure none) fun π => Option.map str <$> (typed s bytes).verify (keyAt pk) x π
  SK := Keys.Key
  Aux := Unit
  Leak := Unit
  keygen := Prod.map (fun pk => ⟨key pk, by simp [key, str, put, pack]⟩) id <$> (typed s bytes).keygen
  eval pk k x := Option.map str <$> (typed s bytes).eval (keyAt pk) k x
  prove pk k x a := Prod.map (Prod.map (Option.map (encode s In)) id) id <$> (typed s bytes).prove (keyAt pk) k x a
end Vrf.Symmetric.Coded

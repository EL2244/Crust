import Vrf.Lattice.Spec.Params
/-! # SPEC.md section 3: keys -/
namespace Vrf.Lattice
open Common (Bytes)

/-- A matrix with `r` blocks of `n` rows, and `n'` columns. -/
abbrev Mat (r n n' : ℕ) := Fin r → Fin n → Vec n'
def Mat.app {r n n' : ℕ} (A : Mat r n n') (z : Vec n') : Blocks r n := fun a i => ∑ l, A a i l * z l
/-- The matrix with coefficients Uniform(q), row by row. -/
def Mat.draw {L : ℕ} (r n n' q : ℕ) (s : Stream L) : Mat r n n' :=
  fun a i => Vec.of n' (uniform s 0 q) (256 * n' * (n * a + i))
/-- A layer of the public key, with its matrix. -/
structure Layer (r n n' : ℕ) where
  (t : Blocks r n) (A : Mat r n n')
/-- c·t + A·z. -/
def Layer.phase {r n n' : ℕ} (K : Layer r n n') (c : R) (z : Vec n') : Blocks r n := fun a i => c * K.t a i + K.A.app z a i
/-- t = M + e - A·s mod q. -/
def Layer.make {r n n' : ℕ} (q : ℕ) (A : Mat r n n') (M e : Blocks r n) (s : Vec n') : Layer r n n' :=
  ⟨fun a i => coef (· % q) (M a i + e a i - A.app s a i), A⟩
/-- P_a(f), for the stride τ and the radix r. -/
def part (τ r a : ℕ) (f : R) : R := .of fun u => if u.val / τ % r = 0 then at' f (u + a * τ) else 0
/-- The message of layer 1 or 2. Block `d` is digit d + 1. -/
def Masked.message (M : Masked) {n : ℕ} (s : Vec n) : Blocks M.ℓ n := fun d i => coef ((M.q / M.B ^ (d.val + 1) : ℕ) * ·) (s i)
/-- The message of a layer from 3 to 6. -/
def fanMessage (Δ τ r : ℕ) {n : ℕ} (s : Vec n) : Blocks r n := fun a i => coef (Δ * ·) (part τ r a (s i))

variable (P : Params)
/-- The matrices A_1 to A_6, which serve all keys. -/
structure Shared where
  (A1 : Mat P.L1.ℓ P.n1 P.n0) (A2 : Mat P.L2.ℓ P.n2 P.n1) (A3 A4 A5 : Mat 4 P.n2 P.n2) (A6 : Mat P.r6 P.n6 P.n2)
/-- `s i` is the stream XOF(0, LE_1(i + 1)). -/
def Shared.draw (s : Fin 6 → P.Stream) : Shared P :=
  ⟨.draw _ _ _ P.L1.q (s 0), .draw _ _ _ P.L2.q (s 1), .draw _ _ _ P.q (s 2), .draw _ _ _ P.q (s 3),
    .draw _ _ _ P.q (s 4), .draw _ _ _ P.q (s 5)⟩
/-- Layers 1 to 6. -/
structure Head where
  (K1 : Layer P.L1.ℓ P.n1 P.n0) (K2 : Layer P.L2.ℓ P.n2 P.n1) (K3 K4 K5 : Layer 4 P.n2 P.n2) (K6 : Layer P.r6 P.n6 P.n2)
/-- The binding rows, as one block. -/
abbrev Binding := Layer 1 P.bind P.n6
structure Secrets where
  (s0 : Vec P.n0) (s1 : Vec P.n1) (s2 s3 s4 s5 : Vec P.n2) (k : Vec P.n6)
  (e1 : Blocks P.L1.ℓ P.n1) (e2 : Blocks P.L2.ℓ P.n2) (e3 e4 e5 : Blocks 4 P.n2) (e6 : Blocks P.r6 P.n6) (e7 : Blocks 1 P.bind)
/-- Where the ternary draws begin in XOF(1, seed). -/
def Params.afterWeight : ℕ := 24 * (256 * P.n0)
/-- The draws from XOF(1, seed), in order. -/
def Secrets.draw (s : P.Stream) : Secrets P :=
  let f := ternary s P.afterWeight
  let a := 256 * (P.n1 + 4 * P.n2 + P.n6); let b := a + 256 * (P.L1.ℓ * P.n1 + P.L2.ℓ * P.n2)
  { s0 := .of _ fun i => (fixedWeight s (256 * P.n0) P.weight 0).getD i 0
    s1 := .of _ f, s2 := .of _ f (256 * P.n1), s3 := .of _ f (256 * (P.n1 + P.n2)), s4 := .of _ f (256 * (P.n1 + 2 * P.n2))
    s5 := .of _ f (256 * (P.n1 + 3 * P.n2)), k := .of _ f (256 * (P.n1 + 4 * P.n2))
    e1 := .of _ _ f a, e2 := .of _ _ f (a + 256 * P.L1.ℓ * P.n1), e3 := .of _ _ f b, e4 := .of _ _ f (b + 1024 * P.n2)
    e5 := .of _ _ f (b + 2048 * P.n2), e6 := .of _ _ f (b + 3072 * P.n2), e7 := .of _ _ f (b + 3072 * P.n2 + 256 * P.r6 * P.n6) }
/-- Which of the key's draws of Uniform(255) were repeated: all tries of the stream, more than KeyGen reads. -/
def Secrets.repeats (s : P.Stream) : List Bool := Lattice.repeats s P.afterWeight 255
variable {P}
def Head.make (A : Shared P) (S : Secrets P) : Head P :=
  ⟨.make P.L1.q A.A1 (P.L1.message S.s1) S.e1 S.s0, .make P.L2.q A.A2 (P.L2.message S.s2) S.e2 S.s1,
    .make P.q A.A3 (fanMessage P.Δ 1 4 S.s3) S.e3 S.s2, .make P.q A.A4 (fanMessage P.Δ 4 4 S.s4) S.e4 S.s3,
    .make P.q A.A5 (fanMessage P.Δ 16 4 S.s5) S.e5 S.s4, .make P.q A.A6 (fanMessage P.Δ 64 P.r6 S.k) S.e6 S.s5⟩
def Binding.make (A7 : Mat 1 P.bind P.n6) (S : Secrets P) : Binding P := Layer.make P.q A7 0 S.e7 S.k
def encodeT {r n : ℕ} (q : ℕ) (t : Blocks r n) : Bytes := pack (bits q) (t.list.map Int.toNat)
/-- The encodings of t_1 ‖ … ‖ t_6. -/
def Head.bytes (K : Head P) : Bytes :=
  encodeT P.L1.q K.K1.t ++ encodeT P.L2.q K.K2.t ++ encodeT P.q K.K3.t ++ encodeT P.q K.K4.t ++ encodeT P.q K.K5.t ++ encodeT P.q K.K6.t

/-! ## Reading a public key -/
variable (P)
/-- The moduli and the numbers of rows of the seven layers. -/
def Params.layers : List (ℕ × ℕ) := [(P.L1.q, P.L1.ℓ * P.n1), (P.L2.q, P.L2.ℓ * P.n2), (P.q, 4 * P.n2), (P.q, 4 * P.n2),
  (P.q, 4 * P.n2), (P.q, P.r6 * P.n6), (P.q, P.bind)]
/-- The bytes of the first `i` layers. -/
def Params.offset (i : ℕ) : ℕ := ((P.layers.take i).map fun l => 32 * l.2 * bits l.1).sum
/-- Coefficient `n` of t_(i + 1). -/
def readT (pk : Bytes) (i n : ℕ) : ℤ := unpack (bits (P.layers.getD i (0, 0)).1) (pk.drop (P.offset i)) n
/-- Step 1 of Verify. -/
def KeyOk (pk : Bytes) : Prop :=
  pk.length = P.offset 7 ∧ ∀ i < 7, ∀ n < 256 * (P.layers.getD i (0, 0)).2, readT P pk i n < (P.layers.getD i (0, 0)).1
instance (pk : Bytes) : Decidable (KeyOk P pk) := by unfold KeyOk; infer_instance
def Head.read (A : Shared P) (pk : Bytes) : Head P :=
  ⟨⟨.of _ _ (readT P pk 0), A.A1⟩, ⟨.of _ _ (readT P pk 1), A.A2⟩, ⟨.of _ _ (readT P pk 2), A.A3⟩,
    ⟨.of _ _ (readT P pk 3), A.A4⟩, ⟨.of _ _ (readT P pk 4), A.A5⟩, ⟨.of _ _ (readT P pk 5), A.A6⟩⟩
/-- `s` is the stream XOF(2, the first six encodings). -/
def Binding.read (s : P.Stream) (pk : Bytes) : Binding P := ⟨.of _ _ (readT P pk 6), .draw _ _ _ P.q s⟩
end Vrf.Lattice

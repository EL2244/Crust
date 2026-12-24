import Vrf.Lattice.Exec.Ring
import Vrf.Lattice.Spec.Scheme
/-! # Executable forms: streams and keys. A result of `none` says that the bytes asked of the hash ran out. -/
namespace Vrf.Lattice.Exec
open Common (Bytes)

/-- The first bytes of the hash's output on a string, as many as are asked. -/
abbrev Hash := Bytes → ℕ → ByteArray
/-- The stream that begins with `t` and goes on with zeros. -/
def pad (t : ByteArray) (L : ℕ) : Stream L := fun i => if h : i.val < t.size then t[i.val].toFin else 0
variable (P : Params) (H : Hash)
def ask (x : Bytes) (n : ℕ) : Option ByteArray := let t := H x n; if t.size = n ∧ n ≤ P.stream then some t else none
/-- The bytes asked for `n` draws of Uniform(M). -/
def room (M n : ℕ) : ℕ := (bits M + 7) / 8 * (n + n / 128 + 64)
/-- At least `n` draws of Uniform(M). -/
def draws (t : ByteArray) (start M n : ℕ) : Option (Array ℕ) :=
  let a := ((tries (pad t t.size) start M).filter (· < M)).toArray; if n ≤ a.size then some a else none
def matrix (x : Bytes) (r n n' q : ℕ) : Option (Array ℕ) := do draws (← ask P H x (room q (256 * n' * n * r))) 0 q (256 * n' * n * r)
def viewMat (r n n' : ℕ) (d : Array ℕ) : Mat r n n' := fun a i => Vec.of n' (viewN d) (256 * n' * (n * a + i))
def shared : Option (Shared P) := do
  let m (i : Fin 256) := matrix P H (xofIn P 0 [i])
  let a1 ← m 1 P.L1.ℓ P.n1 P.n0 P.L1.q; let a2 ← m 2 P.L2.ℓ P.n2 P.n1 P.L2.q; let a3 ← m 3 4 P.n2 P.n2 P.q
  let a4 ← m 4 4 P.n2 P.n2 P.q; let a5 ← m 5 4 P.n2 P.n2 P.q; let a6 ← m 6 P.r6 P.n6 P.n2 P.q
  pure ⟨viewMat _ _ _ a1, viewMat _ _ _ a2, viewMat _ _ _ a3, viewMat _ _ _ a4, viewMat _ _ _ a5, viewMat _ _ _ a6⟩

def sign (u : ℕ) : ℤ := if u % 2 = 0 then 1 else -1
def fixedWeight {L : ℕ} (s : Stream L) : (n w start : ℕ) → List ℤ
  | 0, _, _ => []
  | i + 1, w, start =>
    let u := word s start 24
    if u / 2 * (i + 1) / 2 ^ 191 < w then sign u :: fixedWeight s i (w - 1) (start + 24) else 0 :: fixedWeight s i w (start + 24)
/-- The secrets, from the list `w` of fixed weight and the ternary draws `f`. -/
def secretsOf (w f : ℕ → ℤ) : Secrets P :=
  let a := 256 * (P.n1 + 4 * P.n2 + P.n6); let b := a + 256 * (P.L1.ℓ * P.n1 + P.L2.ℓ * P.n2)
  { s0 := .of _ w
    s1 := .of _ f, s2 := .of _ f (256 * P.n1), s3 := .of _ f (256 * (P.n1 + P.n2)), s4 := .of _ f (256 * (P.n1 + 2 * P.n2))
    s5 := .of _ f (256 * (P.n1 + 3 * P.n2)), k := .of _ f (256 * (P.n1 + 4 * P.n2))
    e1 := .of _ _ f a, e2 := .of _ _ f (a + 256 * P.L1.ℓ * P.n1), e3 := .of _ _ f b, e4 := .of _ _ f (b + 1024 * P.n2)
    e5 := .of _ _ f (b + 2048 * P.n2), e6 := .of _ _ f (b + 3072 * P.n2), e7 := .of _ _ f (b + 3072 * P.n2 + 256 * P.r6 * P.n6) }
def ternaries : ℕ := 256 * (P.n1 + 4 * P.n2 + P.n6 + P.L1.ℓ * P.n1 + P.L2.ℓ * P.n2 + 12 * P.n2 + P.r6 * P.n6 + P.bind)
def secrets (seed : Bytes) : Option (Secrets P) := do
  let t ← ask P H (xofIn P 1 seed) (P.afterWeight + room 255 (ternaries P))
  let w := (fixedWeight (pad t t.size) (256 * P.n0) P.weight 0).toArray
  let f ← draws t P.afterWeight 255 (ternaries P)
  pure (secretsOf P (w.getD · 0) fun i => viewN f i % 3 - 1)

/-- The size of the factors for which the values of a layer are prepared. -/
def reach : ℕ := P.p + 2 ^ 22
def layer {r n n' : ℕ} (q : ℕ) (A : Mat r n n') (M e : Blocks r n) (s : Vec n') : Fast r n n' :=
  let As := (Fast.make q 1 ⟨0, A⟩).phase 0 s
  let t := tabB fun a i => coef (· % q) (M a i + e a i - viewB As a i)
  .make q (reach P) ⟨viewB t, A⟩
/-- Layers 1 to 6, and the binding rows. -/
structure FastHead where
  (K1 : Fast P.L1.ℓ P.n1 P.n0) (K2 : Fast P.L2.ℓ P.n2 P.n1) (K3 K4 K5 : Fast 4 P.n2 P.n2) (K6 : Fast P.r6 P.n6 P.n2)
abbrev FastBinding := Fast 1 P.bind P.n6
variable {P}
def FastHead.view (K : FastHead P) : Head P := ⟨K.K1.K, K.K2.K, K.K3.K, K.K4.K, K.K5.K, K.K6.K⟩
def FastHead.make (A : Shared P) (S : Secrets P) : FastHead P :=
  ⟨layer P P.L1.q A.A1 (P.L1.message S.s1) S.e1 S.s0, layer P P.L2.q A.A2 (P.L2.message S.s2) S.e2 S.s1,
    layer P P.q A.A3 (fanMessage P.Δ 1 4 S.s3) S.e3 S.s2, layer P P.q A.A4 (fanMessage P.Δ 4 4 S.s4) S.e4 S.s3,
    layer P P.q A.A5 (fanMessage P.Δ 16 4 S.s5) S.e5 S.s4, layer P P.q A.A6 (fanMessage P.Δ 64 P.r6 S.k) S.e6 S.s5⟩
def encodeT {r n : ℕ} (q : ℕ) (t : Blocks r n) : Bytes := pack (bits q) (t.list.map Int.toNat)
def headBytes (K : Head P) : Bytes :=
  encodeT P.L1.q K.K1.t ++ encodeT P.L2.q K.K2.t ++ encodeT P.q K.K3.t ++ encodeT P.q K.K4.t ++ encodeT P.q K.K5.t ++ encodeT P.q K.K6.t
variable (P)
/-- A public key, read and prepared. -/
structure Public where
  (K : FastHead P) (K7 : FastBinding P) (pk : Bytes)
structure Key extends Public P where
  (seed : Seed) (S : Secrets P)
def expandSeedWith (A : Shared P) (seed : Seed) : Option (Key P) := do
  let S ← secrets P H (List.ofFn seed)
  let K := FastHead.make A S; let head := headBytes K.view
  let a7 ← matrix P H (xofIn P 2 head) 1 P.bind P.n6 P.q
  let K7 := layer P P.q (viewMat _ _ _ a7) 0 S.e7 S.k
  pure ⟨⟨K, K7, head ++ encodeT P.q K7.K.t⟩, seed, S⟩
def expandSeed (seed : Seed) : Option (Key P) := do expandSeedWith P H (← shared P H) seed

/-- The coefficients of t_(i + 1). -/
def readT (pk : Bytes) (i : ℕ) : Array ℕ :=
  let l := P.layers.getD i (0, 0); split (bits l.1) (256 * l.2) (le (pk.drop (P.offset i)))
/-- Step 1 of Verify. -/
def keyOk (pk : Bytes) : Bool :=
  pk.length = P.offset 7 && (List.range 7).all fun i => let q := (P.layers.getD i (0, 0)).1; (readT P pk i).all (· < q)
def readLayer (pk : Bytes) (i q : ℕ) {r n n' : ℕ} (A : Mat r n n') : Fast r n n' :=
  let t := readT P pk i; .make q (reach P) ⟨.of _ _ (viewN t), A⟩
def readHead (A : Shared P) (pk : Bytes) : FastHead P :=
  ⟨readLayer P pk 0 P.L1.q A.A1, readLayer P pk 1 P.L2.q A.A2, readLayer P pk 2 P.q A.A3, readLayer P pk 3 P.q A.A4,
    readLayer P pk 4 P.q A.A5, readLayer P pk 5 P.q A.A6⟩
def readPublic (A : Shared P) (pk : Bytes) : Option (Public P) := do
  let a7 ← matrix P H (xofIn P 2 (pk.take (P.offset 6))) 1 P.bind P.n6 P.q
  pure ⟨readHead P A pk, readLayer P pk 6 P.q (viewMat _ _ _ a7), pk⟩
end Vrf.Lattice.Exec

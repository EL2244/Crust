import VrfRefine.LatticeVrf.Statement.Hash
/-! # Rust's values as the model's -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)

abbrev Elt (ty : IScalarTy) := Array (IScalar ty) 256#usize
abbrev Poly := Elt .I32
abbrev Res := Elt .I64
abbrev qq : ℤ := 281474305622017
section
variable {ty : IScalarTy}
def poly (a : Elt ty) : R := .of fun u => (a.val[u.val]!).val
def vec (n : ℕ) (l : List (Elt ty)) : Vec n := fun i => poly l[i.val]!
def blocks (r n : ℕ) (l : List (Elt ty)) : Blocks r n := fun a i => poly l[n * a.val + i.val]!
/-- Coefficient k in the order of SPEC.md, section 1. -/
def co (l : List (Elt ty)) (k : ℕ) : ℤ := (l[k / 256]!.val[k % 256]!).val
def In (lo hi : ℤ) (a : Elt ty) : Prop := ∀ n < 256, lo ≤ (a.val[n]!).val ∧ (a.val[n]!).val ≤ hi
def Within (lo hi : ℤ) (l : List (Elt ty)) : Prop := ∀ i < l.length, In lo hi l[i]!
end
deriving instance Inhabited for u256.U256, ring.ntt.Spectra, ring.Matrix, ring.field.Constant, coder.Interval, params.Shape,
  params.FanLayer, params.StretchLayer
def num (x : u256.U256) : ℕ := x.high.val * 2 ^ 128 + x.low.val
def value (w : Array u256.U256 4#usize) : Fin cat1.m → ℤ := fun i => num w.val[i.val]!
/-- The mask c holds the truth of p. -/
def Is (c : ct.Choice) (p : Prop) : Prop := (c.val = -1 ∧ p) ∨ (c.val = 0 ∧ ¬ p)
/-- No check has failed. -/
def Fine (g : ct.RangeChecks) : Prop := 0 ≤ g.slack.val

/-! ## Keys -/
def sharedOf (g : Oracle) : Shared cat1 := .draw cat1 fun i => g (xofIn cat1 0 [Fin.ofNat 256 (i.val + 1)])
def Reduced (q : ℤ) {r n n' : ℕ} (L : Layer r n n') : Prop :=
  (∀ a i u, 0 ≤ L.t a i u ∧ L.t a i u < q) ∧ ∀ a i l u, 0 ≤ L.A a i l u ∧ L.A a i l u < q
section
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
/-- phase computes the phase of L modulo q. -/
def IsLayer (k : keys.PublicKey) (index : Usize) {r n n' : ℕ} (L : Layer r n n') : Prop := ∀ c (z : Slice Poly), z.val.length = n' →
  k.phase index c z ⦃ φ => φ.val.length = r * n ∧ Within 0 (qq - 1) φ.val ∧
    blocks r n φ.val = fun a i => coef (· % qq) (L.phase (poly c) (vec n' z.val) a i) ⦄
structure IsKey (k : keys.PublicKey) (K : Head cat1) (K7 : Binding cat1) (pk : Bytes) : Prop where
  (bytes : bytes k.bytes.val = pk) (hash : V.Keyed k.hash pk)
  (l1 : IsLayer k 0#usize K.K1) (l2 : IsLayer k 1#usize K.K2) (l3 : IsLayer k 2#usize K.K3) (l4 : IsLayer k 3#usize K.K4)
  (l5 : IsLayer k 4#usize K.K5) (l6 : IsLayer k 5#usize K.K6) (l7 : IsLayer k 6#usize K7)
  (r1 : Reduced (2 ^ 15) K.K1) (r2 : Reduced (2 ^ 20) K.K2)
omit D in
structure IsInput (h : function.HashedInput) (pk : Bytes) (x : Input) (b : Vec cat1.n6) : Prop where
  (hash : V.Given h.hash pk x) (length : h.b.val.length = 36) (range : ∀ l u, 0 ≤ b l u ∧ b l u < 2 ^ 200)
  limbs : ∀ (l : Fin cat1.n6) (u : Fin 256), ∀ j < 8, ((h.b.val[l.val]!.val[j]!).val[u.val]!).val = b l u / 2 ^ (25 * j) % 2 ^ 25
end
/-- A list of n ternary elements. -/
def Tern (n : ℕ) (l : List Poly) : Prop := l.length = n ∧ Within (-1) 1 l
structure IsSecrets (s : keys.Secrets) (S : Secrets cat1) : Prop where
  (ls : s.s.val.length = 7) (le : s.e.val.length = 7)
  (ts : ∀ i < 7, Tern ([3, 4, 9, 9, 9, 9, 36][i]!) s.s.val[i]!.val) (te : ∀ i < 7, Tern ([24, 36, 36, 36, 36, 72, 8][i]!) s.e.val[i]!.val)
  (s0 : vec _ s.s.val[0]!.val = S.s0) (s1 : vec _ s.s.val[1]!.val = S.s1) (s2 : vec _ s.s.val[2]!.val = S.s2)
  (s3 : vec _ s.s.val[3]!.val = S.s3) (s4 : vec _ s.s.val[4]!.val = S.s4) (s5 : vec _ s.s.val[5]!.val = S.s5)
  (k : vec _ s.s.val[6]!.val = S.k)
  (e1 : blocks _ _ s.e.val[0]!.val = S.e1) (e2 : blocks _ _ s.e.val[1]!.val = S.e2) (e3 : blocks _ _ s.e.val[2]!.val = S.e3)
  (e4 : blocks _ _ s.e.val[3]!.val = S.e4) (e5 : blocks _ _ s.e.val[4]!.val = S.e5) (e6 : blocks _ _ s.e.val[5]!.val = S.e6)
  (e7 : blocks _ _ s.e.val[6]!.val = S.e7)
  weight : S.s0.inner S.s0 = 512
structure IsClaim (c : claim.Claim) (b : Bytes) : Prop where
  (bytes : bytes c.bytes.val = b) (ok : ClaimOk cat1 b) (centres : value c.centres = centres cat1 b)

/-! ## The coder -/
def dec (d : coder.Decoder) : ℕ := Nat.ofDigits 65536 (nats d.digits.val)
structure IsTable (t : List U32) (f : Table) : Prop where
  (cumulative : nats t = (List.range (f.length + 1)).map f.below) (total : f.sum = 65536) (pos : ∀ a ∈ f, 0 < a)
/-- The encoder holds the symbols l, the last first. -/
structure IsWritten (e : coder.Encoder) (l : List (Table × ℕ)) : Prop where
  symbols : e.symbols.val.reverse.map (fun s => (s.start.val, s.frequency.val)) = l.map fun s => (s.1.below s.2, s.1.getD s.2 0)
  fits : ∀ s ∈ l, 0 < s.1.getD s.2 0 ∧ s.1.below s.2 + s.1.getD s.2 0 ≤ 65536

/-! ## Stretch -/
def layer1 : params.StretchLayer := ⟨1#usize, 15#u32, 2#u32, 6#u32, 5#i32, 24#i32⟩
def layer2 : params.StretchLayer := ⟨2#usize, 20#u32, 4#u32, 4#u32, 10#i32, 48#i32⟩
/-- The form I of Cut follows the model's form. `Rel k` relates the states after k calls. -/
def Follows {C σ : Type} (I : expand.stretch.Cut C) (Rel : ℕ → C → σ → Prop) (layer : params.StretchLayer) {ℓ n : ℕ}
    (cut : Cut σ ℓ n) : Prop :=
  ∀ k < 12, ∀ (d : Fin (ℓ + 1)) (call : Usize) (w : U32) (u : Slice Poly) s t, call.val = d → 12 ≤ w.val → w.val ≤ 16 →
    u.val.length = n → Within 0 (2 ^ 20) u.val → Rel k s t → I.cut s layer call w u ⦃ r s' =>
      let m := (cut d (2 ^ w.val) (vec n u.val)).run t
      r.val.length = n ∧ vec n r.val = m.1 ∧ Rel (k + 1) s' m.2 ∧ ∀ j < 256 * n, |co r.val j - co u.val j / 2 ^ w.val| ≤ 4 ⦄
structure IsMasks (m : prove.state.Masks) (m1 : Blocks (cat1.L1.ℓ + 1) cat1.n1) (m2 : Blocks (cat1.L2.ℓ + 1) cat1.n2) (B1 B2 : ℤ) : Prop where
  (l1 : m.val[0]!.val.length = 28) (l2 : m.val[1]!.val.length = 45) (e1 : blocks _ _ m.val[0]!.val = m1) (e2 : blocks _ _ m.val[1]!.val = m2)
  (b1 : Within (-B1) B1 m.val[0]!.val) (b2 : Within (-B2) B2 m.val[1]!.val)
structure IsResponse (s : expand.Response) (c : Fin cat1.T → ℤ) (z : Vec cat1.n0) (Bc Bz : ℤ) : Prop where
  (ec : poly s.c = low c) (lz : s.z.val.length = 3) (ez : vec _ s.z.val = z) (bc : In (-Bc) Bc s.c) (bz : Within (-Bz) Bz s.z.val)
structure IsState (s : prove.state.State) (y : State cat1) (Bc Bz B1 B2 : ℤ) : Prop where
  (response : IsResponse s.response y.1 y.2.1 Bc Bz) (masks : IsMasks s.masks y.2.2.1 y.2.2.2 B1 B2)

/-! ## Fan and the first message -/
/-- The guards of Fan, on the result z of Stretch. -/
def FanGuards (K : Head cat1) (c : R) (z : Vec cat1.n2) : Prop :=
  FanGuard cat1.q cat1.Δ cat1.p 1 K.K3 c (fun _ => z) ∧ FanGuard cat1.q cat1.Δ cat1.p 4 K.K4 c (fan3 K c z) ∧
  FanGuard cat1.q cat1.Δ cat1.p 16 K.K5 c (fan4 K c z) ∧ FanGuard cat1.q cat1.Δ cat1.p 64 K.K6 c (fan5 K c z)
def TestGuards (K7 : Binding cat1) (b : Vec cat1.n6) (claim : Bytes) (cj : ℤ) (zj : Vec cat1.n6) : Prop :=
  let U : ℤ := cat1.unit claim.length
  (∀ i k, Keeps (bindPhase K7 cj zj i k % cat1.Δ) (cj % 2) cat1.Δ) ∧
    ∀ i, Keeps (valuePhase b claim cj zj i % (cat1.G * U)) (cj % 2 * (U / 2)) (cat1.G * U)
theorem guard_iff (y : State cat1) (K K7 b claim) : Guard y K K7 b claim ↔ FanGuards K (low y.1) (y.stretch K) ∧
    ∀ j, TestGuards K7 b claim (y.1 j) (fan K (low y.1) (y.stretch K) j) := by
  simp only [Guard, FanGuards, TestGuards, and_assoc]

/-! ## Secret keys -/
/-- The model's key for a seed. -/
def keyOf (g : Oracle) (seed : Seed) : SecretKey cat1 :=
  let s := g (xofIn cat1 1 (List.ofFn seed)); let S := Secrets.draw cat1 s; let K := Head.make (sharedOf g) S
  let K7 := Binding.make (.draw _ _ _ cat1.q (g (xofIn cat1 2 K.bytes))) S
  ⟨seed, S, Secrets.repeats cat1 s, K, K7, K.bytes ++ encodeT cat1.q K7.t⟩
structure IsSecretKey [X : Ext] [D : Cache] {g : Oracle} (V : Views X g) (k : keys.SecretKey) (k' : SecretKey cat1) : Prop where
  (seed : fixed 32 k.seed.val = k'.seed) (tk : Tern 36 k.k.val) (ek : vec _ k.k.val = k'.S.k)
  (movement : IsState k.movement (move k'.S ⟨0, by decide⟩) 1 1 1 1) (weight : k'.S.s0.inner k'.S.s0 = 512)
  (key : IsKey V k.public k'.K k'.K7 k'.pk)
end VrfRefine.LatticeVrf

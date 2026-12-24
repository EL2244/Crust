import Vrf.Symmetric.Statement.Ascon
/-! # The constraints of the Ascon VRF, and what the frame needs of them -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Fintype

/-! ## Relations with no further round -/
/-- There is no pad and no further round, and the constraints read no message. -/
structure Flat {K W P : Type} (R : Rel K W P) : Prop where
  (pad : IsEmpty P) (more : R.more = 0) (quad : ∀ s m m', R.quad s m = R.quad s m')
  high : ∀ s m m' l l', R.high s m l = R.high s m' l'
/-- A point is doomed if it fails a constraint of the degree check. -/
def failing {K W P : Type} [Field K] (R : Rel K W P) (h : R.more = 0) : R.Doom 0 :=
  ⟨fun s m x l => ∃ k, R.high s m l k x ≠ 0, fun _ _ _ _ _ a b => absurd (h ▸ b) a.not_ge, fun _ _ _ _ d _ => d⟩
/-- If the constraints force bits, a statement that no string of bits meets is false over all of K. -/
def FlatSound : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (h : Flat R) a, R.Boolean →
  let U := Outer.fixed R a; let D := failing R h.more; U.Dooms D ∧ U.Reads D ∧ U.Carries ∧ U.Honest ∧ U.hiding.Honest

namespace AsconVrf
open Keys (Key)
/-! ## Constraints -/
/-- **The constraints have degree 9 and force bits. They hold exactly for the witness of a key that opens pk and gives y.** -/
def Constraints : Prop := ∀ (In K : Type) [Field K] [Algebra F2 K], let R := rel In K
  Flat R ∧ R.Graded 9 ∧ R.Boolean ∧ ∀ s a w, R.Holds (s, a) w ↔ Valid s (keyOf w) ∧ w = witness s (keyOf w)
/-- The witness holds the key and starts with the offset, which is (k₁, k₂). It is zero for a share 2^-128 of the keys. -/
def Offsets : Prop := (∀ In (s : St In) k, keyOf (witness s k) = k ∧ witness s k ∘ .inl = offset k) ∧
  (∀ k k' : Key, offset k = offset k' ↔ (k.1, k.2.1) = (k'.1, k'.2.1)) ∧ ∀ δ, mass (unif Key) {k | offset k = δ} = 1 / 2 ^ 128
/-- What the frame needs, for each expansion and each proof of the slim shape. With hashed trees the offset must not be zero. -/
def Framed : Prop := ∀ (In Z Z' : Type) (V : Z → Type) (V' : Z' → Type) (X : Keys.Expand T V') e he h₁ h₂
  (G : Gadget) (Com : Type) [Fintype Com] [Inhabited Com] a, let F := frame (V := V) X In e he h₁ h₂
  let U := Outer.fixed (S := G.lean (Fin 128) (Fin 712) Empty Com 8 4) (rel In G.K) a
  F.Forces U.rel ∧ F.Forces U.hiding.rel ∧ ∀ (O : Ops _ Z V) M once t,
    F.Honest (O.system M U once t) (fun _ => True) ∧ F.Honest (O.system M U.hiding once t) (offset · ≠ 0)

/-! ## Parameters -/
/-- The orders are one to one. -/
structure Setting.Wired (u : Setting) : Prop where
  (eno : u.eno.Injective) (few : ∀ e, u.eno e < 2 ^ 20) (sno : u.sno.Injective) (lane : u.lane.Injective)
/-- The crate's sets meet the premises of the theorems on AES trees, and a counter is a forgery with chance at most 2^-128. -/
def Sets : Prop := ∀ (In : Type) (u : Setting), u.Crate → u.Wired → let P := params In u
  P.Ok ∧ u.G.Exact ∧ card u.G.K = 2 ^ 128 ∧ card u.G.Chal = 2 ^ u.b ∧ 0 < P.thr ∧ P.thr ≤ 2 ^ 64 ∧
    (9 : ℝ) / card u.G.Chal * (P.thr / 2 ^ 64) ≤ 1 / 2 ^ 128
/-- With hashed trees each round errs with chance at most 2^-128, for up to 2^128 points. -/
def Rounds : Prop := ∀ (G : Gadget) (c b : ℕ) (z : Sizes) (n : ℝ), card G.K = 2 ^ 128 → card G.Chal = 2 ^ b → 0 ≤ n → n ≤ 2 ^ 128 →
  (z.num / z.den : ℝ) ≤ 2 ^ b / 2 ^ 128 / 9 → roundErr (G.lean (Fin 128) (Fin 712) Empty (Bits (Fin c)) 8 4) z n 0 = 1 / 2 ^ 128
end AsconVrf
end Vrf.Symmetric

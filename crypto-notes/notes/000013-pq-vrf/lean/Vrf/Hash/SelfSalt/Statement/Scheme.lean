import Vrf.Hash.Statement.Model
import Mathlib.Data.Set.Card
/-! # The self-salting chain (designs/d-hash, section 4)

Values have w bytes, and the design takes w = 17. x(j − 2) = F(ρ, j, x(j − 1), x(j)), and the key is (ρ, x(−1), x(0)).
A follower holds the last two values. As in the model, the algorithms are written for any monad. -/
namespace Vrf.Hash.SelfSalt
open Common
variable {M : Type → Type _} [Monad M] {V Msg : Type}

/-! ## The follower, for any step F -/
/-- From y = x(i + k − 1) and z = x(i + k), the values x(i − 1), …, x(i + k), by k steps. -/
def fill (F : ℕ → V → V → M V) (i : ℕ) : (k : ℕ) → (y z : V) → M (List V)
  | 0, y, z => pure [y, z]
  | k + 1, y, z => do let x ← F (i + k + 1) y z; let l ← fill F i k x y; pure (l ++ [z])
/-- A proof is one value for the next slot, or two values after k + 1 skipped slots. -/
inductive Move (V : Type) | next (z : V) | jump (k : ℕ) (y z : V)
def Move.skips : Move V → ℕ | .next _ => 0 | .jump k .. => k + 1
/-- The follower has seen i slots and holds u = x(i − 1) and v = x(i). If it accepts all proofs, the result lists the values
of the slots from i + 1 on, with those of skipped slots as it computed them. -/
def follow [DecidableEq V] (F : ℕ → V → V → M V) : (i : ℕ) → (u v : V) → List (Move V) → M (Option (List V))
  | _, _, _, [] => pure (some [])
  | i, u, v, .next z :: l => do
    if (← F (i + 1) v z) = u then Option.map (z :: ·) <$> follow F (i + 1) v z l else pure none
  | i, u, v, .jump k y z :: l => do
    let f ← fill F i (k + 2) y z
    if f.take 2 = [u, v] then Option.map (f.drop 2 ++ ·) <$> follow F (i + k + 2) y z l else pure none
/-- A history: values for the slots from i + 1 on that pass all checks under the fixed step f. -/
def History (f : ℕ → V → V → V) : (i : ℕ) → (u v : V) → List V → Prop
  | _, _, _, [] => True
  | i, u, v, z :: l => f (i + 1) v z = u ∧ History f (i + 1) v z l
/-- The values that a set of histories from slot 1 gives to slot t + 1. -/
def values (C : Set (List V)) (t : ℕ) : Set V := {x | ∃ h ∈ C, h[t]? = some x}
/-- The claim of Theorem 4: a slot has at most one value if a later slot has any, and at most 31 in each case. -/
def Sound (C : Set (List V)) : Prop :=
  ∀ t, ((values C (t + 1)).Nonempty → (values C t).Subsingleton) ∧ (values C t).encard ≤ 31

/-! ## The scheme -/
structure Key (w : ℕ) where (salt : Half) (u v : Str w)
  deriving DecidableEq
/-- The uses of the hash. -/
inductive Point (w : ℕ) (Msg : Type)
  | link (ρ : Half) (j : Fin (2 ^ 32)) (a b : Str w)
  | output (pk : Key w) (j : Fin (2 ^ 32)) (x : Str w) (m : Msg)
variable {w : ℕ}
def Key.bytes (k : Key w) : Bytes := .ofFn k.salt ++ .ofFn k.u ++ .ofFn k.v
def Move.bytes : Move (Str w) → Bytes | .next z => .ofFn z | .jump _ y z => .ofFn y ++ .ofFn z
/-- The inputs of SHA-256 in ref.py, whose labels are the letters f and y. -/
def Point.bytes : Point w Bytes → Bytes
  | .link ρ j a b => 102 :: (.ofFn ρ ++ be 4 j ++ .ofFn a ++ .ofFn b)
  | .output pk j x m => 121 :: (pk.bytes ++ be 4 j ++ .ofFn x ++ be 8 m.length ++ m)
variable [hw : Fact (w ≤ 32)] (H : Point w Msg → M Node)
instance : Fact (16 ≤ 32) := ⟨by decide⟩
instance : Fact (17 ≤ 32) := ⟨by decide⟩
/-- F is the hash cut to w bytes. -/
def step (ρ : Half) (j : ℕ) (a b : Str w) : M (Str w) := (cut w · hw.out) <$> H (.link ρ (ix j) a b)
/-- The honest chain x(−1), …, x(N + 1) from its last two values. One value lies beyond the last slot N. -/
def chain (N : ℕ) (ρ : Half) (y z : Str w) : M (List (Str w)) := fill (step H ρ) 0 (N + 1) y z
def check (pk : Key w) (run : List (Move (Str w))) : M (Option (List (Str w))) := follow (step H pk.salt) 0 pk.u pk.v run
omit hw in
def output (pk : Key w) (j : ℕ) (x : Str w) (m : Msg) : M Node := H (.output pk (ix j) x m)

/-! ## The plain chain of short values, which is broken -/
/-- x(j − 1) = G(j, x(j)), with the follower holding v. -/
def plain [DecidableEq V] (G : ℕ → V → M V) : (i : ℕ) → (v : V) → List V → M (Option (List V))
  | _, _, [] => pure (some [])
  | i, v, z :: l => do if (← G (i + 1) z) = v then Option.map (z :: ·) <$> plain G (i + 1) z l else pure none
end Vrf.Hash.SelfSalt

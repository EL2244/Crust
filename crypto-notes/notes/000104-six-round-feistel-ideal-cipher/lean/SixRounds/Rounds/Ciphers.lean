import SixRounds.Definitions

/-!
# The two constructions as families of permutations

Under each key, both constructions apply one permutation for each round. In this form it is plain that they are ciphers, and
that a longer construction is a shorter one followed by further rounds.
-/

noncomputable section
namespace SixRounds
open Cryptography

variable {K W X : Type} {r r' : ℕ}

/-- The oracle of a family of permutations. -/
def oracleOf (E : K → Equiv.Perm X) (z : K × Bool × X) : X := bothWays (E z.1) z.2

/-- Apply the permutations `g 0`, `g 1`, … in turn. -/
def inTurn (g : Fin r → Equiv.Perm X) : Equiv.Perm X := (List.ofFn g).reverse.prod

theorem inTurn_succ (g : Fin (r + 1) → Equiv.Perm X) :
    inTurn g = (inTurn fun i : Fin r => g i.castSucc).trans (g (Fin.last r)) := by
  rw [inTurn, List.ofFn_succ_last, List.reverse_concat']
  rfl

theorem inTurn_apply (g : Fin r → Equiv.Perm X) (x : X) : inTurn g x = Fin.foldl r (fun x i => g i x) x := by
  induction r with
  | zero => simp [inTurn]
  | succ r ih => simp [inTurn_succ, Fin.foldl_succ_last, ih]

theorem inTurn_symm_apply (g : Fin r → Equiv.Perm X) (y : X) :
    (inTurn g).symm y = Fin.foldr r (fun i y => (g i).symm y) y := by
  induction r generalizing y with
  | zero => simp [inTurn, Equiv.Perm.one_def]
  | succ r ih => simp [inTurn_succ, Fin.foldr_succ_last, ih]

/-- Apply the permutations `g r`, `g (r + 1)`, … in turn. -/
def inTurnFrom (r : ℕ) (g : Fin r' → Equiv.Perm X) : Equiv.Perm X :=
  inTurn fun i : Fin r' => if i.val < r then 1 else g i

/-- The first `r` rounds can be split off. -/
theorem inTurn_split (le : r ≤ r') (f : Fin r → Equiv.Perm X) (g : Fin r' → Equiv.Perm X) :
    inTurn (fun i : Fin r' => if h : i.val < r then f ⟨i, h⟩ else g i) = (inTurn f).trans (inTurnFrom r g) := by
  unfold inTurnFrom
  induction r', le using Nat.le_induction with
  | base => simp [inTurn, ← Equiv.Perm.mul_def]
  | succ r' le ih =>
    have := ih fun i => g i.castSucc
    ext x
    simp [inTurn_succ, this, not_lt.2 le]

/-! ## Feistel and Even–Mansour -/

variable [AddGroup W]

/-- One Feistel round. Unlike the library's `feistelRound`, it does not need the group to be abelian. -/
def roundPerm (f : W → W) : Equiv.Perm (W × W) where
  toFun x := (x.2, x.1 + f x.2)
  invFun y := (y.2 - f y.1, y.1)
  left_inv x := by simp
  right_inv y := by simp

theorem feistel_eq_oracleOf (F : Fin r × K × W → W) :
    feistel F = oracleOf fun k => inTurn fun i => roundPerm fun x => F (i, k, x) := by
  funext ⟨k, b, x⟩
  cases b
  · exact (inTurn_symm_apply (fun i => roundPerm fun x => F (i, k, x)) x).symm
  · exact (inTurn_apply (fun i => roundPerm fun x => F (i, k, x)) x).symm

theorem evenMansour_eq_oracleOf (γ : Fin (r + 1) → K → W) (P : Fin r → Equiv.Perm W) :
    evenMansour γ (oracleOf P) = oracleOf fun k =>
      (inTurn fun i => (Equiv.addRight (γ i.castSucc k)).trans (P i)).trans (Equiv.addRight (γ (Fin.last r) k)) := by
  funext ⟨k, b, x⟩
  cases b <;> simp [evenMansour, oracleOf, bothWays, inTurn_apply, inTurn_symm_apply, sub_eq_add_neg]

end SixRounds

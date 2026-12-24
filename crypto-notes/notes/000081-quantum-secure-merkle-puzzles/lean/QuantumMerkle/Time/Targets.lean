import QuantumMerkle.Time.Field

/-!
# Target vectors as arrays

A program numbers the nodes of each height from the left, so that node `u` has the children `2 u` and `2 u + 1`. It keeps a
target vector as an array, whose entry `(h, u)` is the target of node `u` at height `h + 1`.
-/

noncomputable section
namespace QuantumMerkle.Time
open Complexity.WordRAM

section
variable {K α : Type} {d : ℕ}

/-- The subtree at node `u` of height `n`, when the targets are given by height and number. -/
def targetsBelow (g : ℕ → ℕ → K) : (n u : ℕ) → Targets K n
  | 0, _ => .leaf
  | n + 1, u => .node (g n u) fun side => targetsBelow g n (2 * u + side.toNat)

/-- The leaves below node `u` of height `h`. -/
def block (x : Fin (2 ^ d) → α) (h u : ℕ) : Fin (2 ^ h) → α :=
  fun j => x ⟨(u * 2 ^ h + j) % 2 ^ d, Nat.mod_lt _ d.two_pow_pos⟩

theorem block_root (x : Fin (2 ^ d) → α) : block x d 0 = x := funext fun j => by simp [block, Nat.mod_eq_of_lt]

theorem block_comp_leafOf (x : Fin (2 ^ d) → α) (h u : ℕ) (side : Bool) :
    block x (h + 1) u ∘ leafOf side = block x h (2 * u + side.toNat) := by
  refine funext fun j => congrArg x (Fin.ext (congrArg (· % 2 ^ d) ?_))
  cases side <;> simp [leafOf] <;> ring

/-- The maker's target at each node is the sum of the labels of two blocks. -/
theorem targetsOf_block {ℓ : ℕ} (S : Setup ℓ) (C : S.Candidate d) (n u : ℕ) : S.targetsOf (block C n u) =
    targetsBelow (fun h u => S.label (block C h (2 * u)) + S.label (block C h (2 * u + 1))) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [Setup.targetsOf, targetsBelow, block_comp_leafOf, ih]

private theorem shiftRight_eq (u e : ℕ) : u >>> e = 2 * u >>> (e + 1) + (u.testBit e).toNat := by
  rw [Nat.shiftRight_succ, Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow, Nat.div_add_mod]

variable [Zero K]

/-- The target of node `u` at height `h + 1`. The binary digits of `u` show the way down to it. -/
def targetAt (h u : ℕ) : {n : ℕ} → Targets K n → K
  | _, .leaf => 0
  | n + 1, .node a child => if h = n then a else targetAt h u (child (u.testBit (n - (h + 1))))

theorem targetAt_targetsBelow (g : ℕ → ℕ → K) (h u e : ℕ) :
    targetAt h u (targetsBelow g (h + 1 + e) (u >>> e)) = g h u := by
  induction e with
  | zero => simp [targetsBelow, targetAt]
  | succ e ih =>
    refine (ite_eq_right (show h ≠ h + 1 + e by omega)).trans (Eq.trans ?_ ih)
    rw [shiftRight_eq u e]
    simp

theorem targetsBelow_eq {g : ℕ → ℕ → K} {n v : ℕ} {s : Targets K n}
    (agree : ∀ h u e, h + 1 + e = n → u >>> e = v → g h u = targetAt h u s) : targetsBelow g n v = s := by
  induction s generalizing v with
  | leaf => rfl
  | @node n a child ih =>
    refine congrArg₂ _ ((agree n v 0 rfl rfl).trans (ite_eq_left rfl)) (funext fun side => ih side fun h u e height number => ?_)
    have := shiftRight_eq u e
    obtain ⟨parent, rfl⟩ : u >>> (e + 1) = v ∧ u.testBit e = side := by
      revert this number
      cases u.testBit e <;> cases side <;> simp <;> omega
    rw [agree h u (e + 1) (by omega) parent, targetAt, ite_eq_right (by omega), show n - (h + 1) = e by omega]

/-- The array of a target vector, with zeros where there is no node. -/
def targetArray (s : Targets K d) (h : Fin d) (u : Fin (2 ^ d)) : K :=
  if u.val >>> (d - (h + 1)) = 0 then targetAt h u s else 0

/-- An entry of such an array, or zero outside it. -/
def lookUp (A : Fin d → Fin (2 ^ d) → K) (h u : ℕ) : K := if lt : h < d ∧ u < 2 ^ d then A ⟨h, lt.1⟩ ⟨u, lt.2⟩ else 0

theorem targetsBelow_targetArray (s : Targets K d) : targetsBelow (lookUp (targetArray s)) d 0 = s := by
  refine targetsBelow_eq ?_
  rintro h u e rfl root
  have : u < 2 ^ e := by simpa [Nat.shiftRight_eq_div_pow] using root
  rw [lookUp, dite_eq_left ⟨by omega, this.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))⟩, targetArray,
    ite_eq_left (by simpa using root)]

instance [Scalar K] : Probe (Targets K d) := .comap targetArray

end

variable {Γ : Type} [Stored Γ] {p : Γ → Size} {β : Γ → Type} [∀ a, Probe (β a)] {d h u : Γ → ℕ}

theorem Accessible.block {x : ∀ a, Fin (2 ^ d a) → β a} (hx : Accessible x) (hd : Quick fun a => 2 ^ d a)
    (hh : Quick fun a => 2 ^ h a) (hu : Quick u) : Accessible fun a => block (x a) (h a) (u a) :=
  .lam hh (hx.weaken.app (((hu.mulNat hh).weaken.addNat Fast.var.finVal).modNat hd.weaken).finMk)

theorem Accessible.targetArray {s : ∀ a, Targets (p a).setup.Label (d a)} (hs : Accessible s) :
    Accessible fun a => targetArray (s a) := hs.same

namespace Known
variable (hp : Known p)
include hp

theorem lookUp {A : ∀ a, Fin (depth (p a).ℓ) → Fin (leaves (p a).ℓ) → (p a).setup.Label} (hA : Accessible A) (hh : Quick h)
    (hu : Quick u) : Quick fun a => lookUp (A a) (h a) (u a) :=
  .dite (.and (.ltNat hh hp.d.quick) (.ltNat hu hp.k.quick))
    (((hA.comp Fast.self.subtypeVal).app hh.restrict.finMk).app hu.restrict.finMk).quick hp.zero.restrict

theorem targetsBelow {g : ∀ a, ℕ → ℕ → (p a).setup.Label}
    (hg : Quick fun z : Σ z : Σ a, Fin (depth (p a).ℓ), Fin (leaves (p z.1).ℓ) => g z.1.1 z.1.2 z.2) :
    Accessible fun a => targetsBelow (g a) (depth (p a).ℓ) 0 := by
  have := hp.d.quick
  have array : Accessible fun a (h : Fin (depth (p a).ℓ)) (u : Fin (leaves (p a).ℓ)) =>
      if u.val >>> (depth (p a).ℓ - (h + 1)) = 0 then g a h u else 0 :=
    .lam hp.d.quick (.lam hp.weaken.k.quick (.scalar (.ite (by fast) hg hp.weaken.weaken.zero)))
  refine Accessible.same (x := fun a => targetArray (Time.targetsBelow (g a) (depth (p a).ℓ) 0))
    (array.congr fun a => funext₂ fun h u => ite_congr rfl (fun root => ?_) fun _ => rfl)
  have := targetAt_targetsBelow (g a) h u (depth (p a).ℓ - (h + 1))
  rwa [root, Nat.add_sub_cancel' h.2] at this

/-- Each target of a puzzle takes the maker polylogarithmic time. -/
theorem targetsOf {C : ∀ a, (p a).setup.Candidate (depth (p a).ℓ)} (hC : Accessible C) :
    Accessible fun a => (p a).setup.targetsOf (C a) := by
  refine (hp.targetsBelow ?_).congr fun a => (congrArg _ (block_root _).symm).trans (targetsOf_block ..)
  have hp' : Known fun z : Σ z : Σ a, Fin (depth (p a).ℓ), Fin (leaves (p z.1).ℓ) => p z.1.1 := hp.weaken.weaken
  have height : Quick fun z : Σ z : Σ a, Fin (depth (p a).ℓ), Fin (leaves (p z.1).ℓ) => z.1.2.val := by fast
  have width := (hp'.width height fun z => z.1.2.2.le).quick
  exact hp'.add (hp'.label height (fun z => z.1.2.2) (hC.weaken.weaken.block hp'.k.quick width (by fast)))
    (hp'.label height (fun z => z.1.2.2) (hC.weaken.weaken.block hp'.k.quick width (by fast)))

end Known
end QuantumMerkle.Time

import Vrf.Symmetric.Statement.Frame
import Vrf.Select.Statement.Select
import Vrf.Core.Statement.Reductions
/-! # A keyed permutation under a public key made by one call (designs/d-symmetric/proofs.md, section 4)

The value at the hashed input h is P(h + inn k) + out k. The public key is a seed s and a string r, and the call
P(c + inn k) at the hashed seed c fixes r. P is an ideal permutation beside random hashes on Z and any side world. -/
noncomputable section
namespace Vrf.Symmetric.Ideal
open Classical Common Vrf.Core Qrom Fintype Function
variable {Z G K : Type} {V : Z → Type} {RG : G → Type}

structure Mode (V : Z → Type) (RG : G → Type) (K : Type) where
  (X Key S R In : Type) [finX : Fintype X] [grpX : AddCommGroup X] [finK : Fintype Key] [grpK : AddCommGroup Key]
  [finS : Fintype S] [neS : Nonempty S] [finR : Fintype R] [neR : Nonempty R]
  (inn out : Key →+ X) (offset : Key → K)
  /-- The points for seeds and inputs, the block in an answer, and the mark of the points whose calls count. -/
  (seedAt : S → Z) (inputAt : S × R → In → Z) (block : (z : Z) → V z → X) (counts : Z → Bool)
  /-- The string r, and the output of P that gives a public key under each key. -/
  (commit : S → Key → Prog ((Z ⊕ G) ⊕ Bool × X) (Two (Two V RG) fun _ => X) R) (target : S × R → Prog (Z ⊕ G) (Two V RG) (Key → X))
attribute [instance] Mode.finX Mode.grpX Mode.finK Mode.grpK Mode.finS Mode.neS Mode.finR Mode.neR
namespace Mode
variable (M : Mode V RG K)
abbrev Call := (Z ⊕ G) ⊕ Bool × M.X
abbrev Ans : M.Call → Type := Two (Two V RG) fun _ => M.X
def hash (z : Z) : Prog (Z ⊕ G) (Two V RG) M.X := M.block z <$> call (R := Two V RG) (.inl z)
@[reducible] def keyed : Keyed M.Call M.Ans K where
  PK := M.S × M.R
  Key := M.Key
  In := M.In
  Val := M.X
  keygen := do let s ← sample (unif M.S); let k ← sample (unif M.Key); (fun r => ((s, r), k)) <$> M.commit s k
  value pk k x := do
    let h ← left (M.hash (M.inputAt pk x)); (· + M.out k) <$> call (R := M.Ans) (.inr (true, h + M.inn k))
  offset := M.offset
def world (ν : (z : Z) → PMF (V z)) (E : Env G RG) : Env M.Call M.Ans := beside (beside (.random ν) E) (idealPerm M.X)
/-- The points differ, count and give uniform blocks. On all tables the target is one to one in r, and commit inverts it. -/
structure Ok (ν : (z : Z) → PMF (V z)) : Prop where
  inn : Injective M.inn
  inputs : ∀ pk, Injective (M.inputAt pk) ∧ ∀ x, M.inputAt pk x ≠ M.seedAt pk.1
  seeds : ∀ s, M.counts (M.seedAt s) ∧ (ν _).map (M.block (M.seedAt s)) = unif M.X
  hashes : ∀ pk x, M.counts (M.inputAt pk x) ∧ (ν _).map (M.block (M.inputAt pk x)) = unif M.X
  plain : ∀ pk, NoDraw (M.target pk) ∧ Law.Calls (Sum.elim M.counts fun _ => false) (M.target pk) 0
  onto : ∀ g s k, Bijective fun r => Vole.val g (M.target (s, r)) k
  commits : ∀ g (P : Equiv.Perm M.X) s k r, Vole.val g (M.target (s, r)) k = P (Vole.val g (M.hash (M.seedAt s)) + M.inn k) →
    fixed (fun | .inl z => g z | .inr x => both P x) (M.commit s k) = .pure r
/-- The chance that more than m keys share a target, for a uniform public key. -/
def fat (ν : (z : Z) → PMF (V z)) (E : Env G RG) (m : ℕ) : ℝ := (beside (.random ν) E).Pr do
  let b ← sample (unif (M.S × M.R)) >>= M.target; pure (∃ x, m < {k | b k = x}.ncard)
section Marks
variable {M} {S : System M.Call M.Ans}
/-- Calls of P and tests; counted hashes and requests for values; requests; guesses. -/
def onP : M.Call ⊕ S.Ask → Bool | .inl (.inr _) | .inr (.peek _) => true | _ => false
def onH : M.Call ⊕ S.Ask → Bool | .inl (.inl (.inl z)) => M.counts z | .inr (.output _) => true | _ => false
def requests : M.Call ⊕ S.Ask → Bool | .inr (.output _) => true | _ => false
def guesses : M.Call ⊕ S.Ask → Bool | .inr (.act _) => true | _ => false
/-- At most q queries of P and tests in d layers with h classical ones, q', d' and u for hashes, and n requests. -/
structure Budget {α : Type} (B : S.Player α) (q d h q' d' u n : ℕ) : Prop where
  (perm : ∀ pk, Counted S.mark onP 1 q d h (B pk)) (hash : ∀ pk, Counted S.mark onH 1 q' d' u (B pk))
  ask : ∀ pk, Law.Calls requests (B pk) n
end Marks
/-- Two values meet off the range of out, more than μ inputs meet off the range of inn, or two inputs are equal. -/
def rare (μ n : ℕ) (W : ℝ) : ℝ :=
  n.choose 2 * (Nat.card M.out.range / card M.X) + W ^ (μ + 1) * (card M.Key / card M.X) ^ μ + W ^ 2 / card M.X
/-- No block carries more than a share ε of the keys, as an input or as an output. -/
def Load (μ m : ℕ) (ε : ℝ) : Prop := 1 ≤ μ ∧ (μ : ℝ) / card M.Key ≤ ε ∧ (Nat.card M.out.ker + m : ℝ) / card M.Key ≤ ε
def Guess (η : ℝ) : Prop := ∀ g, mass (unif M.Key) {k | M.offset k = g} ≤ η
end Mode
/-- The cost of n + 1 keyed calls, with layers and requests counted apart. At q = 0 it is max (2 ε) η h + 2 (n + 1) ε. -/
def split (q d h n : ℕ) (ε η : ℝ) : ℝ :=
  2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * (n + 1)) + max (2 * ε) η * h + 2 * (n + 1) * ε
def rounds (q d h n : ℕ) (ε η : ℝ) : ℝ := let W := work q (max d (n + 1)) h
  √(8 * W * ε) + √(W * (η - 2 * ε)) + 2 * (n + 1) * ε
/-- A claim on each mode. -/
def Each (C : ∀ {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K), ((z : Z) → PMF (V z)) → Env G RG →
    (μ m : ℕ) → (ε η : ℝ) → Prop) : Prop :=
  ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] (M : Mode V RG K) ν (E : Env G RG) μ m ε η,
    M.Ok ν → Whole E → M.Load μ m ε → M.Guess η → C M ν E μ m ε η
/-- **Listing,** with g early guesses at values and g' listed offsets. -/
def Listing : Prop := Each fun M ν E μ m ε η => ∀ (B : M.keyed.values.guessing.Player (List _)) q d h q' d' u n (g g' : ℕ),
  Mode.Budget B q d h q' d' u n → (∀ pk, Law.Calls Mode.guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) →
  M.keyed.listing (M.world ν E) B ≤
    split q d h n ε 0 + M.rare μ n (work q' d' (u + 2 : ℕ)) + M.fat ν E m + g / card M.X + g' * η
/-- **Telling,** from a uniform public key with uniform values. -/
def Telling : Prop := Each fun M ν E μ m ε η => ∀ (B : M.keyed.tested.Player Prop) q d h q' d' u n,
  Mode.Budget B q d h q' d' u n → M.keyed.telling (M.world ν E) (unif _) (unif _) B ≤
    min (split q d h n ε η) (rounds q d h n ε η) + M.rare μ n (work q' d' (u + 2 : ℕ)) + M.fat ν E m
end Vrf.Symmetric.Ideal

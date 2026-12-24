import Ledger.LazyOracleTerms
import Mathlib.Data.List.Sort
/-! Proof device: Leak off Bad, read as a normal form.
L lists the drawn nodes (shown or decoded while secret) with their words; ans lists answers of H. -/
namespace Hide
variable {τ : Type} [DecidableEq τ]
def Tm.IsW : Tm τ → Prop | .w _ => True | _ => False
/-- x and y are one node -/
def Same (n : Tm τ → Tm τ) : Tm τ → Tm τ → Prop
  | .atom i, .atom j => i = j
  | .h t a, .h t' a' => t = t' ∧ a.map n = a'.map n
  | _, _ => False
def Opened (n : Tm τ → Tm τ) : Tm τ → Prop | .h _ a => ∀ x ∈ a, (n x).IsW | _ => False
structure Fix (ω : K τ Nat → Nat) (L : List (Tm τ × Nat)) (ans : List Nat) (n : Tm τ → Tm τ) : Prop where
  w : ∀ v, n (.w v) = .w v
  hit : ∀ e ∈ L, ∀ x, Same n x e.1 → n x = .w e.2
  atom : ∀ i, (∀ e ∈ L, ¬ Same n (.atom i) e.1) → n (.atom i) = .atom i
  opn : ∀ t a (vs : List Nat), (∀ e ∈ L, ¬ Same n (.h t a) e.1) → a.map n = vs.map .w →
    n (.h t a) = .w (ω (.call t vs))
  sec : ∀ t a, (∀ e ∈ L, ¬ Same n (.h t a) e.1) → ¬ Opened n (.h t a) → n (.h t a) = .h t (a.map n)
  nodup : (0 :: L.map (·.2)).Nodup
  ans : ∀ e ∈ L, e.2 ∈ ans → Opened n e.1
open Classical in
/-- u bounds the probability of output b without Bad; n changes only at a draw -/
def UB (N : Nat) (ω : K τ Nat → Nat) (b : Bool) :
    Play τ → List (Tm τ × Nat) → List Nat → (Tm τ → Tm τ) → ℚ → Prop
  | .ret a, _, _, _, u => (if a = b then 1 else 0) ≤ u
  | .ask t a k, L, ans, n, u => 0 ≤ u ∧ ∀ v, Fix ω L (v :: ans) n → n (.h t (a.map .w)) = .w v →
      UB N ω b (k v) L (v :: ans) n u
  | .test x y k, L, ans, n, u => UB N ω b (k (decide (n x = n y))) L ans n u
  | .shw x k, L, ans, n, u | .dec x k, L, ans, n, u =>
      (∀ v, n x = .w v → UB N ω b (k v) L ans n u) ∧ (¬ (n x).IsW → ∃ f : Nat → ℚ, avg N f ≤ u ∧
        ∀ v < N, 0 ≤ f v ∧ ∀ n', Fix ω ((x, v) :: L) ans n' → UB N ω b (k v) ((x, v) :: L) ans n' (f v))

/-- The common game of the paired moves: it reads the hidden orders only through place and kinds.
plan n m: a paired plan of n actions, of which the first m s are spends on side s. -/
inductive Tr | ret (b : Bool) | coin (k : Nat → Tr) | plan (n : Nat) (m : Bool → Nat) (k : Tr)
  | place (p : Nat) (i : Bool → Nat) (k : Nat → Tr) | kinds (p m : Nat) (k : List Bool → Tr)
/-- the numbers of the actions, in the order of the coins c -/
def perm (c : List Nat) : List Nat :=
  (List.range c.length).insertionSort fun i j => c.getD i 0 ≤ c.getD j 0
/-- n uniform words; a tie ends the game with no output -/
def draws (N : Nat) : Nat → List Nat → (List Nat → ℚ) → ℚ
  | 0, c, f => f c
  | n + 1, c, f => avg N fun v => if v ∈ c then 0 else draws N n (c ++ [v]) f
def Tr.ev (N : Nat) (s b : Bool) : Tr → List (List Nat) → ℚ
  | .ret a, _ => if a = b then 1 else 0
  | .coin k, π => avg N fun v => (k v).ev N s b π
  | .plan n _ k, π => draws N n [] fun c => k.ev N s b (π ++ [c])
  | .place p i k, π => (k ((perm (π.getD p [])).idxOf (i s))).ev N s b π
  | .kinds p m k, π => (k ((perm (π.getD p [])).map (· < m))).ev N s b π
/-- sh: shapes of the plans so far; o: the outputs placed so far -/
def Tr.WF : Tr → List (Nat × (Bool → Nat)) → List (Nat × (Bool → Nat)) → Prop
  | .ret _, _, _ => True
  | .coin k, sh, o => ∀ v, (k v).WF sh o
  | .plan n m k, sh, o => k.WF (sh ++ [(n, m)]) o
  | .place p i k, sh, o => (∃ x, sh[p]? = some x ∧ ∀ s, x.2 s ≤ i s ∧ i s < x.1) ∧
      (∀ y ∈ o, y.1 = p → (y.2 false = i false ↔ y.2 true = i true)) ∧ ∀ v, (k v).WF sh ((p, i) :: o)
  | .kinds p m k, sh, o => (∃ x, sh[p]? = some x ∧ ∀ s, x.2 s = m) ∧ ∀ v, (k v).WF sh o
end Hide

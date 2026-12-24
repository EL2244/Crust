import VrfRust.TableVrf.Funs
import Rust.Std.Bytes
import Vrf.Hash.Lottery.Statement.Model
/-! # The crate's values as the model's, and what its hash calls compute

The crate holds nodes as big-endian words, and sixteen nodes as words in lanes. One function g on byte strings stands for the
hash. Each model reads it through the map from its points to bytes. -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash
open Common (Bytes)
abbrev Words (n : Usize) := Array U32 n
abbrev Wide (n : Usize) := Array node.Lanes n
/-- Words as bytes. -/
def spell (l : List U32) : Bytes := l.flatMap fun w => be 4 w.val
def full (a : Words 8#usize) : Node := fix 32 (spell a.val)
def half (a : Words 4#usize) : Half := fix 16 (spell a.val)
def index (w : U32) : Fin (2 ^ 32) := ix w.val
/-- The words in lane i. -/
def lane {n : Usize} (a : Wide n) (i : ℕ) : Words n := .from (a.val.map (·.val[i]!)) (by simp)

variable (g : Bytes → Node)
def onTable : Point Table.Key Half Bytes → Node := fun p => g p.bytes
def onChains : Point Node Node Bytes → Node := fun p => g p.bytes
def onDraws : Point Node Node Lottery.Draw → Node := fun p => g (Lottery.bytes p)
/-- The draw of position (c, j), with the secret x, for a gap or a value. -/
def draw (root account : Words 8#usize) (c j : U32) (x : Words 8#usize) (value : Bool) (e : U32) (b : Words 8#usize) : Node :=
  onDraws g (.output (full root) (index c) (index j) (full x) ⟨full account, value, index e, full b⟩)

/-- Each call of hash.rs returns, with the value of g at its point. A call on lanes does so in each lane. The state that draws
returns is known only by the draws that are read from it. -/
structure Computes (X : Ext) : Prop where
  salt : ∀ s, X.hash_salt s ⦃ y => half y = cut 16 (onChains g (.salt (full s))) ⦄
  chainEnd : ∀ s c, X.hash_chain_end s c ⦃ y => full y = onChains g (.secret (full s) (index c)) ⦄
  chainEnds : ∀ s c, X.hash_chain_end_lanes s c ⦃ y =>
    ∀ i < 16, full (lane y i) = onChains g (.secret (full s) (index c.val[i]!)) ⦄
  secret : ∀ s c, X.hash_table_secret s c ⦃ y => half y = cut 16 (onChains g (.secret (full s) (index c))) ⦄
  secrets : ∀ s c, X.hash_table_secret_lanes s c ⦃ y =>
    ∀ i < 16, half (lane y i) = cut 16 (onChains g (.secret (full s) (index c.val[i]!))) ⦄
  step : ∀ x, X.hash_step x ⦃ y => full y = onChains g (.step (full x)) ⦄
  steps : ∀ x, X.hash_step_lanes x ⦃ y => ∀ i < 16, full (lane y i) = onChains g (.step (full (lane x i))) ⦄
  leaf : ∀ t c x, X.hash_leaf t c x ⦃ y => full y = onChains g (.leaf (half t) (index c) (half x)) ⦄
  leaves : ∀ t c x, X.hash_leaf_lanes t c x ⦃ y =>
    ∀ i < 16, full (lane y i) = onChains g (.leaf (half t) (index c.val[i]!) (half (lane x i))) ⦄
  parent : ∀ l r, X.hash_parent l r ⦃ y => full y = onChains g (.parent (full l) (full r)) ⦄
  parents : ∀ l r, X.hash_parent_lanes l r ⦃ y =>
    ∀ i < 16, full (lane y i) = onChains g (.parent (full (lane l i)) (full (lane r i))) ⦄
  tableOutput : ∀ t r c x m, X.hash_table_output t r c x m ⦃ y =>
    full y = onTable g (.output (Fin.append (half t) (full r)) (index c) (ix 1) (half x) (bytes m.val)) ⦄
  chainOutput : ∀ r c j x m, X.hash_chain_output r c j x m ⦃ y =>
    full y = onChains g (.output (full r) (index c) (index j) (full x) (bytes m.val)) ⦄
  draws : ∀ r a c j x, X.hash_draws r a c j x ⦃ d => ∀ e b,
    X.hash_gap_draw d e b ⦃ y => full y = draw g r a c j x false e b ⦄ ∧
    X.hash_value_draw d e b ⦃ y => full y = draw g r a c j x true e b ⦄ ⦄
  wideDraws : ∀ r a c j x, X.hash_draws_lanes r a c j x ⦃ d => ∀ e b, X.hash_gap_draw_lanes d e b ⦃ y =>
    ∀ i < 16, full (lane y i) = draw g r a c j.val[i]! (lane x i) false e.val[i]! (lane b i) ⦄ ⦄

/-- Runs a call that may refuse, and goes on if it does not. -/
def given {T E U : Type} (c : Result (core.result.Result T E)) (k : T → Result (Option U)) : Result (Option U) :=
  c >>= fun | .Ok x => k x | .Err _ => ok none
/-- A parser accepts the strings of n bytes and no other, and what it accepts meets P. -/
def Parses {T : Type} (c : Result (core.result.Result T error.Error)) (b : Slice U8) (n : ℕ) (P : T → Prop) : Prop :=
  c ⦃ r => match r with
    | .Ok x => b.val.length = n ∧ P x
    | .Err e => b.val.length ≠ n ∧ ∃ u v, e = .Length u v ∧ u.val = n ∧ v.val = b.val.length ⦄
end VrfRefine.TableVrf

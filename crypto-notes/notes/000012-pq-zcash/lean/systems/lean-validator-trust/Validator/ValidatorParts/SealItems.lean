import Validator.ValidatorParts.Proto
import Validator.ValidatorParts.Stmt
/-! The first step of a seal: items, byte trees, sid. -/
namespace ByteValidator
/-- All that a seal's verifier may read of a group: its statement (br, pre, deps cut), its coins, the approval's coins. -/
structure Item where
  st : Stmt
  (co ac : Str)
  deriving Inhabited
def Stmt.cut (x : Stmt) : Stmt := {x with br := 0, pre := [], deps := []}
def Item.pair (i : Item) : Bool := i.st.g < i.st.R
/-- nco is the length of a group's coins. -/
def Item.Ok (nco : Nat) (i : Item) : Prop := i.st.Fits ∧ (i.st.step < 2 ∧ i.st.pre = [] ∧ i.st.deps = [] ∧ i.st.br = 0) ∧ i.co.length = nco ∧
  i.st.as.length = (if i.pair then 180 else 0) ∧ i.ac.length = (if i.pair then 1454 else 0)
instance (n) (i : Item) : Decidable (i.Ok n) := by unfold Item.Ok; infer_instance
/-- The tables of a list, in order of first use. -/
def tabsOf (l : List Item) : List (List Str) := (l.map (·.st.recs)).eraseDups
def n0 (l : List Item) : Nat := l.countP (·.st.step = 0)
/-- nco by step; step 0 comes first. -/
def ListOk (nco : Nat → Nat) (l : List Item) : Prop := (∀ i ∈ l, i.Ok (nco i.st.step)) ∧
  (l.length ≤ 8192 ∧ l.map (·.st.step) = .replicate (n0 l) 0 ++ .replicate (l.length - n0 l) 1) ∧ let t := tabsOf l; t.length ≤ 8 ∧
  ∀ rs ∈ t, rs.flatten.length < 2 ^ 32 ∧ ∀ r ∈ rs, r.length = 136 + 64 * ntops r
instance (n l) : Decidable (ListOk n l) := by unfold ListOk; infer_instance
/-- Nested calls of G' on three words of 32 bytes. -/
inductive Tm where
  | raw (s : Str)
  | call (kind ht j ix : Nat) (a b c : Tm)
namespace Tm
def eval (g : Log) : Tm → Option Str
  | raw s => some (SealLevels.fit 32 s)
  | call k h j i a b c => (a.eval g).bind fun x => (b.eval g).bind fun y => (c.eval g).bind fun z => SealLevels.dig g (SealLevels.gp k h j 0 i x (y ++ z))
def nil : Tm := raw []
def leaves (k : Nat) : Nat → List Tm → List Tm
  | _, [] => []
  | i, [a] => [call k 0 0 i a nil nil]
  | i, [a, b] => [call k 0 0 i a b nil]
  | i, a :: b :: c :: l => call k 0 0 i a b c :: leaves k (i + 1) l
def up (k ht : Nat) : Nat → List Tm → List Tm
  | _, [] => []
  | i, [a] => [call k ht 0 i nil a nil]
  | i, a :: b :: l => call k ht 0 i nil a b :: up k ht (i + 1) l
def top (k : Nat) : Nat → Nat → List Tm → Tm
  | _, _, [] => call k 0 0 0 nil nil nil
  | _, _, [a] => a
  | 0, _, _ => nil
  | f + 1, ht, l => top k f (ht + 1) (up k ht 0 l)
def tree (k : Nat) (l : List Tm) : Tm := let x := leaves k 0 l; top k x.length 1 x
def chunks : Nat → Str → List Tm
  | 0, _ => []
  | n + 1, s => raw (s.take 32) :: chunks n (s.drop 32)
def bytes (k : Nat) (s : Str) : Tm := tree k (chunks ((s.length + 31) / 32) s)
def item (aty : Str) (t : List (List Str)) (i : Item) : Tm := call 102 0 (!i.pair).toNat 0 (bytes 38 (i.st.head ++ i.st.stub ++ i.co))
  (if i.pair then bytes 70 (aty ++ i.st.m ++ le 4 i.st.g ++ i.st.as ++ i.ac) else nil) (raw (le 8 (t.idxOf i.st.recs)))
def shape (e : Nat) (l : List Item) (t : List (List Str)) : Str :=
  let p := (l.take (n0 l)).countP (·.pair); let q := (l.drop (n0 l)).countP (·.pair)
  le 2 p ++ (le 2 (n0 l - p) ++ (zero 124 ++ (le 2 q ++ (le 2 (l.length - n0 l - q) ++ (zero 380 ++ le 4 1 ++ le 8 e ++
    (le 4 t.length ++ zf 32 (t.flatMap fun rs => le 4 rs.flatten.length)))))))
/-- sid of the list l at entry number e. -/
def sid (fd aty : Str) (e : Nat) (l : List Item) : Tm := let t := tabsOf l
  call 0 0 0 0 (call 16 0 0 0 (raw fd) (bytes 118 (shape e l t))
      (tree 182 (t.map (fun rs => bytes 86 (zero 32 ++ rs.flatten)) ++ List.replicate (8 - t.length) nil)))
    (tree 6 (l.map (item aty t))) (bytes 166 (zero 33))
end Tm
end ByteValidator

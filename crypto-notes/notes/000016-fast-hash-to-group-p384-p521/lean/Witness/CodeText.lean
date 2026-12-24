import Spec.Program
import Witness.Vectors

/-! # A meaning of the text that the kernel can run

The open routines compute on numbers. The runs are in Vectors/Text.lean. -/
namespace HashToGroup.Code.Text
open Standards Sp800186 Isa NistP.Word Isa.Word Vectors
open NistP.Shell (val sub word)

variable (B : Build) (p : ℕ) [NeZero p]

def limbs (r : ℕ) (v : ℕ) : List W := (List.range B.n).map fun i => .ofNat 64 (v / 2 ^ (r * i) % 2 ^ r)

def library : List (String × (List W → List W)) :=
  let (n, out) := (B.n, fun v : GF p => limbs B B.radix v.val)
  let fe := fun x o => GF.ofNat p (val B.radix (sub x o n))
  [("fe_mul", fun x => out (fe x 0 * fe x n)), ("fe_sqr", fun x => out (fe x 0 ^ 2)),
   ("fe_add", fun x => out (fe x 0 + fe x n)), ("fe_sub", fun x => out (fe x 0 - fe x n)),
   ("fe_is_zero", fun x => [mask (fe x 0 = 0)]),
   ("fe_tighten", fun x => out (fe x 0)), ("fe_to_words", fun x => limbs B 64 (fe x 0).val),
   ("fe_from_words", fun x => out (.ofNat p (val 64 x % 2 ^ Sec1.clog2 p))),
   ("words_from_bytes", fun x => limbs B 64 (val 8 x.reverse)),
   ("words_to_bytes", fun x => (string (B.L, val 64 (sub x 0 n))).map fun b => b.setWidth 64 &&& word x n)]

def own : List (String × (List W → List W)) :=
  let (n, m, out) := (B.n, B.pair, fun v : GF p => limbs B B.radix v.val)
  let fe := fun x o => GF.ofNat p (val B.radix (sub x o n))
  let num := fun x o => GF.ofNat p (val 64 (sub x o n))
  [("is_square", fun x => [mask (IS_SQUARE (num x 0))]),
   ("is_square2", fun x => [mask (IS_SQUARE (num x 0)), mask (IS_SQUARE (num x n))]),
   ("invert_is_square", fun x => limbs B 64 (num x 0)⁻¹.val ++ [mask (IS_SQUARE (num x 0))]),
   ("run_sqr", fun x => out (fe x 0 ^ 2 ^ (word x n).toNat)),
   ("pair_load", id), ("pair_store", id),
   ("pair_mul", fun x => out (fe x 0 * fe x m) ++ out (fe x n * fe x (m + n))),
   ("pair_run_sqr", fun x => out (fe x 0 ^ 2 ^ (word x m).toNat) ++ out (fe x n ^ 2 ^ (word x m).toNat))]

def routines (i : ℕ) : List W → List W :=
  let named := (library B p).map (fun e => (s!"fastp{B.curve}_{e.1}_{B.suffix}", e.2)) ++
    (own B p).map fun e => (s!"p{B.curve}_{e.1}", e.2)
  ((B.names[i]?).bind (named.lookup ·)).getD id

def meaning : Calls := close ⟨routines B p, fun _ _ => True⟩ 0 B.code

/-! ## The same meaning with the nodes in a function, which the kernel evaluates in less memory than an array -/

def nodes (fn : ℕ → List W → List W) : List Stmt → ℕ → (ℕ → W) → ℕ → W
  | [], _, σ => σ
  | .app f args k :: r, n, σ =>
    let y := fn f (args.map (·.eval σ))
    nodes fn r (n + k) fun i => if i < n then σ i else if i < n + k then y.getD (i - n) 0 else 0
  | .assert _ :: r, n, σ => nodes fn r n σ
  | .op o a b c :: r, n, σ => nodes fn r (n + 1) fun i => if i = n then o.eval (a.eval σ) (b.eval σ) (c.eval σ) else σ i
  | .cat l :: r, n, σ => nodes fn r (n + 1) fun i => if i = n then catEval σ l else σ i
  | .sel x l :: r, n, σ => nodes fn r (n + 1) fun i => if i = n then (l.getD (x.eval σ).toNat (.c 0)).eval σ else σ i

def eval (fn : ℕ → List W → List W) (f : Fn) (x : List W) : List W :=
  f.outs.map (·.eval (nodes fn f.body f.nIn fun i => if i < f.nIn then x.getD i 0 else 0))

def link (fn : ℕ → List W → List W) : ℕ → Table → ℕ → List W → List W
  | _, [] => fn
  | k, none :: r => link fn (k + 1) r
  | k, some f :: r => link (fun i x => if i = k then eval fn f x else fn i x) (k + 1) r

theorem nodes_eq (fn) : ∀ (l : List Stmt) (v : Array W),
    nodes fn l v.size (v.getD · 0) = ((l.foldl (Stmt.exec fn) v).getD · 0)
  | [], _ => rfl
  | s :: r, v => by
    rw [List.foldl_cons, ← nodes_eq fn r, Stmt.exec_size]
    cases s <;> simp only [nodes, Stmt.width, Stmt.exec, Nat.add_zero] <;> congr 1 <;> funext i <;>
      simp only [Array.getD_eq_getD_getElem?, append_list, Array.getElem?_push, Array.getElem?_append] <;> split <;> simp_all
    split
    · rw [List.getElem?_range (by omega)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem eval_eq (F : Calls) (f : Fn) (x : List W) : f.eval F x = eval F.fn f x := by
  rw [Fn.eval, eval, Fn.nodes, ← nodes_eq]
  simp only [List.size_toArray, List.length_map, List.length_range]
  refine congrArg (fun σ => f.outs.map (·.eval (nodes F.fn f.body f.nIn σ))) (funext fun i => ?_)
  split <;> simp_all

theorem link_eq : ∀ (t : Table) (F : Calls) (k : ℕ), (close F k t).fn = link F.fn k t
  | [], _, _ => rfl
  | none :: r, F, k => link_eq r F (k + 1)
  | some f :: r, F, k => by simp only [close, link, link_eq r, eval_eq]

theorem quick : meaning B p = ⟨link (routines B p) 0 B.code, (meaning B p).pre⟩ := congrArg (Calls.mk · _) (link_eq ..)

/-! ## Vectors -/

variable (F : Calls)

/-- The entry f gives x and y, or the point that is compressed to `out`. -/
def gives (f : String) (X out : ℕ × ℕ) : Bool := B.run F f (string X) = words (string out)
def compresses (f : String) (X out : ℕ × ℕ) : Bool :=
  let y := B.run F f (string X)
  y.length = 2 * B.L ∧ (2 + (word y (2 * B.L - 1) &&& 1)) :: y.take B.L = words (string out)

end HashToGroup.Code.Text

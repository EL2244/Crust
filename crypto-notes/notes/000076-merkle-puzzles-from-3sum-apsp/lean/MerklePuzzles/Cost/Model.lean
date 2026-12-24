import MerklePuzzles.Cost.Growth

/-!
# What the proof needs from a model of computation

The paper describes its reductions as *procedures*, so as to treat circuits and programs together. Here the same purpose
is served by a short list of operations on arrays. A *model* is a notion of cost that is closed under these operations.
The protocol and the reductions are built from them once, in an arbitrary model, and the folder `Models` shows that
circuits and word-RAM programs are models.

Only `join` moves data to places that depend on the data. A program does it with its memory, and a circuit by sorting
(Fact 8.5).
-/

namespace MerklePuzzles

/-- An array of numbers. It is padded with zeros. -/
abbrev Words : Type := ℕ → ℕ

namespace Words

/-- The first `m` entries. -/
def take (m : ℕ) (x : Words) : Words := fun i => if i < m then x i else 0

/-- The array with one entry. -/
def single (v : ℕ) : Words := fun i => if i = 0 then v else 0

/-- For each query, the total value of the records that have it as their key. There are `m` records and `m` queries. -/
def join (m : ℕ) (key value query : Words) : Words :=
  take m fun i => ∑ k ∈ Finset.range m, if key k = query i then value k else 0

/-- Apply `F` to each of `m` arrays, which are interleaved in `x`. -/
def batch (m : ℕ) (F : Words → Words) (x : Words) : Words :=
  fun k => if m = 0 then 0 else F (fun l => x (l * m + k % m)) (k / m)

end Words

/-- Arithmetic on natural numbers. -/
inductive Op
  | add | sub | mul | div

def Op.eval : Op → ℕ → ℕ → ℕ
  | add, a, b => a + b
  | sub, a, b => a - b
  | mul, a, b => a * b
  | div, a, b => a / b

/-- A map on arrays for each length `N`. -/
abbrev Routine : Type := ℕ → Words → Words

open Words

/-- A model of computation. -/
class Model [Scale] where
  /-- `Runs a F`: the routine reads and writes only the first `n ^ (a + o(1))` entries, and has the cost
  `n ^ (a + o(1))` whenever these entries have `O(log n)` bits. -/
  Runs : ℝ → Routine → Prop
  mono {a b F} : Runs a F → a ≤ b → Runs b F
  comp {a F G} : Runs a F → Runs a G → Runs a fun N x => G N (F N x)
  const (c : ℕ) : Runs 0 fun _ _ => single c
  length : Runs 0 fun N _ => single N
  scale : Runs 0 fun N _ => single (scale N)
  logScale : Runs 0 fun N _ => single (logScale N)
  zip (op : Op) {a F G} : Runs a F → Runs a G → Runs a fun N x i => op.eval (F N x i) (G N x i)
  -- In the remaining operations, `m` is a number that the model can compute from `N`.
  copy {a} {m : ℕ → ℕ} : Runs 0 (fun N _ => single (m N)) → Grows m a → Runs a fun N x => take (m N) x
  indices {a} {m : ℕ → ℕ} : Runs 0 (fun N _ => single (m N)) → Grows m a → Runs a fun N _ => take (m N) id
  join {a K V Q} {m : ℕ → ℕ} : Runs 0 (fun N _ => single (m N)) → Grows m a → Runs a K → Runs a V → Runs a Q →
    Runs a fun N x => Words.join (m N) (K N x) (V N x) (Q N x)
  batch {a b F} {m : ℕ → ℕ} : Runs 0 (fun N _ => single (m N)) → Grows m a → Runs b F →
    Runs (a + b) fun N => Words.batch (m N) (F N)
  /-- A loop of `n ^ o(1)` rounds, whose numbers stay short. -/
  iterate {a F G} {m B : ℕ → ℕ} : Runs 0 (fun N _ => single (m N)) → Grows m 0 → Runs a F → Runs a G →
    Poly B → (∀ N x i, G N x i ≤ max (x i) (B N)) → Runs a fun N x => (G N)^[m N] (F N x)

export Model (Runs)

/-- Having the cost in each of two models is again a model. -/
abbrev Model.both [Scale] (A B : Model) : Model where
  Runs a F := A.Runs a F ∧ B.Runs a F
  mono h le := ⟨A.mono h.1 le, B.mono h.2 le⟩
  comp f g := ⟨A.comp f.1 g.1, B.comp f.2 g.2⟩
  const c := ⟨A.const c, B.const c⟩
  length := ⟨A.length, B.length⟩
  scale := ⟨A.scale, B.scale⟩
  logScale := ⟨A.logScale, B.logScale⟩
  zip op _ _ _ f g := ⟨A.zip op f.1 g.1, B.zip op f.2 g.2⟩
  copy m h := ⟨A.copy m.1 h, B.copy m.2 h⟩
  indices m h := ⟨A.indices m.1 h, B.indices m.2 h⟩
  join m h k v q := ⟨A.join m.1 h k.1 v.1 q.1, B.join m.2 h k.2 v.2 q.2⟩
  batch m h f := ⟨A.batch m.1 h f.1, B.batch m.2 h f.2⟩
  iterate m h f g poly le := ⟨A.iterate m.1 h f.1 g.1 poly le, B.iterate m.2 h f.2 g.2 poly le⟩

end MerklePuzzles

import MerklePuzzles.Cost.Model

/-!
# Arrays that are computed on demand

Most steps of the reduction produce a large array of which each entry is easy to find from a few entries of the input.
Such a routine is called *lazy*. A circuit cannot look up one entry cheaply, but it can look up many at once, so
laziness is defined by batches: a lazy routine turns an array that answers batches of queries into another such array.
-/

namespace MerklePuzzles
open Words

/-- Two arrays in one, at the even and the odd places. -/
def Words.interleave (x y : Words) : Words := fun k => if k % 2 = 0 then x (k / 2) else y (k / 2)

variable [Scale] [Model] {a b : ℝ} {m m' p : ℕ → ℕ} {F G H : Routine}

theorem Model.Runs.of_eq (h : Runs a F) (eq : ∀ N x i, F N x i = G N x i) : Runs a G := by
  rwa [show F = G from funext fun N => funext fun x => funext (eq N x)] at h

theorem Model.Runs.op (op : Op) (h : Runs 0 fun N _ => single (m N)) (h' : Runs 0 fun N _ => single (m' N)) :
    Runs 0 fun N _ => single (op.eval (m N) (m' N)) :=
  (Model.zip op h h').of_eq fun N x i => by by_cases i = 0 <;> cases op <;> simp [single, Op.eval, *]

/-- The model can compute `m`, and can afford an array of this length. -/
structure Width (m : ℕ → ℕ) (a : ℝ) : Prop where
  runs : Runs 0 fun N _ => single (m N)
  grows : Grows m a

theorem Width.mono (w : Width m a) (le : a ≤ b) : Width m b := ⟨w.runs, w.grows.mono le⟩

theorem Width.const (c : ℕ) : Width (fun _ => c) 0 := ⟨Model.const c, .const c⟩

theorem Width.add (w : Width m a) (w' : Width m' a) : Width (fun N => m N + m' N) a :=
  ⟨w.runs.op .add w'.runs, (Grows.add (hf := w.grows) (hg := w'.grows)).mono (max_self a).le⟩

theorem Width.mul (w : Width m a) (w' : Width m' b) : Width (fun N => m N * m' N) (a + b) :=
  ⟨w.runs.op .mul w'.runs, Grows.mul (hf := w.grows) (hg := w'.grows)⟩

/-- The first `m` entries of `F` are computed at the cost `n ^ (a + o(1))`. -/
structure Known (a : ℝ) (m : ℕ → ℕ) (F : Routine) : Prop where
  width : Width m a
  runs : Runs a fun N x => take (m N) (F N x)

theorem Width.index (w : Width m a) : Known a m fun _ _ i => i := ⟨w, Model.indices w.runs w.grows⟩

theorem Width.input (w : Width m a) : Known a m fun _ x => x := ⟨w, Model.copy w.runs w.grows⟩

theorem Width.known (w : Width m a) (h : Runs a F) : Known a m F := ⟨w, Model.comp h w.input.runs⟩

namespace Known

theorem of_eq (h : Known a m F) (eq : ∀ N x i, i < m N → F N x i = G N x i) : Known a m G :=
  ⟨h.width, h.runs.of_eq fun N x i => by by_cases lt : i < m N <;> simp [take, lt, eq]⟩

theorem op (op : Op) (hF : Known a m F) (hG : Known a m G) : Known a m fun N x i => op.eval (F N x i) (G N x i) :=
  (hF.width.known (Model.zip op hF.runs hG.runs)).of_eq fun N x i lt => by simp [take, lt]

/-- A lookup is a join in which the keys are the positions. -/
theorem lookup (hF : Known a m' F) (hG : Known a m G) : Known a m fun N x i => take (m' N) (F N x) (G N x i) := by
  have w := hG.width.add hF.width
  refine (hG.width.known (Model.join w.runs w.grows w.index.runs hF.runs hG.runs)).of_eq fun N x i lt => ?_
  have lt' : i < m N + m' N := by omega
  simp only [Words.join, take, lt, lt', ite_true]
  rw [Finset.sum_eq_single (G N x i)]
  · split_ifs <;> first | rfl | omega
  · intro k hk ne
    simp [Finset.mem_range.1 hk, ne]
  · intro out
    have : ¬ G N x i < m' N := by rw [Finset.mem_range] at out; omega
    simp [this]

theorem param (w : Width m a) (h : Runs 0 fun N _ => single (p N)) : Known a m fun N _ _ => p N :=
  ((((Width.const 1).mono w.grows.nonneg).known (Model.mono h w.grows.nonneg)).lookup
    (w.index.op .sub w.index)).of_eq fun N x i _ => by simp [take, single, Op.eval]

theorem op_const (o : Op) (hF : Known a m F) (c : ℕ) : Known a m fun N x i => o.eval (F N x i) c :=
  hF.op o (param hF.width (Model.const c))

theorem mod (hF : Known a m F) (hG : Known a m G) : Known a m fun N x i => F N x i % G N x i :=
  (hF.op .sub (hG.op .mul (hF.op .div hG))).of_eq fun _ _ _ _ => (Nat.mod_def ..).symm

theorem branch (hF : Known a m F) (hG : Known a m G) (hH : Known a m H) :
    Known a m fun N x i => if F N x i = 0 then G N x i else H N x i := by
  have one := param hF.width (Model.const 1)
  have zero := one.op .sub hF
  refine ((zero.op .mul hG).op .add ((one.op .sub zero).op .mul hH)).of_eq fun N x i _ => ?_
  rcases F N x i with _ | k <;> simp [Op.eval]

end Known

/-- Any affordable batch of queries to the arrays `g N x 0`, `g N x 1`, … can be answered. -/
def Accessible (a : ℝ) (g : ℕ → Words → ℕ → Words) : Prop :=
  ∀ ⦃m U V⦄, Known a m U → Known a m V → Known a m fun N x i => g N x (U N x i) (V N x i)

/-- The routine preserves accessibility. In effect, each entry of its output costs `n ^ o(1)`. -/
structure Lazy (F : Routine) : Prop where
  apply {a g} : Accessible a g → Accessible a fun N x i => F N (g N x i)

namespace Lazy

theorem id : Lazy fun _ x => x := ⟨fun h => h⟩

theorem comp (hF : Lazy F) (hG : Lazy G) : Lazy fun N x => F N (G N x) := ⟨fun h => hF.apply (hG.apply h)⟩

theorem index : Lazy fun _ _ k => k := ⟨fun _ _ _ _ _ v => v⟩

theorem param (h : Runs 0 fun N _ => single (p N)) : Lazy fun N _ _ => p N := ⟨fun _ _ _ _ u _ => .param u.width h⟩

theorem const (c : ℕ) : Lazy fun _ _ _ => c := param (Model.const c)

theorem op (op : Op) (hF : Lazy F) (hG : Lazy G) : Lazy fun N x k => op.eval (F N x k) (G N x k) :=
  ⟨fun h _ _ _ u v => (hF.apply h u v).op op (hG.apply h u v)⟩

theorem branch (hF : Lazy F) (hG : Lazy G) (hH : Lazy H) :
    Lazy fun N x k => if F N x k = 0 then G N x k else H N x k :=
  ⟨fun h _ _ _ u v => (hF.apply h u v).branch (hG.apply h u v) (hH.apply h u v)⟩

theorem read (hF : Lazy F) (hG : Lazy G) : Lazy fun N x k => F N x (G N x k) :=
  ⟨fun h _ _ _ u v => hF.apply h u (hG.apply h u v)⟩

theorem interleave (hF : Lazy F) (hG : Lazy G) : Lazy fun N x => interleave (F N x) (G N x) :=
  have half := index.op .div (const 2)
  branch (F := fun _ _ k => k % 2) ⟨fun _ _ _ _ _ v => v.mod (.param v.width (Model.const 2))⟩
    (hF.read half) (hG.read half)

/-- The position of an entry can be passed as a part of the input. -/
theorem tabulate (hF : Lazy F) : Lazy fun N x k => F N (Words.interleave x (single k)) 0 := by
  refine ⟨fun {a g} h m U V u v => ?_⟩
  have inputs : Accessible a fun N x i =>
      Words.interleave (g N x (take (m N) (U N x) i)) (single (take (m N) (V N x) i)) := fun _ _ _ u' v' =>
    have half := v'.op_const .div 2
    (v'.mod (.param v'.width (Model.const 2))).branch (h (u.lookup u') half)
      (half.branch (v.lookup u') (.param v'.width (Model.const 0)))
  exact (hF.apply inputs u.width.index (.param u.width (Model.const 0))).of_eq fun N x i lt => by simp [take, lt]

/-- A lazy routine costs no more than the lengths of its input and output. -/
theorem known (hF : Lazy F) (w : Width m a) (w' : Width m' a) : Known a m' fun N x => F N (take (m N) x) :=
  hF.apply (g := fun N x _ => take (m N) x) (fun _ _ _ _ v => w.input.lookup v) w'.index w'.index

/-- A routine of cost `n ^ o(1)` is lazy: run it once for each query. -/
theorem of_runs (hF : Runs 0 F) (w : Width p 0) : Lazy fun N x => take (p N) (F N (take (p N) x)) := by
  refine ⟨fun {a g} h m U V u v => ?_⟩
  have all : Width (fun N => p N * m N) a := (w.mul u.width).mono (zero_add a).le
  have queries := Known.param all u.width.runs
  have inputs := h (u.lookup (all.index.mod queries)) (all.index.op .div queries)
  have outputs := all.known (Model.comp inputs.runs
    (Model.mono (Model.batch u.width.runs u.width.grows hF) (add_zero a).le))
  refine (outputs.lookup ((v.op .mul (.param v.width v.width.runs)).op .add v.width.index)).of_eq fun N x i lt => ?_
  have pos : 0 < m N := by omega
  have div (l : ℕ) : (l * m N + i) / m N = l := by
    rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.add_zero]
  have mod (l : ℕ) : (l * m N + i) % m N = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  have inside (l : ℕ) : l * m N + i < p N * m N ↔ l < p N := by rw [← Nat.div_lt_iff_lt_mul pos, div]
  unfold Words.batch take
  simp only [Op.eval, div, mod, inside, lt, pos.ne', ite_true, ite_false]

end Lazy

end MerklePuzzles

import RangeAvoidance.FindRoot.Arthur
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Arthur takes polynomial time

Merlin's witness is a candidate of `N` bits, from which any entry of his table can be computed. Arthur computes a few
entries, and evaluates `G` on the labels in his sample.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- The setting of the search for a root label: a word, and the table that each candidate describes. -/
structure Task (Ω : Type) where
  (N B h : ℕ)
  G : Ω → Str N → Str B
  word : Ω → Word B
  scheme : Scheme N h
  table : Ω → Str N → scheme.Table

variable {α α' Ω : Type}

/-- The samples are found in polynomial time, and the encoding is efficient. -/
structure Scheme.Efficient (e : α → Tree) {N h : α → ℕ} (S : ∀ a, Scheme (N a) (h a)) : Prop where
  width : PTime e fun a => (S a).sums.width
  sample : PTime (ext e fun a => Str (S a).sums.width × Str (S a).sums.width) fun x => (S x.1).sums.sample x.2.1 x.2.2
  code : Encoding.Efficient e fun a => (S a).code

/-- Everything in the task can be computed in polynomial time, with questions of the kind `K`. -/
structure Task.Efficient (e : α → Tree) (T : α → Task Ω) (K : Questions Ω) : Prop where
  h : PTime e fun a => (T a).h
  G : Evaluates e (fun a => (T a).G) K
  word : Readable e K fun a => (T a).word
  scheme : Scheme.Efficient e fun a => (T a).scheme
  table : Computes (ext e fun a => Str (T a).N × Str (T a).h) K fun p ω => (T p.1).table ω p.2.1 p.2.2

variable {e : α → Tree} {e' : α' → Tree} {K : Questions Ω} {T : α → Task Ω}

@[ptime] theorem ptime_neighbour {h : α → ℕ} {pos : ∀ a, Str (h a)} {j : ∀ a, Option (Fin (h a))} (hh : PTime e h)
    (hpos : PTime e pos) (hj : PTime e j) : PTime e fun a => neighbour (pos a) (j a) := by unfold neighbour; ptime

theorem Scheme.Efficient.pull {N h : α → ℕ} {S : ∀ a, Scheme (N a) (h a)} (hS : Scheme.Efficient e S) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : Scheme.Efficient e' fun a => S (φ a) :=
  let ⟨width, sample, ⟨w, depth, start, rule⟩, test, read, loss⟩ := hS
  ⟨width.pull φ hφ, sample.pull _ (hφ.ext_map _),
    ⟨w.pull φ hφ, depth.pull φ hφ, start.pull _ (hφ.ext_map _), rule.pull _ (hφ.ext_map _)⟩,
    test.pull _ (hφ.ext_map _), read.pull _ (hφ.ext_map _), loss.pull φ hφ⟩

open Classical in
/-- The score of a change of a view, shifted so as to be a natural number. -/
def merit {N B h : ℕ} (G : Str N → Str B) (Y : Word B) (d : ℕ) (x : Change h (View N)) : ℕ :=
  if Improves G (target h Y (pathTo x.1 d) x.2.1.2) x.2.1.1 x.2.2.1 then
    changeSize G (target h Y (pathTo x.1 d) x.2.1.2) x.2.1.1 x.2.2.1 + (N + 2) else 0

/-- Arthur's check is a comparison of natural numbers with polynomially many digits. -/
theorem better_iff {N B h d t : ℕ} {G : Str N → Str B} {Y : Word B} {S : ℕ → Sample h (View N)} :
    Better G Y d t S ↔ (S (d + 1)).2 = ∅ ∧
      (10 * N + 19) * (10 * N + 21) ^ t + 2 * (10 * N + 20) ^ (t + 1) * (2 ^ (S d).1 * ((S d).2.card * (N + 2))) ≤
        2 * (10 * N + 20) ^ (t + 1) * (2 ^ (S d).1 * ∑ x ∈ (S d).2, merit G Y d x) := by
  have shifted (x : Change h (View N)) : viewScore G Y d x = merit G Y d x - (N + 2) := by
    unfold viewScore score merit
    split <;> simp
  have threshold : (1 - slack N) * bound N t = (10 * N + 19) * (10 * N + 21) ^ t / (2 * (10 * N + 20) ^ (t + 1)) := by
    rw [bound, show 1 + slack N = (10 * N + 21) / (10 * N + 20) by unfold slack; field_simp; ring,
      show 1 - slack N = (10 * N + 19) / (10 * N + 20) by unfold slack; field_simp; ring, div_pow, pow_succ]
    field_simp
  refine and_congr_right' ?_
  rw [threshold, div_le_iff₀ (by positivity), ← Nat.cast_le (α := ℝ)]
  simp only [shifted, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast
  constructor <;> intro <;> linarith

namespace Task.Efficient

theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] (hT : Efficient e T K) : Efficient (ext e ι) (fun p => T p.1) K :=
  ⟨hT.h.weaken, hT.G.weaken, hT.word.weaken, hT.scheme.pull _ ptree_ext,
    hT.table.pull (fun q : Σ p : Σ a, ι a, Str (T p.1).N × Str (T p.1).h => ⟨q.1.1, q.2⟩) (by ptree)⟩

variable {d t : α → ℕ} {τ : ∀ a, Str (T a).N}

theorem entry {pos : ∀ a, Str (T a).h} (hT : Efficient e T K) (hτ : PTime e τ) (hpos : PTime e pos) :
    Computes e K fun a ω => (T a).table ω (τ a) (pos a) := hT.table.pull (fun a => ⟨a, τ a, pos a⟩) (hτ.pair hpos).ptree_ext

/-- Two evaluations of `G`, and one block of the word, give the score of a change. -/
theorem computes_merit {x : ∀ a, Change (T a).h (View (T a).N)} (hT : Efficient e T K) (hd : PTime e d) (hx : PTime e x) :
    Computes e K fun a ω => merit ((T a).G ω) ((T a).word ω) (d a) (x a) := by
  classical
  have := hT.h
  have := hT.G.inputs
  have := hT.G.outputs
  have path : PTime e fun a => pathTo (x a).1 (d a) := by unfold pathTo; ptime
  have goal := (hT.word.on path).apply
    (fun a y => if (pathTo (x a).1 (d a)).length = (T a).h then y else join (T a).B (x a).2.1.2) (by ptime)
  refine ((goal.pair ((hT.G.on hx.snd.fst.fst).pair (hT.G.on hx.snd.snd.fst))).apply (fun a v =>
    if v.2.2 = v.1 ∧ (v.2.1 = v.1 → Before (x a).2.2.1 (x a).2.1.1) then
      (if v.2.1 = v.1 then (fromDifference (x a).2.1.1 (x a).2.2.1).card else (T a).N + 1) + ((T a).N + 2) else 0)
    (by unfold fromDifference; ptime)).congr fun a ω => ?_
  unfold merit Improves changeSize target
  congr!

theorem decides_better {r r' : ∀ a, Str (T a).N × (Fin ((T a).h + 2) → Str (T a).scheme.sums.width)} (hT : Efficient e T K)
    (hd : PTime e d) (ht : PTime e t) (hr : PTime e r) (hr' : PTime e r') :
    Decides e K fun a ω => Better ((T a).G ω) ((T a).word ω) (d a) (t a) ((T a).scheme.samples (r a) (r' a)) := by
  have := hT.G.inputs
  have := hT.scheme.width
  have := hT.scheme.sample
  have here : PTime e fun a => (T a).scheme.samples (r a) (r' a) (d a) := by unfold Scheme.samples; ptime
  have below : PTime e fun a => (T a).scheme.samples (r a) (r' a) (d a + 1) := by unfold Scheme.samples; ptime
  have total := Computes.sum (f := fun a ω => merit ((T a).G ω) ((T a).word ω) (d a))
    (M := fun a => (T a).N + 1 + ((T a).N + 2)) here.snd (hT.weaken.computes_merit hd.weaken .var) (by ptime)
    fun a ω x => by
      unfold merit
      split
      · exact Nat.add_le_add_right changeSize_le _
      · exact Nat.zero_le _
  refine (total.test (fun a s => ((T a).scheme.samples (r a) (r' a) (d a + 1)).2 = ∅ ∧
    (10 * (T a).N + 19) * (10 * (T a).N + 21) ^ t a + 2 * (10 * (T a).N + 20) ^ (t a + 1) *
      (2 ^ ((T a).scheme.samples (r a) (r' a) (d a)).1 * (((T a).scheme.samples (r a) (r' a) (d a)).2.card * ((T a).N + 2))) ≤
    2 * (10 * (T a).N + 20) ^ (t a + 1) * (2 ^ ((T a).scheme.samples (r a) (r' a) (d a)).1 * s)) ?_).congr fun _ _ => better_iff
  polytime

theorem decides_beats (hT : Efficient e T K) (hd : PTime e d) (ht : PTime e t) (hτ : PTime e τ) :
    Decides (ext e fun a => Str (T a).h × Str (T a).N × (Fin ((T a).h + 2) → Str (T a).scheme.sums.width)) K fun p ω =>
      (T p.1).scheme.Beats ((T p.1).G ω) ((T p.1).word ω) (d p.1) (t p.1) ((T p.1).table ω (τ p.1)) p.2.1 p.2.2 := by
  have := hT.scheme.code.read
  have hT' := hT.weaken (ι := fun a => Str (T a).h × Str (T a).N × (Fin ((T a).h + 2) → Str (T a).scheme.sums.width))
  refine (hT'.entry hτ.weaken PTime.var.fst).bind <|
    ((hT'.weaken (ι := fun p => Str (T p.1).scheme.code.width)).decides_better (r := fun q => (T q.1.1).scheme.code.read q.2)
      (r' := fun q => q.1.2.2) hd.weaken.weaken ht.weaken.weaken (by ptime) (by ptime)).mono ?_
  rintro ⟨p, v⟩ ω b iff (rfl : v = (T p.1).table ω (τ p.1) p.2.1)
  exact iff

/-- The search for a candidate whose table passes the local test and satisfies `P`. -/
theorem search (hT : Efficient e T K)
    (P : ∀ a, Ω → Str (T a).h → Str (T a).N × (Fin ((T a).h + 2) → Str (T a).scheme.sums.width) → Prop)
    (hP : Decides (ext e fun a => Str (T a).h × Str (T a).N × (Fin ((T a).h + 2) → Str (T a).scheme.sums.width)) K
      fun p ω => P p.1 ω p.2.1 p.2.2) : Finds e K.merlin fun a ω (o : Option (Str (T a).N)) =>
      o.elim (∀ τ, 1 < (T a).scheme.meanCost (P a ω) ((T a).table ω τ))
        fun τ => (T a).scheme.meanCost (P a ω) ((T a).table ω τ) ≤ 2 := by
  have := hT.h
  obtain ⟨⟨width, -, -, -⟩, test, read, loss⟩ := hT.scheme.code
  refine Finds.cheap (M := fun a => 200 * (T a).scheme.code.loss + 10)
    (fun a ω τ => (T a).scheme.cost (P a ω) ((T a).table ω τ)) ?_ hT.G.inputs hT.h (by ptime)
    fun _ _ _ _ => by unfold Scheme.cost; split <;> split <;> omega
  have seen : Computes (ext e fun a => Str (T a).N × Str (T a).h) K fun p ω => around ((T p.1).table ω p.2.1) p.2.2 :=
    .table (by ptime) width.weaken
      (((hT.weaken (ι := fun a => Str (T a).N × Str (T a).h)).weaken (ι := fun p => Option (Fin (T p.1).h))).entry
        (τ := fun q => q.1.2.1) (pos := fun q => neighbour q.1.2.2 q.2) (by ptime) (by ptime))
  refine seen.bind ((hP.pull (fun q : Σ p : Σ a, Str (T a).N × Str (T a).h, Around (T p.1).h (Str (T p.1).scheme.code.width) =>
    ⟨q.1.1, q.1.2.2, (T q.1.1).scheme.code.read (q.2 none)⟩) (by ptree)).map
    (fun q b => (if (T q.1.1).scheme.code.test q.1.2.2 q.2 = false then 200 * (T q.1.1).scheme.code.loss else 0) +
      if ¬b = true then 10 else 0) (by ptime) fun q ω b iff eq => ?_)
  have here : q.2 none = (T q.1.1).table ω q.1.2.1 q.1.2.2 := by
    rw [eq]; exact congrArg _ (funext fun i => by simp [neighbour])
  dsimp only at iff
  rw [here] at iff
  simp only [Scheme.cost, iff, eq]
  congr!

end Task.Efficient

end RangeAvoidance

import SixRounds.Birthday.Fast.Simulator

/-!
# The operations on a table take constant time

The table is stored in two dictionaries, one by place and one by point. Following a chain takes at most `r` searches in them, and
completing it at most `2 r` insertions in each.
-/

noncomputable section
namespace SixRounds.Birthday
open Network

attribute [local instance] Rep.self

/-- A network for each alphabet of a family, with operations that take constant time. -/
structure Family : Type 2 where
  {ι : Type 1}
  {r : ℕ}
  A : ι → Alphabet
  (tag block : Shape)
  net : ∀ i, Network r (A i).Key (tag.Data (A i)) (A i).Word (block.Data (A i))
  isRecord : tag.IsRecord ∧ block.IsRecord
  width : ∃ w, ∀ i, (net i).w = w
  flip : ConstTime A fun i => (net i).flip
  point : ConstTime A fun i (x : _ × _) => (net i).point x.1 x.2
  next : ConstTime A fun i (x : _ × _ × _) => (net i).next x.1 x.2.1 x.2.2
  between : ConstTime A fun i (x : _ × _) => (net i).between x.1 x.2
  solve : ∀ k < 2, ∀ d, ConstTime A fun i (x : _ × _) => ((net i).solve d x.1 x.2).getD k 0

/-! ## The two dictionaries -/

section
variable {P V : Type}

open Classical in
/-- File one more pair. -/
def file (I : ℕ × Finset (ℕ × P × V) × Finset (P × ℕ × V)) (e : P × V) : ℕ × Finset (ℕ × P × V) × Finset (P × ℕ × V) :=
  (I.1 + 1, insert (I.1, e) I.2.1, insert (e.1, I.1, e.2) I.2.2)

/-- The length of a list of pairs, its members by place, and its members by their first component. -/
def indexed (l : List (P × V)) : ℕ × Finset (ℕ × P × V) × Finset (P × ℕ × V) := l.foldl file (0, ∅, ∅)

theorem indexed_spec (l : List (P × V)) : (indexed l).1 = l.length ∧ (∀ k e, (k, e) ∈ (indexed l).2.1 ↔ l[k]? = some e) ∧
    ∀ p k v, (p, k, v) ∈ (indexed l).2.2 ↔ l[k]? = some (p, v) := by
  unfold indexed
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    have (k : ℕ) (u) : (l ++ [e])[k]? = some u ↔ k = l.length ∧ u = e ∨ l[k]? = some u := by grind
    simp only [List.foldl_concat, file, Finset.mem_insert, ih, this]
    simp [Prod.ext_iff, and_left_comm]

end

/-- The first entry at a point gives its time and its answer. -/
theorem Network.first_entry {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {T z} (h : z ∈ net.points T) :
    (net.both T)[net.time T z]? = some (z, net.answer T z) ∧ ∀ k y, (net.both T)[k]? = some (z, y) → net.time T z ≤ k := by
  unfold time answer points at *
  generalize net.both T = l at *
  induction l with
  | nil => cases h
  | cons e l ih =>
    by_cases eq : e.1 = z
    · subst eq; simp
    obtain ⟨first, le⟩ := ih ((List.mem_cons.1 h).resolve_left (Ne.symm eq))
    refine ⟨by simpa [List.idxOf_cons, cond_eq_ite, eq] using first, fun k y hk => ?_⟩
    obtain _ | k := k
    · exact (eq (congrArg Prod.fst (Option.some.inj hk))).elim
    · simpa [List.idxOf_cons, cond_eq_ite, eq] using le k y hk

theorem Network.time_of_not_mem {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {T z} (h : z ∉ net.points T) :
    net.time T z = (net.both T).length := by
  classical
  exact (List.idxOf_eq_length h).trans (List.length_map _)

theorem Network.answer_of_not_mem {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {T z} (h : z ∉ net.points T) :
    net.answer T z = z.2.2 := by
  rw [answer, List.find?_eq_none.2 fun e he => by simpa using fun eq : e.1 = z => h (eq ▸ mem_points he)]
  rfl

namespace Family
variable (F : Family)

instance : Record F.A fun i => F.tag.Data (F.A i) := ⟨F.isRecord.1, fun _ _ _ => id⟩
instance : Record F.A fun i => F.block.Data (F.A i) := ⟨F.isRecord.2, fun _ _ _ => id⟩

protected abbrev Point (i : F.ι) : Type := Point F.r (F.tag.Data (F.A i)) (F.A i).Word
protected abbrev Entry (i : F.ι) : Type := Entry F.r (F.tag.Data (F.A i)) (F.A i).Word
protected abbrev Vertex (i : F.ι) : Type := Vertex F.r (F.A i).Key (F.block.Data (F.A i))
protected abbrev Memory (i : F.ι) : Type := Memory F.r (F.tag.Data (F.A i)) (F.A i).Word

instance : Rep F.A fun i => List (F.Entry i) := .comap F.A fun i T => (indexed ((F.net i).both T), T.length)

variable {F} {α : F.ι → Type} [Rep F.A α] {T : ∀ i, α i → List (F.Entry i)} {e : ∀ i, α i → F.Entry i} {d : ∀ i, α i → Bool}
  {z z' : ∀ i, α i → F.Point i} {σ τ : ∀ i, α i → F.Vertex i} {y : ∀ i, α i → (F.A i).Word} {n : ∀ i, α i → ℕ}
  {M : ∀ i, α i → F.Memory i}

/-! ## The network -/

@[const_time] theorem const_w : ConstTime F.A fun i (_ : α i) => (F.net i).w :=
  have ⟨w, h⟩ := F.width
  (ConstTime.number w).congr fun i _ => (h i).symm

@[const_time] theorem const_flip (he : ConstTime F.A e) : ConstTime F.A fun i x => (F.net i).flip (e i x) := F.flip.comp he

@[const_time] theorem const_point (hd : ConstTime F.A d) (hσ : ConstTime F.A σ) :
    ConstTime F.A fun i x => (F.net i).point (d i x) (σ i x) := F.point.comp (hd.pair hσ)

@[const_time] theorem const_next (hd : ConstTime F.A d) (hσ : ConstTime F.A σ) (hy : ConstTime F.A y) :
    ConstTime F.A fun i x => (F.net i).next (d i x) (σ i x) (y i x) := F.next.comp (hd.pair (hσ.pair hy))

@[const_time] theorem const_between (hz : ConstTime F.A z) (hz' : ConstTime F.A z') :
    ConstTime F.A fun i x => (F.net i).between (z i x) (z' i x) := F.between.comp (hz.pair hz')

/-! ## Reading and writing the table -/

theorem const_stored (hT : ConstTime F.A T) : ConstTime F.A fun i x => (indexed ((F.net i).both (T i x)), (T i x).length) := hT

@[const_time] theorem const_length (hT : ConstTime F.A T) : ConstTime F.A fun i x => (T i x).length := (const_stored hT).snd

@[const_time] theorem const_nil : ConstTime F.A fun i (_ : α i) => ([] : List (F.Entry i)) :=
  ConstTime.congr (f := fun _ _ => ((0, ∅, ∅), 0)) (f' := fun i _ => (indexed ((F.net i).both []), 0)) (by const_time)
    (by simp [indexed, both])

@[const_time] theorem const_snoc (hT : ConstTime F.A T) (he : ConstTime F.A e) : ConstTime F.A fun i x => T i x ++ [e i x] :=
  have := (const_stored hT).fst
  ConstTime.congr
    (f := fun i x => (file (file (indexed ((F.net i).both (T i x))) (e i x)) ((F.net i).flip (e i x)), (T i x).length + 1))
    (f' := fun i x => (indexed ((F.net i).both (T i x ++ [e i x])), (T i x ++ [e i x]).length))
    (by const_time) (by simp [indexed, both])

@[const_time] theorem const_entry (hT : ConstTime F.A T) (hn : ConstTime F.A n) :
    ConstTime F.A fun i x => ((F.net i).both (T i x))[n i x]? :=
  have := (const_stored hT).fst
  this.snd.fst.search_unique hn fun _ _ => (indexed_spec _).2.1 _

open Classical in
theorem const_lookup (hT : ConstTime F.A T) (hz : ConstTime F.A z) : ConstTime F.A fun i x =>
    if z i x ∈ (F.net i).points (T i x) then some ((F.net i).time (T i x) (z i x), (F.net i).answer (T i x) (z i x))
    else none := by
  have := (const_stored hT).fst
  refine (this.snd.snd.search hz).congr fun i x => ?_
  have filed (k y) := mem_filedUnder.trans ((indexed_spec ((F.net i).both (T i x))).2.2 (z i x) k y)
  split_ifs with h
  · obtain ⟨first, le⟩ := first_entry h
    refine Record.least_eq_some.2 ⟨(filed ..).2 first, fun (k, y) mem lt => ?_⟩
    rw [filed] at mem
    obtain earlier | ⟨rfl : k = _, smaller⟩ := Prod.lex_def.1 lt
    · exact (le k y mem).not_gt earlier
    · cases first.symm.trans mem
      exact lt_irrefl (α := (F.A i).Word) _ smaller
  · exact Record.least_eq_none.2 (Finset.eq_empty_of_forall_notMem fun (k, y) mem =>
      h (mem_points (List.mem_of_getElem? ((filed k y).1 mem))))

section
variable (hT : ConstTime F.A T) (hz : ConstTime F.A z)
include hT hz

@[const_time] theorem const_defined : ConstTest F.A fun i x => z i x ∈ (F.net i).points (T i x) :=
  (const_lookup hT hz).isNone.not.congr (by simp)

@[const_time] theorem const_answer : ConstTime F.A fun i x => (F.net i).answer (T i x) (z i x) :=
  ((const_lookup hT hz).getD ((ConstTime.number 0).pair hz.snd.snd)).snd.congr fun i x => by
    split_ifs with h
    · rfl
    · exact (answer_of_not_mem h).symm

@[const_time] theorem const_when : ConstTime F.A fun i x => (F.net i).time (T i x) (z i x) :=
  have := (const_stored hT).fst
  ((const_lookup hT hz).getD (this.fst.pair .zero)).fst.congr fun i x => by
    split_ifs with h
    exacts [rfl, (indexed_spec _).1.trans (time_of_not_mem h).symm]

end

/-! ## Following and completing a chain -/

@[const_time] theorem const_tip (hT : ConstTime F.A T) (hd : ConstTime F.A d) (hσ : ConstTime F.A σ) :
    ConstTime F.A fun i x => (F.net i).tip (T i x) (d i x) (σ i x) := by
  have := hT.comp (ConstTime.var (α := fun i => α i × F.Vertex i)).fst
  have := hd.comp (ConstTime.var (α := fun i => α i × F.Vertex i)).fst
  unfold tip
  const_time

@[const_time] theorem const_reach (hT : ConstTime F.A T) (hd : ConstTime F.A d) (hσ : ConstTime F.A σ) :
    ConstTime F.A fun i x => (F.net i).reach (T i x) (d i x) (σ i x) := by const_time

/-- Adapting the last `w` entries. -/
theorem const_adapt (hT : ConstTime F.A T) (hd : ConstTime F.A d) (hσ : ConstTime F.A σ) (hτ : ConstTime F.A τ) :
    ConstTime F.A fun i x => T i x ++ (F.net i).fill (d i x) (σ i x) [] (τ i x).2.2 := by
  have answers (k) (lt : k < 2) : ConstTime F.A fun i x => ((F.net i).solve (d i x) (σ i x) (τ i x).2.2).getD k 0 :=
    have given (d) := (F.solve k lt d).comp (hσ.pair hτ.snd.snd)
    (ConstTime.ite (dec := fun _ _ => inferInstance) hd.holds (given true) (given false)).congr fun i x => by cases d i x <;> rfl
  have one := const_snoc hT ((const_point hd hσ).pair (answers 0 (by decide)))
  have two := const_snoc one ((const_point hd (const_next hd hσ (answers 0 (by decide)))).pair (answers 1 (by decide)))
  refine (ConstTime.ite (dec := inferInstance) (const_w.eq (.number 1)) one two).congr fun i x => ?_
  have length := (F.net i).length_solve (d i x) (σ i x) (τ i x).2.2
  obtain w | w := (F.net i).width
  · obtain ⟨_, e⟩ := List.length_eq_one_iff.1 (length.trans w)
    simp [fill, path, e, w]
  · obtain ⟨_, _, e⟩ := List.length_eq_two.1 (length.trans w)
    simp [fill, path, e, w]

/-- Drawing up to `k` entries before that. -/
theorem const_fill (k : ℕ) (le : ∀ i x, n i x ≤ k) (hn : ConstTime F.A n) (hM : ConstTime F.A M) (hd : ConstTime F.A d)
    (hσ : ConstTime F.A σ) (hτ : ConstTime F.A τ) : ConstTime F.A fun i x =>
      ((M i x).1 ++ (F.net i).fill (d i x) (σ i x) ((M i x).2.take (n i x)) (τ i x).2.2, (M i x).2.drop (n i x)) := by
  induction k generalizing n M σ with
  | zero => exact ((const_adapt hM.fst hd hσ hτ).pair hM.snd).congr fun i x => by simp [Nat.le_zero.1 (le i x)]
  | succ k ih =>
    have more := ih (n := fun i x => n i x - 1) (M := fun i x => draw (M i x) ((F.net i).point (d i x) (σ i x)))
      (σ := fun i x => (F.net i).next (d i x) (σ i x) ((M i x).2.headD 0)) (fun i x => Nat.sub_le_of_le_add (le i x))
      (by const_time) (by const_time) (by const_time)
    refine (ConstTime.ite (dec := fun _ _ => Classical.dec _) ((hn.eq (.number 0)).or hM.snd.head?.isNone)
      ((const_adapt hM.fst hd hσ hτ).pair hM.snd) more).congr fun i x => ?_
    obtain ⟨T, _ | ⟨y, ρ⟩⟩ := M i x <;> cases n i x <;> simp [draw, fill, path]

@[const_time] theorem const_finish (hM : ConstTime F.A M) (hd : ConstTime F.A d) (hσ : ConstTime F.A σ) (hτ : ConstTime F.A τ) :
    ConstTime F.A fun i x => (F.net i).finish (M i x) (d i x) (σ i x) (τ i x) :=
  const_fill (n := fun i x => ahead (d i x) (σ i x) - ahead (d i x) (τ i x) - (F.net i).w) F.r
    (fun i x => by have := ahead_le (d i x) (σ i x); omega) (by const_time) hM hd hσ hτ

end Family
end SixRounds.Birthday

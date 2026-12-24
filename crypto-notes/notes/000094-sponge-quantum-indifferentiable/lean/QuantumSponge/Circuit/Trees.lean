import QuantumSponge.Circuit.Lists
import QuantumSponge.Circuit.Paths

/-! # A tree of paths, with one block at each vertex

A path is as long as the whole memory, so no record holds one. A path next to the tree is known by the row of its parent and its
last block. It is written out in full only to ask the oracle for its hash. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset
variable {P : Type} [Scale P] {X α : P → Type} [∀ p, Bits (α p)] {r : P → ℕ} (e : ∀ p, X p → α p) (T : ∀ p, X p → Finset (Path (r p)))

abbrev onTree : ∀ p, X p → Path (r p) → ℕ → Prop := inOrder (fun p => pathKey (r := r p)) T

/-- The records of the tree `T x` are cheap. -/
structure KnowsTree : Prop where
  root : ∀ p x, [] ∈ T p x
  closed : ∀ p x {j k}, k ∈ T p x → j <+: k → j ∈ T p x
  listed : Listed e (fun p => pathKey (r := r p)) T
  parent : Held e (onTree T) fun p x k => rank pathKey (T p x) k.dropLast
  digit : Held e (onTree T) fun _ _ k => digit k

/-- The record that the path `q x` has, or would have, is cheap. -/
structure Locates (q : ∀ p, X p → Path (r p)) : Prop where
  parent_mem : ∀ p x, (q p x).dropLast ∈ T p x
  parent : Scalar e fun p x => rank pathKey (T p x) (q p x).dropLast
  digit : Scalar e fun p x => digit (q p x)

variable {e T} {T' : ∀ p, X p → Finset (Path (r p))} {q q' : ∀ p, X p → Path (r p)}

theorem Locates.congr (h : Locates e T q) (eq : ∀ p x, q p x = q' p x) : Locates e T q' := funext₂ eq ▸ h

theorem Locates.isRoot (h : Locates e T q) : Test e fun p x => q p x = [] := (h.digit.eq (.numeral 0)).congr fun _ _ _ => digit_eq_zero

theorem Locates.ite {Q : ∀ p, X p → Prop} [∀ p x, Decidable (Q p x)] (hQ : Test e Q) (h : Locates e T q) (h' : Locates e T q') :
    Locates e T fun p x => if Q p x then q p x else q' p x :=
  ⟨fun p x => by split_ifs; exacts [h.parent_mem p x, h'.parent_mem p x],
    (hQ.ite h.parent h'.parent).congr fun p x _ => by by_cases h : Q p x <;> simp [h],
    (hQ.ite h.digit h'.digit).congr fun p x _ => by by_cases h : Q p x <;> simp [h]⟩

theorem rank_nil {r : ℕ} (T : Finset (Path r)) : rank pathKey T [] = 0 := by simp [rank, show pathKey ([] : Path r) = 0 from rfl]

namespace KnowsTree
variable (K : KnowsTree e T)
include K

theorem parent_mem (p x) {k} (h : k ∈ T p x) : k.dropLast ∈ T p x := K.closed p x h (List.dropLast_prefix k)

theorem locatesRoot : Locates e T fun _ _ => [] := ⟨K.root, (Held.numeral 0).congr fun _ _ _ => (rank_nil _).symm, .numeral 0⟩

theorem is (h : Locates e T q) : Tested e (onTree T) fun p x k => k = q p x :=
  ((K.parent.eq h.parent.spread).and (K.digit.eq h.digit.spread)).congrOn fun p x k _ hk => by
    rw [rank_inj (K.listed.inj p x) (K.parent_mem p x hk.1) (h.parent_mem p x), path_ext]

theorem before (h : Locates e T q) : Tested e (onTree T) fun p x k => pathKey k < pathKey (q p x) :=
  ((K.parent.lt h.parent.spread).or ((h.parent.spread.lt K.parent).not.and (K.digit.lt h.digit.spread))).congrOn fun p x k _ hk => by
    rw [rank_lt_rank (K.parent_mem p x hk.1), rank_lt_rank (h.parent_mem p x), ← pathKey_lt_iff]

theorem row (h : Locates e T q) : Scalar e fun p x => rank pathKey (T p x) (q p x) := K.listed.rankOf (K.before h)

theorem isChild (h : Locates e T q) : Tested e (onTree T) fun p x k => k.dropLast = q p x :=
  ((K.listed.mem (K.is h)).spread.and (K.parent.eq (K.row h).spread)).congrOn fun p x _ _ hk =>
    ⟨fun h => (rank_inj (K.listed.inj p x) (K.parent_mem p x hk.1) h.1).1 h.2, fun h => ⟨h ▸ K.parent_mem p x hk.1, congrArg _ h⟩⟩

theorem locates (mem : ∀ p x, q p x ∈ T p x) (is : Tested e (onTree T) fun p x k => k = q p x) : Locates e T q :=
  ⟨fun p x => K.parent_mem p x (mem p x), K.listed.pick (f := fun p x k => rank pathKey (T p x) k.dropLast) is K.parent
    fun p x h => (h (mem p x)).elim,
    K.listed.pick is K.digit fun p x h => (h (mem p x)).elim⟩

/-- The result of a search, or the root if there is none. -/
theorem locatesResult {o : ∀ p, X p → Option (Path (r p))} (mem : ∀ p x k, o p x = some k → k ∈ T p x)
    (is : Tested e (onTree T) fun p x k => o p x = some k) :
    (Locates e T fun p x => (o p x).getD []) ∧ Test e fun p x => o p x = none := by
  have fails : Test e fun p x => o p x = none := (K.listed.any is).not.congr fun p x _ => by
    cases h : o p x with
    | none => simp [h]
    | some k => simp [h, mem p x k h]
  refine ⟨K.locates (fun p x => ?_) ((is.or (fails.spread.and (K.is K.locatesRoot))).congr fun p x k => ?_), fails⟩
  · cases h : o p x; exacts [K.root p x, mem p x _ h]
  · beta_reduce
    rw [@eq_comm _ k ((o p x).getD []), @eq_comm _ k []]
    cases o p x <;> simp

theorem locatesParent (h : Locates e T q) : Locates e T fun p x => (q p x).dropLast :=
  K.locates h.parent_mem ((held_rank.eq h.parent.spread).congrOn fun p x _ _ hk => rank_inj (K.listed.inj p x) hk.1 (h.parent_mem p x))

theorem locatesChild (h : Locates e T q) (mem : ∀ p x, q p x ∈ T p x) {m : ∀ p, X p → Word (r p)} (hm : Scalar e fun p x => num (m p x)) :
    Locates e T fun p x => q p x ++ [m p x] :=
  ⟨by simpa using mem, (K.row h).congr (by simp), (hm.add (.numeral 1)).congr (by simp)⟩

/-- The tree after one leaf has come or gone. The numbers that its vertices hold move with them. -/
theorem change (h : Locates e T q) (same : ∀ p x k, k ≠ q p x → (k ∈ T p x ↔ k ∈ T' p x)) (root : ∀ p x, [] ∈ T' p x)
    (closed : ∀ p x {j k}, k ∈ T' p x → j <+: k → j ∈ T' p x) (small : ∀ p x, #(T' p x) ≤ rows p)
    (will : Test e fun p x => q p x ∈ T' p x) :
    KnowsTree e T' ∧ ∀ {f g : ∀ p, X p → Path (r p) → ℕ}, Held e (onTree T) f → (Scalar e fun p x => g p x (q p x)) →
      (∀ p x k, k ∈ T p x → k ≠ q p x → f p x k = g p x k) → Held e (onTree T') g := by
  have was := K.listed.mem (K.is h)
  obtain ⟨listed, move⟩ := K.listed.change same (fun _ _ => pathKey_injective.injOn) small (K.row h) was will
  have shift {ι : P → Type} {place : ∀ p, X p → ι p → ℕ → Prop} {f} (hf : Held e place f) :=
    (hf.lt (K.row h).spread).ite hf ((hf.add (will.spread.ite (.numeral 1) (.numeral 0))).sub (was.spread.ite (.numeral 1) (.numeral 0)))
  refine ⟨⟨root, closed, listed, (move (shift K.parent) (shift h.parent) fun _ _ _ _ _ => rfl).congrOn fun p x k _ hk => ?_,
    move K.digit h.digit fun _ _ _ _ _ => rfl⟩, move⟩
  refine (rank_change pathKey_injective.injOn pathKey_injective.injOn (same p x) ?_ (closed p x hk.1 (List.dropLast_prefix k))).symm
  by_cases eq : k = q p x
  exacts [eq ▸ h.parent_mem p x, K.parent_mem p x ((same p x k eq).2 hk.1)]

/-- A pass from the last row to the first follows the parents of a vertex up to the root. -/
theorem isPrefix (h : Locates e T q) (mem : ∀ p x, q p x ∈ T p x) : Tested e (onTree T) fun p x k => k <+: q p x := by
  obtain ⟨up, hup, eq⟩ := K.parent
  let wanted p (x : X p) (i : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) (rank pathKey (T p x) (q p x)) (fun i w => if w < rows p - i then w else up p x (rows p - i)) i
  have back {a} (ha : Arr e a) := ha.reindex (fun p i => rows p - i) fun _ _ => Nat.sub_le _ _
  have pass : Arr e wanted := .scan .replace (K.row h).spread.arr (back .index) (back hup) (fun _ _ => rfl) fun _ _ _ _ => rfl
  have invariant (p : P) (x : X p) (i : ℕ) : i ≤ rows p → ∃ a, a <+: q p x ∧ wanted p x i = rank pathKey (T p x) a ∧
      rank pathKey (T p x) a ≤ rows p - i ∧ ∀ k, k <+: q p x → rank pathKey (T p x) k ≤ rows p - i → k <+: a := by
    induction i with
    | zero => exact fun _ => ⟨_, List.prefix_refl _, rfl, K.listed.rank_le p x _, fun _ h _ => h⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, pre, at', le, longest⟩ := ih (by omega)
      have step : wanted p x (i + 1) = if wanted p x i < rows p - i then wanted p x i else up p x (rows p - i) := rfl
      rw [step, at']
      split_ifs with lt
      · exact ⟨a, pre, rfl, by omega, fun k hk le => longest k hk (by omega)⟩
      have ha := K.closed p x (mem p x) pre
      have lower := (rank_lt_rank (K.parent_mem p x ha)).2 (pathKey_dropLast_lt (p := a) (by rintro rfl; rw [rank_nil] at lt; omega))
      exact ⟨a.dropLast, (List.dropLast_prefix a).trans pre, eq p x a _ (Nat.sub_le _ _) ⟨ha, Nat.le_antisymm le (not_lt.1 lt)⟩, by omega,
        fun k hk le => prefix_dropLast (longest k hk (by omega)) (by rintro rfl; omega)⟩
  have seen : Held e (onTree T) fun p x k => wanted p x (rows p - rank pathKey (T p x) k) :=
    ⟨_, back pass, fun p x _ _ _ h => congrArg (fun i => wanted p x (rows p - i)) h.2.symm⟩
  refine (seen.eq held_rank).congrOn fun p x k _ hk => ?_
  obtain ⟨a, pre, at', le, longest⟩ := invariant p x (rows p - rank pathKey (T p x) k) (Nat.sub_le _ _)
  have ha := K.closed p x (mem p x) pre
  have inside : rank pathKey (T p x) k ≤ rows p := K.listed.rank_le p x k
  rw [at']
  refine ⟨fun eq => (rank_inj (K.listed.inj p x) ha hk.1).1 eq ▸ pre, fun pre => Nat.le_antisymm (by omega) (not_lt.1 ?_)⟩
  rw [rank_lt_rank ha, not_lt]
  exact pathKey_le_of_prefix (longest k pre (by omega))

/-- Writing out a path: add it to the tree, mark its prefixes, and gather their last blocks. -/
theorem spell (h : Locates e T q) (room : ∀ p x, #(T p x) < rows p) : (Held e byIndex fun p x i => num ((q p x).getD i 0)) ∧
    (Scalar e fun p x => (q p x).length) ∧ ∀ p x, (q p x).length < rows p := by
  have same (p x k) (ne : k ≠ q p x) : k ∈ T p x ↔ k ∈ insert (q p x) (T p x) := by simp [ne]
  obtain ⟨K', move⟩ := K.change (T' := fun p x => insert (q p x) (T p x)) h same (fun p x => mem_insert_of_mem (K.root p x))
    (fun p x j k hk pre => mem_insert.2 (or_iff_not_imp_left.2 fun ne => (mem_insert.1 hk).elim
      (fun eq => K.closed p x (h.parent_mem p x) (prefix_dropLast (eq ▸ pre) ne)) (K.closed p x · pre)))
    (fun p x => (card_insert_le _ _).trans (room p x)) ((Tested.const fun _ => True).congr (by simp))
  have h' := K'.locates (q := q) (fun _ _ => mem_insert_self _ _)
    ⟨move (K.is h).held ((Held.numeral 1).congr (by simp [flag])) fun _ _ _ _ _ => rfl⟩
  have marks := K'.isPrefix h' fun _ _ => mem_insert_self _ _
  have prefixes (p x k) : k ∈ (insert (q p x) (T p x)).filter (· <+: q p x) ↔ k <+: q p x :=
    mem_filter.trans (and_iff_right_of_imp (K'.closed p x (mem_insert_self _ _)))
  have whole (p x) := rank_prefix (prefixes p x) (List.prefix_refl _)
  have length : Scalar e fun p x => (q p x).length :=
    (K'.listed.sum (marks.and (K'.before h')).held).congr fun p x _ => by
      beta_reduce
      rw [sum_flag, ← whole, rank, filter_filter]
  have short (p x) : (q p x).length < rows p := (whole p x).symm.trans_lt
    ((rank_lt_card ((prefixes p x _).2 (List.prefix_refl _))).trans_le ((card_filter_le _ _).trans (K'.listed.small p x)))
  obtain ⟨a, ha, eq⟩ := K'.listed.gather marks K'.digit
  have next := (ha.reindex (fun p i => min (i + 1) (rows p)) fun _ _ => min_le_right _ _).held
  refine ⟨((Arr.index.held.lt length.spread).ite (next.sub (.numeral 1)) (.numeral 0)).congr fun p x i => ?_, length, short⟩
  have := short p x
  split_ifs with lt
  · have pre := List.take_prefix (i + 1) (q p x)
    rw [min_eq_left (by omega),
      eq p x _ _ (by omega) ⟨(prefixes p x _).2 pre, (rank_prefix (prefixes p x) pre).trans (List.length_take_of_le lt)⟩,
      List.take_succ_eq_append_getElem lt]
    simp only [digit_snoc]
    simp [lt]
  · simp [not_lt.1 lt, num_zero_word]

end KnowsTree

end QuantumSponge.Circuit

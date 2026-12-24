import Extraction.Ledger
import Concrete.TurboShake
/-! The example ledger on TurboSHAKE256, with 64-byte hashes, 128-byte keys, 32-byte nullifiers and a note tree of
depth 32. Three transactions: an issue of two notes, a payment that spends both, and a withdrawal with no inputs. -/
set_option exponentiation.threshold 512
namespace TapeTheorems.Concrete
open Ledger TurboShake

abbrev Word := Fin (2 ^ 512)
/-- The fields of a call as one number, and its tag. -/
def code : Call Word (Word × Word) Word Word → ℕ
  | .c1 sk => 16 * Nat.pair sk.1 sk.2 + 1
  | .c2 z => 16 * Nat.pair z.1 (Nat.pair z.2.1 z.2.2) + 2
  | .c3 ak nk => 16 * Nat.pair ak nk + 3
  | .c4 nk cm ι => 16 * Nat.pair nk (Nat.pair cm ι) + 4
  | .c5 ak α => 16 * Nat.pair ak α + 5
  | .c6 y => 16 * y + 6
  | .c7 k => 16 * Nat.pair k.1 k.2 + 7
  | .c8 => 8
theorem code_inj : Function.Injective code := by
  intro a b e
  have t := congrArg (· % 16) e
  have u := congrArg (· / 16) e
  cases a <;> cases b <;> simp only [code, Nat.mul_add_mod, Nat.reduceMod, Nat.reduceEqDiff] at t u ⊢ <;>
    simp_all [Nat.mul_add_div, Fin.val_inj, Prod.ext_iff]
@[reducible] def L : Ledger Word :=
  ⟨Word × Word, Word, Word, Fin (2 ^ 256), Unit, fun c => hash (ofNat (code c)), fun y => Fin.ofNat _ y, 32⟩

/-- A witness as a list of words: the numbers of inputs and outputs, 37 words for an input, 3 for an output. -/
def inputs' : ℕ → List Word → List (L.Note × List Word)
  | 0, _ => []
  | n + 1, l => (⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0⟩, (l.drop 5).take 32) :: inputs' n (l.drop 37)
def outputs' : ℕ → List Word → List (Word × ℕ × Word)
  | 0, _ => []
  | n + 1, l => (l.getD 0 0, l.getD 1 0, l.getD 2 0) :: outputs' n (l.drop 3)
def parse (l : List Word) : L.SpendWit :=
  let a := (l.getD 0 0).val % 3
  ⟨inputs' a (l.drop 2), outputs' ((l.getD 1 0).val % 3) (l.drop (2 + 37 * a))⟩

/-- The root of an empty subtree; the sibling and the node on the leftmost path of a tree with at most two leaves. -/
def empty : ℕ → Word
  | 0 => L.h .c8
  | d + 1 => L.h (.c7 (empty d, empty d))
def sib (lv : List Word) : ℕ → Word
  | 0 => lv[1]?.getD (L.h .c8)
  | d + 1 => empty (d + 1)
def spine (lv : List Word) : ℕ → Word
  | 0 => lv[0]?.getD (L.h .c8)
  | d + 1 => L.h (.c7 (spine lv d, sib lv d))
def spineCalls (lv : List Word) (d : ℕ) : List L.Cl :=
  .c8 :: (List.range d).flatMap fun k => [.c7 (empty k, empty k), .c7 (spine lv k, sib lv k)]
theorem spineCalls_succ (lv d) : spineCalls lv (d + 1) =
    spineCalls lv d ++ [.c7 (empty d, empty d), .c7 (spine lv d, sib lv d)] := by simp [spineCalls, List.range_succ]
theorem far (lv : List Word) (d : ℕ) : ∀ p, lv.length ≤ p * 2 ^ d →
    L.tnode lv d p = empty d ∧ L.treeCalls lv d p ⊆ spineCalls lv d := by
  induction d with
  | zero => intro p h; simp [tnode, empty, treeCalls, spineCalls, List.getElem?_eq_none (by simpa using h)]
  | succ d ih =>
    intro p h
    have a := ih (2 * p) (by rw [pow_succ] at h; linarith)
    have b := ih (2 * p + 1) (by rw [pow_succ] at h; nlinarith [Nat.two_pow_pos d])
    simp only [tnode, treeCalls, a.1, b.1, empty, spineCalls_succ, List.cons_subset, List.append_subset]
    exact ⟨trivial, by simp, List.Subset.trans a.2 (by simp), List.Subset.trans b.2 (by simp)⟩
theorem near (lv : List Word) (h : lv.length ≤ 2) (d : ℕ) :
    L.tnode lv d 0 = spine lv d ∧ L.treeCalls lv d 0 ⊆ spineCalls lv d := by
  induction d with
  | zero => exact ⟨rfl, List.Subset.refl _⟩
  | succ d ih =>
    have b : L.tnode lv d 1 = sib lv d ∧ L.treeCalls lv d 1 ⊆ spineCalls lv d := by
      cases d with
      | zero => exact ⟨rfl, List.Subset.refl _⟩
      | succ d => exact far lv _ 1 (by rw [pow_succ]; nlinarith [Nat.two_pow_pos d])
    simp only [tnode, treeCalls, mul_zero, zero_add, ih.1, b.1, spine, spineCalls_succ, List.cons_subset, List.append_subset]
    exact ⟨trivial, by simp, List.Subset.trans ih.2 (by simp), List.Subset.trans b.2 (by simp)⟩

/-- Four notes, worth 5, 7, 9 and 3, at indices 0 to 3. -/
def note (i : ℕ) : L.Note := ⟨L.h (.c1 (Fin.ofNat _ i, 1)), Fin.ofNat _ (10 + i), [5, 7, 9, 3].getD i 0, Fin.ofNat _ (20 + i), i⟩
def first : List Word := [(note 0).cm, (note 1).cm]
def tx : ℕ → L.Tx
  | 0 => ⟨spine [] 32, [], first, -12, ()⟩
  | 1 => ⟨spine first 32, [(note 0).nf, (note 1).nf], [(note 2).cm, (note 3).cm], 0, ()⟩
  | _ => ⟨spine [] 32, [], [], 1, ()⟩
def inWords (i : ℕ) : List Word := [(note i).ak, (note i).nk, Fin.ofNat _ (note i).v, (note i).rc, Fin.ofNat _ i,
  (note (1 - i)).cm] ++ (List.range 31).map fun k => empty (k + 1)
def outWords (i : ℕ) : List Word := [L.h (.c3 (note i).ak (note i).nk), Fin.ofNat _ (note i).v, (note i).rc]
def col : ℕ → List Word
  | 0 => [0, 2] ++ outWords 0 ++ outWords 1
  | 1 => [2, 2] ++ inWords 0 ++ inWords 1 ++ outWords 2 ++ outWords 3
  | _ => []
def snaps : List (List Word) := [first, []]
def claims : List L.Note := [note 2, note 3]
def shortCalls : List L.Cl := spineCalls first 32 ++ spineCalls [] 32 ++ claims.flatMap Note.calls ++
  (parse (col 0)).calls ++ (parse (col 1)).calls

/-- A definition as an equation. Rewriting with it keeps the kernel from comparing two terms that hold a hash. -/
local macro "text% " c:ident : term => `(show @$c = delta% @$c from rfl)
theorem h_fast : L.h = fun c => Fast.hash (ofNat (code c)) := hash_eq_fast ▸ rfl
theorem spend0 : Spend (tx 0) (parse (col 0)) := by
  rw [text% Spend, text% tx, text% col, text% inWords, text% outWords, text% first, text% Note.nf, text% Note.y, text% Note.α, text% Note.cm, text% note]
  beta_reduce; rw [h_fast]; decide +kernel
/-- The calls with their hashes, written out; each row is checked once, and the long chains then read the rows. -/
def table : List (ℕ × ℕ) := eval%
  let es := List.iterate (fun x => L.h (.c7 (x, x))) (L.h .c8) 32
  let cs : List L.Cl := .c8 :: es.map (fun x => .c7 (x, x)) ++ L.pathCalls (note 0).cm 0 ((note 1).cm :: es.tail) ++
    (List.range 4).flatMap fun i => .c1 (Fin.ofNat _ i, 1) :: (note i).calls
  cs.map fun c => (code c, (L.h c).val)
def rowsOk (i : ℕ) : Bool := ((table.drop (10 * i)).take 10).all fun r => (TurboShake.hash (ofNat r.1)).val == r.2
theorem rows_ok : ∀ i < 9, rowsOk i = true := by
  intro i h; rw [rowsOk, hash_eq_fast]; interval_cases i <;> decide +kernel
theorem table_ok {r} (m : r ∈ table) : (TurboShake.hash (ofNat r.1)).val = r.2 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
  have l : table.length ≤ 90 := by decide +kernel
  refine beq_iff_eq.1 (List.all_eq_true.1 (rows_ok (j / 10) (by omega)) _ (List.mem_of_getElem? (i := j % 10) ?_))
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem]
def memo (n : ℕ) : Word := ((table.lookup n).map (Fin.ofNat _)).getD (TurboShake.hash (ofNat n))
theorem h_memo : L.h = fun c => memo (code c) := by
  funext c; show TurboShake.hash (ofNat (code c)) = _; generalize code c = n; unfold memo
  cases e : table.lookup n with
  | none => rfl
  | some v =>
    obtain ⟨l, r, t, _⟩ := List.lookup_eq_some_iff.1 e
    have := table_ok (r := (n, v)) (by simp [t])
    exact Fin.ext (by rw [Option.map_some, Option.getD_some, ← show _ = v from this, Fin.ofNat_val_eq_self])
theorem empty_rec : empty = Nat.rec (L.h .c8) fun _ x => L.h (.c7 (x, x)) := by
  funext d; induction d <;> simp only [empty, Nat.rec_zero, *]
theorem spine_rec : spine = fun lv => Nat.rec (lv[0]?.getD (L.h .c8)) fun d x => L.h (.c7 (x, sib lv d)) := by
  funext lv d; induction d <;> simp only [spine, Nat.rec_zero, *]
theorem sib_rec : sib = fun lv => Nat.rec (lv[1]?.getD (L.h .c8)) fun d _ => empty (d + 1) := by
  funext lv d; cases d <;> simp only [sib, Nat.rec_zero]
theorem path_rec : L.pathCalls = fun x p ys =>
    ys.rec (motive := fun _ => Word → ℕ → List L.Cl) (fun _ _ => []) (fun y _ r x p => .c7 (kids p x y) :: r (L.h (.c7 (kids p x y))) (p / 2)) x p := by
  funext x p ys; induction ys generalizing x p <;> simp only [pathCalls, *]

theorem spend1 : Spend (tx 1) (parse (col 1)) := by
  rw [text% Spend, text% tx, text% col, text% inWords, text% outWords, text% first, text% Note.nf, text% Note.y, text% Note.α, text% Note.cm, text% note]
  beta_reduce; rw [spine_rec, sib_rec, empty_rec, h_memo]; decide +kernel
theorem nullifiers : ((List.range 4).map fun i => (note i).nf).Nodup := by
  rw [text% Note.nf, text% Note.y, text% Note.α, text% Note.cm, text% note]
  beta_reduce; rw [h_fast]; decide +kernel
theorem short_free : ∀ a ∈ shortCalls.map fun c => (code c, L.h c), ∀ b ∈ shortCalls.map fun c => (code c, L.h c),
    a.2 = b.2 → a.1 = b.1 := by
  rw [text% shortCalls, text% spineCalls, text% claims, text% SpendWit.calls, text% Note.calls, text% col, text% inWords, text% outWords, text% first, text% Note.y, text% Note.α, text% Note.cm, text% note]
  beta_reduce; rw [spine_rec, sib_rec, empty_rec, path_rec, h_memo]; decide +kernel
end TapeTheorems.Concrete

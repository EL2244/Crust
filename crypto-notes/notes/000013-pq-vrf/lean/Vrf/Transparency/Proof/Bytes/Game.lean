import Vrf.Transparency.Proof.Bytes.Bits
import Vrf.Vole.Sound.Proof.Trace
import Vrf.Transparency.Main.List
/-! # The game on tables, for all shapes at once

A first point names a statement in its shape, and digests lead from it to the challenges. The entries of a matrix are revealed
together, and so are the weights. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Rounds Function
variable {cap : ℕ}

abbrev Tb (cap : ℕ) := Table (Ans cap)
abbrev Full (cap : ℕ) := (z : Pt) → Ans cap z
abbrev Dg := ℕ ⊕ ℕ × ℕ × ℕ
abbrev Talk := List (K × (Fin 2 → K))
def fill (T : Tb cap) (z : Pt) : Fin (2 ^ cap) := (T z).getD 0
theorem fill_eq2 {T : Tb cap} {z v} (h : T z = some v) : fill T z = v := by simp [fill, h]
theorem old {T T' : Tb cap} (g : Grows T T') {z} (k : T z ≠ none) : T' z = T z := by
  obtain ⟨w, a⟩ := Option.ne_none_iff_exists'.1 k; rw [a, g _ _ a]
theorem fill_old {T T' : Tb cap} (g : Grows T T') {z} (k : T z ≠ none) : fill T' z = fill T z := by rw [fill, old g k, fill]
theorem known {T : Tb cap} {z v} (a : T z = some v) : T z ≠ none := by simp [a]
def head : (z : Pt) → Ans cap z → Option Dg
  | .first .., v | .second .., v | .third .., v | .rows _, v => some (.inl (v.val % 2 ^ 256))
  | .inner .., v => some (.inl (field v 128 256))
  | .leaf σ p _, v => some (.inr (σ, p, v.val % 2 ^ 256))
  | _, _ => none
def Stmt.names : Stmt → Finset Dg | .shard _ _ _ r => {.inl (number r)} | _ => ∅
def names : Pt → Finset Dg
  | .first st .. => st.names
  | .second h .. | .inner h _ | .third h _ | .last h _ => {.inl h}
  | .line h r i => if r = 0 ∧ i = 0 then {.inl h} else ∅
  | .weight h i => if i = 0 then {.inl h} else ∅
  | _ => ∅
def links (cap : ℕ) : Links (Ans cap) Dg := ⟨head, names⟩
def Stmt.pairs : Stmt → List (ℕ × ℕ) | .key p | .lookup p _ => [p] | .shard p p' .. => [p, p']
def Stmt.points (st : Stmt) : List Pt := st.pairs.flatMap fun p => [.alpha p, .seed p.1, .beta p]
def labelPts (σ ℓ : ℕ) : List Pt := (Finset.univ : Finset G.E).toList.flatMap fun e => (List.range (2 ^ ℓ)).map (.label σ (prodNo e))

namespace Item
variable (x : Item cap)
abbrev S : Shape := shape x.T x.z
abbrev more : ℕ := x.z.steps.length
def matrix (g : Full cap) (h : ℕ) : Rel.Mat (S := x.S) x.L.rel := fun r k => .ofWord (field (g (.line h r (x.F.column k))) 0 128)
def weights (g : Full cap) (h : ℕ) : x.L.Req → K := fun k => .ofWord (field (g (.weight h (x.F.con k))) 0 128)
def tapeOf (i : Fin 11) (v : Fin (2 ^ cap)) : x.S.Tape i := val (fun _ => v) (x.F.fresh.leaf 0 i 0 0)
structure Good (big : ℕ) : Prop where
  (col : Injective x.F.column) (col_lt : ∀ k, x.F.column k < big) (con_lt : ∀ k, x.F.con k < big)
  con : ∀ k k', k ≠ .format → k' ≠ .format → x.F.con k = x.F.con k' → k = k'
  (graded : x.L.rel.Graded 9) (boolean : x.L.rel.Boolean)
end Item
/-- The places of a message that are not sent hold zero. -/
def Fit (z : Size) (r : ℕ) (a : Fin 2 → K) : Prop := ∀ i : Fin 2, (z.steps[r]?).elim 0 (·.size) ≤ i.val → a i = 0
theorem sent_inj {z r a a'} (h : Fit z r a) (h' : Fit z r a') (e : sent z r a = sent z r a') : a = a' := funext fun i => by
  by_cases c : (z.steps[r]?).elim 0 (·.size) ≤ i.val
  · rw [h i c, h' i c]
  · have := congrArg (·[i.val]?) ((List.map_injective_iff.2 Gf.word_injective) e)
    simp only [List.getElem?_take, not_le.1 c, if_true, List.getElem?_ofFn, i.2, dif_pos] at this
    exact Option.some.inj this
theorem words_inj {n} {a a' : Fin n → K} (e : words a = words a') : a = a' :=
  funext fun i => Gf.word_injective (congrFun (List.ofFn_injective e) i)

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g : (z : Z) → V z) (σ : O.Salt) (f : S.First)
  (e : S.Leaves S.Seed) (t : S.Tapes) (A : (i : Fin S.τ) → Idx (S.n i) → Prop)
def tagsAt (c : S.Chal) : S.Tags :=
  let r := corrected (rows e t c) f.2.1 c
  tags r fun k => val g (O.hash σ f.1 k (Shape.label r k)) + form k c • f.2.2 k
/-- The challenges all of whose opened leaves are known, with their tags. -/
def points : Set (Point S) := {p | (∀ i j, j ≠ part p.1 i → A i j) ∧ p.2 = tagsAt O g σ f e t p.1}
theorem points_few : (points O g σ f e t A).ncard ≤ Nat.card S.Chal := by
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn Prod.fst (fun _ _ => trivial) fun p a p' a' e => Prod.ext e (by rw [a.2, a'.2, e])
theorem points_hash {g'} (h : ∀ k l, val g (O.hash σ f.1 k l) = val g' (O.hash σ f.1 k l)) :
    points O g σ f e t A = points O g' σ f e t A := by simp only [points, tagsAt, h]
end Any
structure Hd (cap : ℕ) : Type 1 where
  (x : Item cap) (σ : Word 128) (f : x.S.First)
def comList (c : G.Leaves (Word 256)) : List ℕ := (List.finRange 11).flatMap fun i => (List.range 2048).map fun j => (c i (bits Fin.val j)).val
def Hd.pt (y : Hd cap) (st : Stmt) : Pt := .first st y.σ y.x.F.layout (comList y.f.1)
  (List.ofFn fun i : Fin 11 => numb y.x.F.at' (y.f.2.1.1 ⟨i, trivial⟩)) (byProduct fun e => numb maskNo (y.f.2.2 e))
structure Hd2 (cap : ℕ) : Type 1 extends Hd cap where
  (h₁ : ℕ) (α β : Fin 4 → K)
/-- A known leaf with the commitment c. -/
def pickLeaf (T : Tb cap) (σ : Word 128) (i : Fin 11) (j : Idx (G.n i)) (c : Word 256) : Option (Word 128 × Fin (2 ^ cap)) :=
  if h : ∃ y : Word 128 × Fin (2 ^ cap), T (.leaf σ (leafNode i (index j)) y.1) = some y.2 ∧ word 256 y.2 = c then some h.choose else none
def seedOf : Option (Word 128 × Fin (2 ^ cap)) → Word 128 | some y => y.1 | none => 0
def ansOf : Option (Word 128 × Fin (2 ^ cap)) → Fin (2 ^ cap) | some y => y.2 | none => 0
namespace Hd
variable (T : Tb cap) (y : Hd cap)
def seeds : y.x.S.Leaves y.x.S.Seed := fun i j => seedOf (pickLeaf T y.σ i j (y.f.1 i j))
def tapes : y.x.S.Tapes := fun i j => y.x.tapeOf i (ansOf (pickLeaf T y.σ i j (y.f.1 i j)))
def P : Set (Point y.x.S) := points y.x.F.fresh (fill T) y.σ y.f (y.seeds T) (y.tapes T) fun i j => (pickLeaf T y.σ i j (y.f.1 i j)).isSome
end Hd
def Hd2.A (T : Tb cap) (y : Hd2 cap) : Set (Point y.x.S) :=
  Rel.passLine (S := y.x.S) y.x.L.rel y.x.s () (y.P T) (y.x.matrix (fill T) y.h₁) y.α y.β
def isFirst : Pt → Prop | .first .. => True | _ => False

/-- `Known T x st`: on the table T, the first hash covers the statement x by st. -/
structure Kit (cap : ℕ) where
  (big N : ℕ) (Known : Tb cap → Item cap → Stmt → Prop)
namespace Kit
variable (κ : Kit cap)
def lines (h : ℕ) : List Pt := .line h 0 0 :: ((List.range 4 ×ˢ List.range κ.big).filter (· ≠ (0, 0))).map fun p => .line h p.1 p.2
def chis (h : ℕ) : List Pt := .weight h 0 :: ((List.range κ.big).filter (· ≠ 0)).map (.weight h)
def cell : Pt → List Pt
  | .first st σ l a b c => st.points ++ labelPts σ l.headI.1 ++ [.first st σ l a b c]
  | .line h r i => if r < 4 ∧ i < κ.big then κ.lines h else [.line h r i]
  | .second h α β => κ.lines h ++ [.second h α β]
  | .weight h i => if i < κ.big then κ.chis h else [.weight h i]
  | .third h a => κ.chis h ++ [.third h a]
  | z => [z]
variable (T : Tb cap)
def Start (y : Hd cap) (h : ℕ) : Prop := ∃ st v, κ.Known T y.x st ∧ T (y.pt st) = some v ∧ v.val % 2 ^ 256 = h
/-- Before message r: the digest, the challenge that waits for its answer, and the pairs so far. -/
def Pre : ℕ → Hd2 cap → ℕ → K → Talk → Prop
  | 0, y, h, c, l => κ.Start T y.toHd y.h₁ ∧ (∃ v, T (.second y.h₁ (words y.α) (words y.β)) = some v ∧ v.val % 2 ^ 256 = h) ∧ c = 0 ∧ l = []
  | r + 1, y, h, c, l => ∃ h' c' a l' v, Pre r y h' c' l' ∧ r < y.x.more ∧ Fit y.x.z r a ∧ T (.inner h' (sent y.x.z r a)) = some v ∧
      field v 128 256 = h ∧ Gf.ofWord (field v 0 128) = c ∧ l = (c', a) :: l'
/-- The chain is read in T, and the lucky answer in g. -/
inductive At (g : Full cap) : Pt → Prop
  | line {y h} : κ.Start T y h → Rel.LuckyLine (S := y.x.S) y.x.L.rel y.x.s () (y.P T) (y.x.matrix g h) → At g (.line h 0 0)
  | inner {r y h c l a} : κ.Pre T r y h c l → Fit y.x.z r a → Rel.Doom.LuckyAsk (S := y.x.S) y.x.L.doom y.x.s () (y.A T) ((c, a) :: l)
      (Gf.ofWord (field (g (.inner h (sent y.x.z r a))) 0 128)) → At g (.inner h (sent y.x.z r a))
  | chi {y h c l} : κ.Pre T y.x.more y h c l → Rel.LuckyChi (S := y.x.S) y.x.L.rel y.x.s () (y.A T) ((c, (0 : Fin 2 → K)) :: l) (y.x.weights g h) →
      At g (.weight h 0)
  | last {y h c l a a0 v i} : κ.Pre T y.x.more y h c l → T (.third h (Gf.word a0 :: words a)) = some v →
      field (g (.last (v.val % 2 ^ 256) i)) 128 9 = 0 → LuckyLast (y.A T) (Rel.batch (S := y.x.S) y.x.L.rel y.x.s () ((c, (0 : Fin 2 → K)) :: l)
        (y.x.weights (fill T) h)) a a0 (bits spotNo (g (.last (v.val % 2 ^ 256) i))) → At g (.last (v.val % 2 ^ 256) i)
def Luck : Prop := ∃ z, T z ≠ none ∧ κ.At T (fill T) z
def Few : Prop := {z | isFirst z ∧ T z ≠ none}.encard ≤ κ.N
def game : Game (Ans cap) Dg := { links cap with cell := κ.cell, Won := fun T => κ.Few T ∧ κ.Luck T }
def Ready : Prop := ∀ z, T z ≠ none → ∀ x ∈ κ.cell z, T x ≠ none
structure Fine : Prop where
  pos : 0 < κ.big
  good : ∀ T x st, κ.Known T x st → x.Good κ.big
  unique : ∀ T x x' st, ¬ (links cap).Clash T → κ.Known T x st → κ.Known T x' st → x.F.layout = x'.F.layout → x = x'
  back : ∀ T T' x st, (links cap).Quiet st.names T T' → (∀ z ∈ st.points, T z ≠ none) → κ.Known T' x st → κ.Known T x st

variable {κ T} {T' : Tb cap} {x x' : Hd cap} {y y' : Hd2 cap} {h : ℕ} {c c' : K} {l l' : Talk} {r r' : ℕ}
theorem mem_lines {r i} (a : r < 4) (b : i < κ.big) : .line h r i ∈ κ.lines h := by
  by_cases e : (r, i) = (0, 0)
  · cases e; exact .head _
  · exact .tail _ (List.mem_map.2 ⟨(r, i), List.mem_filter.2 ⟨by simp [a, b], decide_eq_true e⟩, rfl⟩)
theorem mem_chis {i} (b : i < κ.big) : .weight h i ∈ κ.chis h := by
  by_cases e : i = 0
  · cases e; exact .head _
  · exact .tail _ (List.mem_map.2 ⟨i, by simpa [b] using e, rfl⟩)
theorem Pre.start (a : κ.Pre T r y h c l) : κ.Start T y.toHd y.h₁ ∧ T (.second y.h₁ (words y.α) (words y.β)) ≠ none := by
  induction r generalizing h c l with
  | zero => obtain ⟨a, ⟨_, b, -⟩, -⟩ := a; exact ⟨a, known b⟩
  | succ r ih => obtain ⟨_, _, _, _, _, a, -⟩ := a; exact ih a
theorem Pre.shaped (a : κ.Pre T r y h c l) : l.length = r ∧ Lists.Shaped (z := y.x.z) l := by
  induction r generalizing h c l with
  | zero => obtain ⟨-, -, -, rfl⟩ := a; exact ⟨rfl, trivial⟩
  | succ r ih =>
    obtain ⟨_, _, _, _, _, a, -, b, -, -, -, rfl⟩ := a
    exact ⟨congrArg (· + 1) (ih a).1, (ih a).1.symm ▸ b, (ih a).2⟩

/-! ## Without a clash, a digest names its chain -/
theorem same_pt (c : ¬ (links cap).Clash T) {z z' : Pt} {v v' d} (a : T z = some v) (a' : T z' = some v')
    (b : head z v = some d) (b' : head z' v' = some d) : z = z' :=
  by_contra fun n => c ⟨z, z', d, n, ⟨v, a, b⟩, ⟨v', a', b'⟩⟩
theorem getElem?_flat {α β : Type} {n : ℕ} (f : α → List β) (hf : ∀ a, (f a).length = n) (l : List α) (a : ℕ) {b : ℕ} (hb : b < n) :
    (l.flatMap f)[n * a + b]? = l[a]?.bind fun x => (f x)[b]? := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    cases a with
    | zero => simp [List.getElem?_append_left (hf x ▸ hb)]
    | succ a => rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith), hf, show n * (a + 1) + b - n = n * a + b by
        rw [mul_add]; omega, ih]; rfl
end Kit
theorem gn (i : Fin 11) : G.n i = 10 := by simp [Crt.depth]
theorem index_lt {i : Fin 11} (j : Idx (G.n i)) : index j < 2048 :=
  numb_lt (n := 11) Fin.val_injective _ fun k => k.2.trans_eq (by rw [gn])
theorem bits_index {n : ℕ} (j : Idx n) : bits Fin.val (index j) = j := bits_numb Fin.val_injective j
theorem comList_get (c : G.Leaves (Word 256)) (i : Fin 11) (j) : (comList c)[2048 * i.val + index j]? = some (c i j).val := by
  rw [comList, Kit.getElem?_flat _ (fun _ => by simp) _ _ (index_lt j)]
  simp [index_lt j, bits_index]
theorem padNo_lt {z : Size} (a : z.Pad) : padNo a + (a.1.size - a.2) ≤ pads z := by
  have m := z.count.2.2.2.2 a.1
  have := List.sum_take_succ (z.steps.map (·.size)) (z.steps.idxOf a.1) (by simpa using List.idxOf_lt_length_of_mem m)
  have b := (List.take_sublist (z.steps.idxOf a.1 + 1) (z.steps.map (·.size))).sum_le_sum (by simp)
  simp only [List.getElem_map, List.getElem_idxOf] at this
  have := a.2.2
  simp only [padNo, pads, List.map_take]; omega
theorem padNo_inj {z : Size} : Injective (padNo (z := z)) := by
  have key (a b : z.Pad) (h : z.steps.idxOf a.1 < z.steps.idxOf b.1) : padNo a < padNo b := by
    have m := z.count.2.2.2.2 a.1
    have := List.sum_take_succ (z.steps.map (·.size)) (z.steps.idxOf a.1) (by simpa using List.idxOf_lt_length_of_mem m)
    have c := (List.take_sublist_take_left (l := z.steps.map (·.size)) (Nat.succ_le_of_lt h)).sum_le_sum (by simp)
    simp only [List.getElem_map, List.getElem_idxOf] at this
    have := a.2.2
    simp only [padNo, List.map_take, Nat.succ_eq_add_one] at c ⊢; omega
  rintro ⟨a, i⟩ ⟨b, j⟩ e
  rcases lt_trichotomy (z.steps.idxOf a) (z.steps.idxOf b) with h | h | h
  · exact ((key ⟨a, i⟩ ⟨b, j⟩ h).ne e).elim
  · cases (List.idxOf_inj (z.count.2.2.2.2 a)).1 h
    exact congrArg _ (Fin.ext (Nat.add_left_cancel e))
  · exact ((key ⟨b, j⟩ ⟨a, i⟩ h).ne' e).elim
theorem padNo_lt' {z : Size} (a : z.Pad) : padNo a < pads z := by have := padNo_lt a; have := a.2.2; omega
theorem maskNo_inj {T : Type} [Fintype T] {z : Size} : Injective (maskNo (T := T) (z := z)) := by
  rintro ((a | a) | a) ((b | b) | b) e <;> simp only [maskNo] at e <;>
    first | (congr; exact Fin.ext (by omega)) | (congr; exact padNo_inj (by omega)) | (have := padNo_lt' a; omega) |
      (have := padNo_lt' b; omega) | (have := a.2; have := b.2; simp only [shape] at *; omega)
theorem at_inj {T R J W : Type} [Fintype T] {z : Size} {L : Lists K (Empty ⊕ T) R J W z} (F : Form cap L) : Injective F.at' :=
  fun _ _ e => F.wit.injective (Fin.ext e)
theorem Hd.pt_inj {x : Item cap} {σ σ' f f' st st'} (e : Hd.pt ⟨x, σ, f⟩ st = Hd.pt ⟨x, σ', f'⟩ st') : σ = σ' ∧ f = f' := by
  simp only [Hd.pt, Pt.first.injEq] at e
  obtain ⟨-, a, -, b, c, d⟩ := e
  refine ⟨Fin.ext a, Prod.ext (funext₂ fun i j => Fin.ext ?_) (Prod.ext (Prod.ext (funext fun i => ?_) ?_) (funext fun k => ?_))⟩
  · have := comList_get f.1 i j
    rw [b, comList_get] at this; exact (Option.some.inj this).symm
  · exact numb_injective (at_inj x.F) (congrFun (List.ofFn_injective c) i.1)
  · exact funext₂ fun _ p => (p.2 trivial).elim
  · simpa using numb_injective maskNo_inj (congrFun (List.ofFn_injective d) (finSigmaFinEquiv k))
namespace Kit
variable {κ : Kit cap} {T T' : Tb cap} {x x' : Hd cap} {y y' : Hd2 cap} {h : ℕ} {c c' : K} {l l' : Talk} {r r' : ℕ} (k : κ.Fine)
include k
theorem Start.unique (n : ¬ (links cap).Clash T) (a : κ.Start T x h) (a' : κ.Start T x' h) : x = x' := by
  obtain ⟨st, v, a, b, rfl⟩ := a; obtain ⟨st', v', a', b', e⟩ := a'
  have p := same_pt n b b' rfl (congrArg (some ∘ Sum.inl) e)
  obtain ⟨x, σ, f⟩ := x; obtain ⟨x', σ', f'⟩ := x'
  have q := p
  simp only [Hd.pt, Pt.first.injEq] at q
  obtain ⟨rfl, -, q, -⟩ := q
  cases k.unique T x x' st n a a' q
  obtain ⟨rfl, rfl⟩ := Hd.pt_inj p; rfl
theorem Pre.unique (n : ¬ (links cap).Clash T) (a : κ.Pre T r y h c l) (a' : κ.Pre T r' y' h c' l') :
    r = r' ∧ y = y' ∧ c = c' ∧ l = l' := by
  induction r generalizing r' h c c' l l' with
  | zero =>
    obtain ⟨a, ⟨v, b, rfl⟩, rfl, rfl⟩ := a
    cases r' with
    | succ r' => obtain ⟨_, _, _, _, _, -, -, -, d, e, -⟩ := a'; cases same_pt n b d rfl (congrArg (some ∘ Sum.inl) e)
    | zero =>
      obtain ⟨a', ⟨v', b', e⟩, rfl, rfl⟩ := a'
      have e := same_pt n b b' rfl (congrArg (some ∘ Sum.inl) e)
      obtain ⟨x, h, α, β⟩ := y; obtain ⟨x', h', α', β'⟩ := y'
      simp only [Pt.second.injEq] at e
      obtain ⟨rfl, e, e'⟩ := e
      cases words_inj e; cases words_inj e'; cases a.unique k n a'
      exact ⟨rfl, rfl, rfl, rfl⟩
  | succ r ih =>
    obtain ⟨h₁, c₁, m, l, v, a, -, f, b, rfl, rfl, rfl⟩ := a
    cases r' with
    | zero => obtain ⟨-, ⟨_, d, e⟩, -⟩ := a'; cases same_pt n b d rfl (congrArg (some ∘ Sum.inl) e)
    | succ r' =>
      obtain ⟨h₁', c₁', m', l', v', a', -, f', b', e, rfl, rfl⟩ := a'
      have e := same_pt n b b' rfl (congrArg (some ∘ Sum.inl) e)
      simp only [Pt.inner.injEq] at e
      obtain ⟨rfl, e₂⟩ := e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih a a'
      cases sent_inj f f' e₂
      cases b.symm.trans b'
      exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Quiet growth brings no new chain -/
variable {B : Finset Dg}
omit k in
theorem back (q : (links cap).Quiet B T T') {z : Pt} {v d} (m : d ∈ B) (a : T' z = some v) (b : head z v = some d) : T z = some v :=
  (old q.1 ((q.has m).1 ⟨v, a, b⟩).ne_none).symm.trans a
theorem Start.back (rd : κ.Ready T) (q : (links cap).Quiet B T T') (m : .inl h ∈ B) (a : κ.Start T' x h) : κ.Start T x h := by
  obtain ⟨st, v, a, b, rfl⟩ := a
  have b' := Kit.back q m b rfl
  exact ⟨st, v, k.back _ _ _ _ (q.names (known b')) (fun z hz => rd _ (known b') z (by simp [cell, Hd.pt, hz])) a, b', rfl⟩
theorem Pre.back (rd : κ.Ready T) (q : (links cap).Quiet B T T') (m : .inl h ∈ B) (a : κ.Pre T' r y h c l) : κ.Pre T r y h c l := by
  induction r generalizing h c l B with
  | zero =>
    obtain ⟨a, ⟨v, b, rfl⟩, e⟩ := a
    have d := Kit.back q m b rfl
    exact ⟨a.back k rd (q.names (known d)) (Finset.mem_singleton_self _), ⟨v, d, rfl⟩, e⟩
  | succ r ih =>
    obtain ⟨h₁, c₁, a, l, v, p, s, f, b, rfl, e⟩ := a
    have d := Kit.back q m b rfl
    exact ⟨h₁, c₁, a, l, v, ih (q.names (known d)) (Finset.mem_singleton_self _) p, s, f, d, rfl, e⟩
omit k in
/-- The sets of points of known first messages are unchanged. -/
def Still (T T' : Tb cap) : Prop := ∀ (y : Hd cap) st, T (y.pt st) ≠ none → y.P T' = y.P T
theorem Start.good (a : κ.Start T x h) : x.x.Good κ.big := let ⟨_, _, a, _⟩ := a; k.good _ _ _ a
omit k in
theorem matrix_congr {x : Item cap} (gd : x.Good κ.big) {g g' : Full cap} (e : ∀ z ∈ κ.lines h, g z = g' z) : x.matrix g h = x.matrix g' h :=
  funext₂ fun r j => by rw [Item.matrix, e _ (mem_lines r.2 (gd.col_lt j))]; rfl
omit k in
theorem weights_congr {x : Item cap} (gd : x.Good κ.big) {g g' : Full cap} (e : ∀ z ∈ κ.chis h, g z = g' z) : x.weights g h = x.weights g' h :=
  funext fun j => by rw [Item.weights, e _ (mem_chis (gd.con_lt j))]; rfl
theorem Pre.A (rd : κ.Ready T) (g : Grows T T') (s : Still T T') (a : κ.Pre T r y h c l) : y.A T' = y.A T := by
  obtain ⟨⟨st, v, p, b, -⟩, d⟩ := a.start
  rw [Hd2.A, s _ _ (known b), matrix_congr (k.good _ _ _ p) fun z m => fill_old g (rd _ d z (List.mem_append_left _ m))]; rfl
theorem At.back (rd : κ.Ready T) (s : Still T T') {z g} (q : (links cap).Quiet (names z) T T') (a : κ.At T' g z) : κ.At T g z := by
  cases a with
  | line a b =>
    have a' := a.back k rd q (by simp [names])
    obtain ⟨_, _, -, d, -⟩ := id a'
    exact .line a' (s _ _ (known d) ▸ b)
  | inner a f b =>
    have a' := a.back k rd q (Finset.mem_singleton_self _)
    exact .inner a' f (a'.A k rd q.1 s ▸ b)
  | chi a b =>
    have a' := a.back k rd q (by simp [names])
    exact .chi a' (a'.A k rd q.1 s ▸ b)
  | last a d e b =>
    have d' := Kit.back q (Finset.mem_singleton_self _) d rfl
    have a' := a.back k rd (q.names (known d')) (Finset.mem_singleton_self _)
    rw [a'.A k rd q.1 s, weights_congr (a'.start.1.good k) fun z m => fill_old q.1 (rd _ (known d') z (List.mem_append_left _ m))] at b
    exact .last a' d' e b
theorem At.congr {z g g'} (e : ∀ x ∈ κ.cell z, g x = g' x) (a : κ.At T g z) : κ.At T g' z := by
  cases a with
  | line a b => exact .line a (matrix_congr (a.good k) (fun z m => e z (by simpa [cell, k.pos] using m)) ▸ b)
  | inner a f b => exact .inner a f (e _ (.head _) ▸ b)
  | chi a b => exact .chi a (weights_congr (a.start.1.good k) (fun z m => e z (by simpa [cell, k.pos] using m)) ▸ b)
  | last a d p b => exact .last a d (e _ (.head _) ▸ p) (e _ (.head _) ▸ b)
end Kit
end Vrf.Transparency.Bytes

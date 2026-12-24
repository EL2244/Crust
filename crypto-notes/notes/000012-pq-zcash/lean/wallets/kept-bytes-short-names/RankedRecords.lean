/- An abstract ledger with dealt names (Lemmas 16 and 17). Ranks p : Nat order the records on chain. -/
namespace Cells
inductive Loc | wide (a i : Nat) | cell (n : Nat) | absent deriving DecidableEq
structure L where
  loc : Nat → Loc          -- where record p was written
  wid : Nat → Nat          -- writer identity of record p
  filled : Nat → Bool      -- final status: filled or null
  row : Nat → Nat          -- dealt name of rank p
  dec : Nat → Nat → Nat    -- pointer that id decodes at p; arbitrary unless id wrote p and p is filled
/-- Own t n id: derived from filled records of rank below t, by entry (a record not at a cell, written by id) or hop (a record at a cell that id owns). -/
inductive Own (l : L) (t : Nat) : Nat → Nat → Prop
  | entry (p id) : p < t → (∀ n, l.loc p ≠ .cell n) → l.wid p = id → l.filled p = true → Own l t (l.dec id p) id
  | hop (p n id) : p < t → Own l t n id → l.loc p = .cell n → l.filled p = true → Own l t (l.dec id p) id
structure Valid (l : L) : Prop where
  rowInj : ∀ p q, l.row p = l.row q → p = q
  fill : ∀ p, l.filled p = true → l.dec (l.wid p) p = l.row p
  write : ∀ p n, l.loc p = .cell n → Own l p n (l.wid p)
theorem own_src (l : L) (v : Valid l) : ∀ t n id, Own l t n id → ∃ p, p < t ∧ l.row p = n ∧ l.wid p = id := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro n id h
    induction h with
    | entry p id hp _ hw hf => exact ⟨p, hp, by rw [← hw, v.fill p hf], hw⟩
    | hop p n id hp _ hl hf ih2 =>
      obtain ⟨q, _, hq, hqw⟩ := ih2
      obtain ⟨r, _, hr, hrw⟩ := ih p hp n _ (v.write p n hl)
      have : q = r := v.rowInj _ _ (by rw [hq, hr])
      have hw : l.wid p = id := by rw [← hrw, ← this, hqw]
      exact ⟨p, hp, by rw [← hw, v.fill p hf], hw⟩
/-- a name has one owner, at all times. -/
theorem own_fun (l : L) (v : Valid l) {t s n a b} (h1 : Own l t n a) (h2 : Own l s n b) : a = b := by
  obtain ⟨p, _, hp, ha⟩ := own_src l v _ _ _ h1
  obtain ⟨q, _, hq, hb⟩ := own_src l v _ _ _ h2
  have := v.rowInj p q (by rw [hp, hq]); rw [← ha, ← hb, this]
/-- a record written at an owned cell has that owner as writer. -/
theorem read_own (l : L) (v : Valid l) {t n a p} (h : Own l t n a) (hl : l.loc p = .cell n) : l.wid p = a :=
  own_fun l v (v.write p n hl) h
def nxt (l : L) (a p : Nat) : Option Nat := if l.filled p then some (l.dec a p) else none
def at' (a i : Nat) : Option Nat → Loc | none => .wide a i | some n => .cell n
/-- Walk a i fr ps: a walk of identity a at ordinal i, with pending name fr; ps = ranks passed (newest first). -/
inductive Walk (l : L) (a : Nat) : Nat → Option Nat → List Nat → Prop
  | init : Walk l a 0 none []
  | hit (i fr ps p) : Walk l a i fr ps → l.loc p = at' a i fr → Walk l a (i+1) (nxt l a p) (p :: ps)
  | expire (i n ps) : Walk l a i (some n) ps → (∀ p, l.loc p ≠ .cell n) → Walk l a i none ps
def Once (l : L) : Prop := ∀ p q a i fr, l.loc p = at' a i fr → l.loc q = at' a i fr → p = q
def head (l : L) (a : Nat) : List Nat → Option Nat | [] => none | p :: _ => nxt l a p
theorem walk_shape {l a i fr ps} (h : Walk l a i fr ps) : ps.length = i ∧
    (fr = head l a ps ∨ (fr = none ∧ ∃ n, head l a ps = some n ∧ ∀ p, l.loc p ≠ .cell n)) := by
  induction h with
  | init => exact ⟨rfl, .inl rfl⟩
  | hit i fr ps p _ _ ih => exact ⟨by simp [ih.1], .inl rfl⟩
  | expire i n ps _ hn ih =>
    refine ⟨ih.1, .inr ⟨rfl, n, ?_, hn⟩⟩
    rcases ih.2 with h | ⟨h, _⟩
    · exact h.symm
    · cases h
theorem step_unique {l a i f1 f2 ps p q} (o : Once l)
    (h1 : Walk l a i f1 ps) (h2 : Walk l a i f2 ps) (e1 : l.loc p = at' a i f1) (e2 : l.loc q = at' a i f2) : p = q := by
  rcases (walk_shape h1).2 with x | ⟨x, n, hn, hx⟩ <;> rcases (walk_shape h2).2 with y | ⟨y, m, hm, hy⟩
  · rw [x] at e1; rw [y] at e2; exact o _ _ _ _ _ e1 e2
  · rw [x, hm] at e1; exact (hy p e1).elim
  · rw [y, hn] at e2; exact (hx q e2).elim
  · rw [x] at e1; rw [y] at e2; exact o _ _ _ _ _ e1 e2
theorem inv_succ {l a i fr ps} (h : Walk l a (i+1) fr ps) :
    ∃ p r f, ps = p :: r ∧ Walk l a i f r ∧ l.loc p = at' a i f := by
  generalize hk : i + 1 = k at h
  induction h with
  | init => cases hk
  | hit j f r p hw hl _ => cases hk; exact ⟨p, r, f, rfl, hw, hl⟩
  | expire j n r _ _ ih => exact ih hk
/-- the walk of an account is a function of the ledger. -/
theorem walk_fun {l a} (o : Once l) : ∀ i f1 f2 p1 p2, Walk l a i f1 p1 → Walk l a i f2 p2 → p1 = p2 := by
  intro i
  induction i with
  | zero => intro _ _ p1 p2 h1 h2
            rw [List.length_eq_zero_iff.mp (walk_shape h1).1, List.length_eq_zero_iff.mp (walk_shape h2).1]
  | succ i ih =>
    intro _ _ _ _ h1 h2
    obtain ⟨p, r, f, rfl, w1, e1⟩ := inv_succ h1
    obtain ⟨q, s, g, rfl, w2, e2⟩ := inv_succ h2
    have := ih _ _ _ _ w1 w2; subst this
    rw [step_unique o w1 w2 e1 e2]
/-- a spend of a with ordinal i at rank p -/
def Spend (l : L) (a i p : Nat) : Prop := ∃ fr ps, Walk l a i fr ps ∧ l.loc p = at' a i fr
theorem once_per_ordinal {l a i p q} (o : Once l) (h1 : Spend l a i p) (h2 : Spend l a i q) : p = q := by
  obtain ⟨f, r, w1, e1⟩ := h1; obtain ⟨g, s, w2, e2⟩ := h2
  have := walk_fun o _ _ _ _ _ w1 w2; subst this; exact step_unique o w1 w2 e1 e2
/-- a walk at ordinal k has passed every spend of smaller ordinal. -/
theorem all_counted {l a} (o : Once l) : ∀ k fr ps, Walk l a k fr ps → ∀ i p, i < k → Spend l a i p → p ∈ ps := by
  intro k
  induction k with
  | zero => intro _ _ _ i _ h; cases h
  | succ k ih =>
    intro fr ps h i p hi hs
    obtain ⟨q, r, f, rfl, w, e⟩ := inv_succ h
    by_cases c : i = k
    · subst c; rw [once_per_ordinal o hs ⟨f, r, w, e⟩]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih f r w i p (by omega) hs)
/-- every passed record has writer a, and a pending cell is the name of a record written by a (wide places bind a). -/
theorem passed_own {l a} (v : Valid l) (wb : ∀ p a i, l.loc p = .wide a i → l.wid p = a) :
    ∀ i fr ps, Walk l a i fr ps → (∀ p, p ∈ ps → l.wid p = a) ∧ (∀ n, fr = some n → ∃ q, l.row q = n ∧ l.wid q = a) := by
  intro i fr ps h
  induction h with
  | init => exact ⟨(by intro p h; cases h), (by intro n h; cases h)⟩
  | expire i n ps _ _ ih => exact ⟨ih.1, by intro n h; cases h⟩
  | hit i fr ps p _ hl ih =>
    have hw : l.wid p = a := by
      cases fr with
      | none => exact wb p a i hl
      | some n =>
        obtain ⟨q, hq, hqa⟩ := ih.2 n rfl
        obtain ⟨r, _, hr, hra⟩ := own_src l v _ _ _ (v.write p n hl)
        rw [← hra, ← v.rowInj q r (by rw [hq, hr]), hqa]
    refine ⟨?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hw; exact ih.1 x hx
    · intro n hn; unfold nxt at hn
      by_cases hf : l.filled p = true
      · simp [hf] at hn; exact ⟨p, by rw [← v.fill p hf, hw, hn], hw⟩
      · simp [hf] at hn
/-- (H6): a filled record has a location, and a record at a wide location is a spend. -/
structure Placed (l : L) : Prop where
  located : ∀ p, l.filled p = true → (∃ n, l.loc p = .cell n) ∨ ∃ a i, l.loc p = .wide a i
  onWalk : ∀ p a i, l.loc p = .wide a i → Spend l a i p
/-- an owned name is the pending name of a walk of its owner. -/
theorem own_walk {l t n a} (wb : ∀ p a i, l.loc p = .wide a i → l.wid p = a) (pl : Placed l) (h : Own l t n a) :
    ∃ i ps, Walk l a i (some n) ps := by
  induction h with
  | entry p id _ hn hw hf =>
    rcases pl.located p hf with ⟨n, h⟩ | ⟨b, i, h⟩
    · exact (hn n h).elim
    · have hb : b = id := by rw [← wb p b i h, hw]
      subst hb
      obtain ⟨fr, ps, w, e⟩ := pl.onWalk p b i h
      have := Walk.hit i fr ps p w e
      simp only [nxt, hf, if_true] at this
      exact ⟨_, _, this⟩
  | hop p n id _ _ hl hf ih =>
    obtain ⟨i, ps, w⟩ := ih
    have := Walk.hit i (some n) ps p w hl
    simp only [nxt, hf, if_true] at this
    exact ⟨_, _, this⟩
/-- every record with a location is a spend of its writer. -/
theorem located_spend {l} (w3 : ∀ p n, l.loc p = .cell n → Own l p n (l.wid p))
    (wb : ∀ p a i, l.loc p = .wide a i → l.wid p = a) (pl : Placed l) (p : Nat)
    (h : (∃ n, l.loc p = .cell n) ∨ ∃ a i, l.loc p = .wide a i) : ∃ i, Spend l (l.wid p) i p := by
  rcases h with ⟨n, h⟩ | ⟨a, i, h⟩
  · obtain ⟨i, ps, w⟩ := own_walk wb pl (w3 p n h)
    exact ⟨i, some n, ps, w, h⟩
  · rw [wb p a i h]; exact ⟨i, pl.onWalk p a i h⟩
/-- one pass of the three-server shuffle that deals names in dealing.py: the XOR of the new shares is the XOR of the old shares permuted by pi, for any masks R, R'. -/
theorem pass (x1 x2 x3 R R' y1 y2 y3 pi : Nat → Nat)
    (r1 : ∀ j, y1 j = (x1 (pi j) ^^^ x2 (pi j)) ^^^ R' j) (r2 : ∀ j, y2 j = R j)
    (r3 : ∀ j, y3 j = (x3 (pi j) ^^^ R' j) ^^^ R j) (j : Nat) :
    (y1 j ^^^ y2 j) ^^^ y3 j = (x1 (pi j) ^^^ x2 (pi j)) ^^^ x3 (pi j) := by
  rw [r1, r2, r3]; apply Nat.eq_of_testBit_eq; intro b; simp only [Nat.testBit_xor]
  cases (x1 (pi j)).testBit b <;> cases (x2 (pi j)).testBit b <;> cases (x3 (pi j)).testBit b <;>
  cases (R j).testBit b <;> cases (R' j).testBit b <;> rfl
end Cells
#print axioms Cells.own_src
#print axioms Cells.own_fun
#print axioms Cells.read_own
#print axioms Cells.walk_fun
#print axioms Cells.all_counted
#print axioms Cells.once_per_ordinal
#print axioms Cells.passed_own
#print axioms Cells.located_spend
#print axioms Cells.pass

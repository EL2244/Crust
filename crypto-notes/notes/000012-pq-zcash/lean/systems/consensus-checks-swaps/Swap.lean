import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
/-! The swap given witnesses: Lemmas 3 to 5 and Theorem 6(a). A word is replaced by what it opens to, which is what
extraction gives outside a collision. Tags and the readings of foreign transactions are arbitrary. -/
namespace Swap
open Finset Classical
/-- The opening of d. The field rest stands for its other inputs: the network, the beacon and the salts. -/
structure Deal (A T : Type) where (e h : ℕ) (asset val : Bool → ℕ) (tag : Bool → T) (who : Bool → A) (rest : ℕ)
inductive Out (A T : Type) | plain (owner : A) (asset v : ℕ) | void | leg (d : Deal A T) (i : Bool)
/-- Included transactions S and deposits P, with rule (U). -/
structure Chain (A T W D : Type) where
  E : ℕ
  S : Finset W
  height : W → ℕ
  tag : W → T
  fee : W → ℕ
  pub : W → ℕ
  width : W → ℕ
  out : W → ℕ → Out A T
  P : Finset D
  dheight : D → ℕ
  dnote : D → A × ℕ × ℕ
  uniq : ∀ w ∈ S, ∀ x ∈ S, tag w = tag x → height w / E = height x / E → w = x
variable {A T W D : Type} (L : Chain A T W D)
namespace Chain
abbrev Pos (W D : Type) := (Σ _ : W, ℕ) ⊕ D
def pos : Finset (Pos W D) := (L.S.sigma fun w => range (L.width w)).disjSum L.P
def word : Pos W D → Out A T | .inl p => L.out p.1 p.2 | .inr d => .plain (L.dnote d).1 (L.dnote d).2.1 (L.dnote d).2.2
def at' : Pos W D → ℕ | .inl p => L.height p.1 | .inr d => L.dheight d
/-- w took the tag k in epoch e -/
def took (w : W) (k : T) (e : ℕ) : Prop := w ∈ L.S ∧ L.tag w = k ∧ L.height w / L.E = e
def absent (t : ℕ) (k : T) (e : ℕ) : Prop := (e + 1) * L.E ≤ t ∧ ∀ w, ¬ L.took w k e
def passes (w : W) (d : Deal A T) (i : Bool) : Prop := L.height w ≤ d.h ∧ 0 < L.width w ∧ L.out w 0 = .leg d i
/-- The conditions and the status, in the prefix of blocks below height t. -/
def yes (t : ℕ) (d : Deal A T) (i : Bool) : Prop := ∃ w, L.took w (d.tag i) d.e ∧ L.height w < t ∧ L.passes w d i
def no (t : ℕ) (d : Deal A T) (i : Bool) : Prop := (∃ w, L.took w (d.tag i) d.e ∧ L.height w < t ∧ ¬ L.passes w d i) ∨ L.absent t (d.tag i) d.e
def ok (t : ℕ) (d : Deal A T) : Prop := ∀ i, L.yes t d i
def abort (t : ℕ) (d : Deal A T) : Prop := ∃ i, L.no t d i
/-- what an output gives, in asset a -/
def face (a : ℕ) : Out A T → ℕ | .plain _ b v => if b = a then v else 0 | .void => 0 | .leg d i => if d.asset i = a then d.val i else 0
/-- what a claim of it counts -/
noncomputable def worth (t a : ℕ) : Out A T → ℕ | .leg d i => if L.ok t d then face a (.leg d !i) else face a (.leg d i) | o => face a o
def owns (x : A) : Out A T → Prop | .plain y _ _ => y = x | .void => False | .leg d i => d.who i = x
def claimable (t : ℕ) (x : A) (p : Pos W D) : Prop :=
  p ∈ L.pos ∧ L.at' p < t ∧ owns x (L.word p) ∧ ∀ d i, L.word p = .leg d i → L.ok t d ∨ L.abort t d
def isOpen (t : ℕ) (p : Pos W D) : Prop := ∃ d i, L.word p = .leg d i ∧ ¬ L.ok t d ∧ ¬ L.abort t d
end Chain
/-- first epoch, tag of a slot, and the cost by asset that an account reads from a transaction at a slot -/
structure Keys (A T W : Type) where (s0 : A → ℕ) (tag : A → ℕ → ℕ → T) (read : A → ℕ → ℕ → W → ℕ → ℕ)
variable (K : Keys A T W)
inductive Walk (t : ℕ) (x : A) : ℕ → ℕ → (ℕ → ℕ) → Prop
  | start : Walk t x (K.s0 x) 0 fun _ => 0
  | hit {e n c w} : Walk t x e n c → L.took w (K.tag x e n) e → L.height w < t → Walk t x e (n + 1) fun a => c a + K.read x e n w a
  | miss {e n c} : Walk t x e n c → L.absent t (K.tag x e n) e → Walk t x (e + 1) n c
/-- A witness for every included transaction: rules (R1) to (R5), with Leg, Leg claim and Last. -/
structure Witnesses where
  acct : W → A
  n : W → ℕ
  debit : W → ℕ
  asset : W → ℕ
  claims : W → Finset (Chain.Pos W D)
  past : W → ℕ → ℕ
  last : W → ℕ → ℕ
  r1 : ∀ w ∈ L.S, Walk L K (L.height w) (acct w) (L.height w / L.E) (n w) (past w) ∧ L.tag w = K.tag (acct w) (L.height w / L.E) (n w)
  r2 : ∀ w ∈ L.S, (∀ a, K.read (acct w) (L.height w / L.E) (n w) w a = (if a = 0 then L.fee w else 0) + if a = asset w then debit w else 0) ∧ (asset w ≠ 0 → L.pub w = 0)
  r3 : ∀ w ∈ L.S, ∀ p ∈ claims w, L.claimable (L.height w) (acct w) p
  r4 : ∀ w ∈ L.S, ∀ a, past w a + K.read (acct w) (L.height w / L.E) (n w) w a ≤ ∑ p ∈ claims w, L.worth (L.height w) a (L.word p) + last w a
  r5 : ∀ w ∈ L.S, L.pub w + ∑ j ∈ range (L.width w), Chain.face (asset w) (L.out w j) ≤ debit w ∧ ∀ j < L.width w,
    (∀ y b v, L.out w j = .plain y b v → b = asset w) ∧
    ∀ d i, L.out w j = .leg d i → j = 0 ∧ L.took w (d.tag i) d.e ∧ d.who i = acct w ∧ d.asset i = asset w
  rlast : ∀ w ∈ L.S, (∀ a, last w a = 0) ∨ ∃ d i, 0 < L.width w ∧ L.out w 0 = .leg d i ∧ L.yes (L.height w) d (!i) ∧
    (d.e + 1) * L.E ≤ d.h + 1 ∧ ∀ a, last w a = Chain.face a (.leg d !i)
variable {L K}
def Witnesses.cost (R : Witnesses L K) (w : W) (a : ℕ) : ℕ := K.read (R.acct w) (L.height w / L.E) (R.n w) w a

theorem took_eq {w x k e} (a : L.took w k e) (b : L.took x k e) : w = x := L.uniq w a.1 x b.1 (a.2.1.trans b.2.1.symm) (a.2.2.trans b.2.2.symm)
/-- Lemma 4: no condition is both true and false, at any two times -/
theorem excl {t u d} (a : L.ok t d) (b : L.abort u d) : False := by
  obtain ⟨i, ⟨w, p, -, q⟩ | h⟩ := b <;> obtain ⟨x, r, -, s⟩ := a i
  · exact q (took_eq r p ▸ s)
  · exact h.2 x r
theorem ok_mono {t u d} (h : t ≤ u) (a : L.ok t d) : L.ok u d := fun i => let ⟨w, p, q, r⟩ := a i; ⟨w, p, by omega, r⟩
theorem abort_mono {t u d} (h : t ≤ u) : L.abort t d → L.abort u d
  | ⟨i, .inl ⟨w, p, q, r⟩⟩ => ⟨i, .inl ⟨w, p, by omega, r⟩⟩
  | ⟨i, .inr ⟨p, q⟩⟩ => ⟨i, .inr ⟨by omega, q⟩⟩
/-- Lemma 4: every deal is decided once its epoch has ended -/
theorem decided {t} {d : Deal A T} (hE : 0 < L.E) (h : (d.e + 1) * L.E ≤ t) : L.ok t d ∨ L.abort t d := by
  by_contra n; push Not at n
  refine n.1 fun i => ?_
  by_cases q : ∃ w, L.took w (d.tag i) d.e
  · obtain ⟨w, p⟩ := q
    have : L.height w < t := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hE).1 (by rw [p.2.2]; omega)) h
    exact ⟨w, p, this, by by_contra r; exact n.2 ⟨i, .inl ⟨w, p, this, r⟩⟩⟩
  · exact (n.2 ⟨i, .inr ⟨h, fun w p => q ⟨w, p⟩⟩⟩).elim
/-- Lemma 4: and once both tags are taken -/
theorem decided_taken {t} {d : Deal A T} (h : ∀ i, ∃ w, L.took w (d.tag i) d.e ∧ L.height w < t) : L.ok t d ∨ L.abort t d := by
  by_contra n; push Not at n
  exact n.1 fun i => let ⟨w, p, q⟩ := h i; ⟨w, p, q, by by_contra r; exact n.2 ⟨i, .inl ⟨w, p, q, r⟩⟩⟩
theorem claim_mono {t u x p} (h : t ≤ u) (c : L.claimable t x p) : L.claimable u x p ∧ ∀ a, L.worth t a (L.word p) = L.worth u a (L.word p) := by
  refine ⟨⟨c.1, by have := c.2.1; omega, c.2.2.1, fun d i e => (c.2.2.2 d i e).imp (ok_mono h) (abort_mono h)⟩, fun a => ?_⟩
  cases e : L.word p with
  | leg d i =>
    rcases c.2.2.2 d i e with q | q
    · simp [Chain.worth, q, ok_mono h q]
    · simp [Chain.worth, show ¬ L.ok t d from fun r => excl r q, show ¬ L.ok u d from fun r => excl r q]
  | _ => rfl
/-- Lemma 5: one position opens to the leg (d, i) -/
theorem leg_unique (R : Witnesses L K) {p q d i} (hp : p ∈ L.pos) (hq : q ∈ L.pos) (a : L.word p = .leg d i) (b : L.word q = .leg d i) : p = q := by
  rcases p with ⟨w, j⟩ | p <;> rcases q with ⟨x, k⟩ | q <;> simp [Chain.word, Chain.pos] at hp hq a b
  obtain ⟨rfl, c, -⟩ := ((R.r5 w hp.1).2 j hp.2).2 d i a
  obtain ⟨rfl, e, -⟩ := ((R.r5 x hq.1).2 k hq.2).2 d i b
  rw [took_eq c e]
theorem walk_unique {x t e n c} (a : Walk L K t x e n c) : K.s0 x ≤ e ∧ ∀ {u e' n' c'}, Walk L K u x e' n' c' → e + n = e' + n' → e = e' := by
  induction a with
  | start => exact ⟨le_rfl, fun {_ _ _ _} b h => by
      have : ∀ {u e n c}, Walk L K u x e n c → K.s0 x ≤ e := fun b => by induction b <;> omega
      have := this b; omega⟩
  | @hit e n _ _ _ p _ ih => exact ⟨ih.1, fun {_ _ n' _} b h => by
      cases b with
      | start => have := ih.1; omega
      | hit b => exact ih.2 b (by omega)
      | miss b q => obtain rfl := ih.2 b (by omega); obtain rfl : n = n' := by omega
                    exact (q.2 _ p).elim⟩
  | @miss e n _ _ q ih => exact ⟨by have := ih.1; omega, fun {_ _ _ _} b h => by
      cases b with
      | start => have := ih.1; omega
      | @hit _ n' _ _ b p => obtain rfl := ih.2 b (by omega); obtain rfl : n = n' := by omega
                             exact (q.2 _ p).elim
      | miss b => rw [ih.2 b (by omega)]⟩
/-- after a hit at (e, n), every later slot has a larger counter -/
theorem after_hit {x t e n c w} (a : Walk L K t x e n c) (p : L.took w (K.tag x e n) e) {u e' n' c'} (b : Walk L K u x e' n' c') : e + n < e' + n' → n < n' := by
  induction b with
  | start => intro h; have := (walk_unique a).1; omega
  | @hit e' n' _ _ b _ _ ih =>
    intro h
    by_cases q : e + n = e' + n'
    · have := (walk_unique a).2 b q; omega
    · have := ih (by omega); omega
  | @miss e' n' _ b r ih =>
    intro h
    by_cases q : e + n = e' + n'
    · obtain rfl := (walk_unique a).2 b q; obtain rfl : n = n' := by omega
      exact (r.2 _ p).elim
    · exact ih (by omega)
theorem own_hit (R : Witnesses L K) {x t e n c w y} (a : Walk L K t x e n c) (p : L.took w (K.tag x e n) e)
    (hy : y ∈ L.S) (h1 : R.acct y = x) (h2 : R.n y = n) : y = w ∧ L.height y / L.E = e := by
  obtain ⟨b, q⟩ := R.r1 y hy
  rw [h1, h2] at b q
  have py : L.took y (K.tag x (L.height y / L.E) n) (L.height y / L.E) := ⟨hy, q, rfl⟩
  have := after_hit a p b; have := after_hit b py a
  have : L.height y / L.E = e := by omega
  exact ⟨took_eq (this ▸ py) p, this⟩
/-- Lemma 3: an account's transactions have distinct nonces -/
theorem nonce_once (R : Witnesses L K) {y z} (hy : y ∈ L.S) (hz : z ∈ L.S) (a : R.acct y = R.acct z) (n : R.n y = R.n z) : y = z :=
  (own_hit R (R.r1 z hz).1 ⟨hz, (R.r1 z hz).2, rfl⟩ hy a n).1
/-- Lemma 3: each of the account's transactions with a smaller nonce is earlier, its slot is reached, and its cost is counted beyond that slot -/
theorem walk_hits (R : Witnesses L K) {x t e n c y} (h : Walk L K t x e n c) (hy : y ∈ L.S) (h1 : R.acct y = x) (h2 : R.n y < n) :
    L.height y < t ∧ L.height y / L.E ≤ e ∧ ∃ c', Walk L K t x (L.height y / L.E) (R.n y) c' ∧ ∀ a, c' a + R.cost y a ≤ c a := by
  induction h with
  | start => omega
  | miss _ _ ih => obtain ⟨a, b, d⟩ := ih h2; exact ⟨a, by omega, d⟩
  | @hit e n c w b p q ih =>
    by_cases r : R.n y = n
    · obtain ⟨rfl, e1⟩ := own_hit R b p hy h1 r
      exact ⟨q, e1.le, c, by rw [e1, r]; exact b, fun a => by rw [Witnesses.cost, h1, e1, r]⟩
    · obtain ⟨a, b', c', d, f⟩ := ih (by omega)
      exact ⟨a, b', c', d, fun a => (f a).trans (Nat.le_add_right _ _)⟩
/-- Lemma 3: a walk counts the costs of all the account's transactions with smaller nonces -/
theorem walk_counts (R : Witnesses L K) {x t e n c} (a : ℕ) (h : Walk L K t x e n c) :
    ∑ y ∈ L.S.filter fun y => R.acct y = x ∧ R.n y < n, R.cost y a ≤ c a := by
  induction h with
  | start => simp
  | miss _ _ ih => exact ih
  | @hit e n c w b p _ ih =>
    by_cases q : R.acct w = x ∧ R.n w = n
    · have e1 := (own_hit R b p p.1 q.1 q.2).2
      have : (L.S.filter fun y => R.acct y = x ∧ R.n y < n + 1) = insert w (L.S.filter fun y => R.acct y = x ∧ R.n y < n) := by
        ext y; simp only [mem_filter, mem_insert]; constructor
        · rintro ⟨s, u, v⟩
          by_cases r : R.n y = n
          · exact .inl (own_hit R b p s u r).1
          · exact .inr ⟨s, u, by omega⟩
        · rintro (rfl | ⟨s, u, v⟩)
          · exact ⟨p.1, q.1, by omega⟩
          · exact ⟨s, u, by omega⟩
      rw [this, sum_insert (by simp [q.2]), Witnesses.cost, q.1, q.2, e1]; show _ ≤ c a + _; omega
    · refine le_trans (sum_le_sum_of_subset fun y hy => ?_) (ih.trans (Nat.le_add_right _ _))
      obtain ⟨s, u, v⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨s, u, lt_of_le_of_ne (by omega) fun r => q ((own_hit R b p s u r).1 ▸ ⟨u, r⟩)⟩
theorem spent_le (R : Witnesses L K) (hE : 0 < L.E) {t} (ht : ∀ w ∈ L.S, L.height w < t) (x : A) (a : ℕ) :
    ∑ y ∈ L.S.filter fun y => R.acct y = x, R.cost y a ≤ ∑ p ∈ L.pos.filter (L.claimable t x), L.worth t a (L.word p) := by
  rcases (L.S.filter fun y => R.acct y = x).eq_empty_or_nonempty with e | ne
  · simp [e]
  obtain ⟨w, hw, top⟩ := exists_max_image _ R.n ne
  obtain ⟨s, rfl⟩ := mem_filter.1 hw
  obtain ⟨b, q⟩ := R.r1 w s
  have e : (L.S.filter fun y => R.acct y = R.acct w) = insert w (L.S.filter fun y => R.acct y = R.acct w ∧ R.n y < R.n w) := by
    ext y; simp only [mem_filter, mem_insert]; constructor
    · rintro ⟨u, v⟩
      by_cases r : R.n y = R.n w
      · exact .inl (own_hit R b ⟨s, q, rfl⟩ u v r).1
      · exact .inr ⟨u, v, lt_of_le_of_ne (top y (mem_filter.2 ⟨u, v⟩)) r⟩
    · rintro (rfl | ⟨u, v, -⟩) <;> simp [*]
  have h1 := walk_counts R a b; have h2 := R.r4 w s a; have le := (ht w s).le
  have sub : R.claims w ⊆ L.pos.filter (L.claimable t (R.acct w)) := fun p hp => mem_filter.2 ⟨(R.r3 w s p hp).1, (claim_mono le (R.r3 w s p hp)).1⟩
  rw [sum_congr rfl fun p hp => (claim_mono le (R.r3 w s p hp)).2 a] at h2
  rw [e, sum_insert (by simp), Witnesses.cost]
  rcases R.rlast w s with z | ⟨d, i, wd, o, y, dl, z⟩
  · have := sum_le_sum_of_subset (f := fun p => L.worth t a (L.word p)) sub; rw [z] at h2; omega
  · obtain ⟨-, tk, who, -⟩ := ((R.r5 w s).2 0 wd).2 d i o
    have late : L.height w ≤ d.h := by have := (Nat.div_lt_iff_lt_mul hE).1 (show L.height w / L.E < d.e + 1 by rw [tk.2.2]; omega); omega
    have ok : L.ok t d := fun k => by
      by_cases c : k = i
      · exact c ▸ ⟨w, tk, ht w s, late, wd, o⟩
      · obtain ⟨v, p1, p2, p3⟩ := y; exact Bool.eq_not_iff.2 c ▸ ⟨v, p1, by omega, p3⟩
    have mem : (.inl ⟨w, 0⟩ : Chain.Pos W D) ∈ L.pos := by simp [Chain.pos, s, wd]
    have := sum_le_sum_of_subset (f := fun p => L.worth t a (L.word p)) (insert_subset (mem_filter.2 ⟨mem, mem, ht w s,
      by simp [Chain.word, o, Chain.owns, who], fun d' i' e => by simp only [Chain.word, o] at e; cases e; exact .inl ok⟩) sub)
    rw [sum_insert fun c => lt_irrefl _ (R.r3 w s _ c).2.1] at this
    have v : L.worth t a (L.word (.inl ⟨w, 0⟩)) = R.last w a := by simp only [Chain.word, o, Chain.worth, ok, if_true, z]
    omega
/-- with hindsight, each leg funds one note -/
theorem worth_le_face (R : Witnesses L K) (t a : ℕ) : ∑ p ∈ L.pos, L.worth t a (L.word p) ≤ ∑ p ∈ L.pos, Chain.face a (L.word p) := by
  have : ∀ p, ∃ q, p ∈ L.pos → q ∈ L.pos ∧ L.worth t a (L.word p) = Chain.face a (L.word q) ∧
      ((∃ d i, L.word p = .leg d i ∧ L.ok t d ∧ L.word q = .leg d !i) ∨ (¬ (∃ d i, L.word p = .leg d i ∧ L.ok t d) ∧ q = p)) := by
    intro p
    by_cases c : ∃ d i, L.word p = .leg d i ∧ L.ok t d
    · obtain ⟨d, i, e, ok⟩ := c
      obtain ⟨w, tk, -, -, wd, o⟩ := ok !i
      exact ⟨.inl ⟨w, 0⟩, fun _ => ⟨by simp [Chain.pos, tk.1, wd], by rw [e]; simp [Chain.worth, ok, Chain.word, o], .inl ⟨d, i, e, ok, o⟩⟩⟩
    · refine ⟨p, fun h => ⟨h, ?_, .inr ⟨c, rfl⟩⟩⟩
      cases e : L.word p with
      | leg d i => simp [Chain.worth, show ¬ L.ok t d from fun k => c ⟨d, i, e, k⟩]
      | _ => rfl
  choose f hf using this
  rw [sum_congr rfl fun p hp => (hf p hp).2.1, ← sum_image (f := fun q => Chain.face a (L.word q)) (g := f)]
  · exact sum_le_sum_of_subset fun q hq => by obtain ⟨p, hp, rfl⟩ := mem_image.1 hq; exact (hf p hp).1
  · intro p hp q hq e
    rcases (hf p hp).2.2 with ⟨d, i, a1, a2, a3⟩ | ⟨a1, a2⟩ <;> rcases (hf q hq).2.2 with ⟨d', i', b1, b2, b3⟩ | ⟨b1, b2⟩
    · rw [e, b3] at a3; injection a3 with u v; subst u; obtain rfl := Bool.not_inj v; exact leg_unique R hp hq a1 b1
    · exact (b1 ⟨d, !i, by rw [← b2, ← e, a3], a2⟩).elim
    · exact (a1 ⟨d', !i', by rw [← a2, e, b3], b2⟩).elim
    · rw [← a2, e, b2]
/-- Theorem 6(a). At a time t after all transactions, distinct accounts list claims. In each asset a, the fees and exits,
the balances and the open legs add up to at most the deposits. -/
theorem supply (R : Witnesses L K) (hE : 0 < L.E) {t} (ht : ∀ w ∈ L.S, L.height w < t) (N : Finset A) (list : A → Finset (Chain.Pos W D))
    (hl : ∀ x ∈ N, ∀ p ∈ list x, L.claimable t x p) (a : ℕ) :
    ∑ w ∈ L.S, (if a = 0 then L.fee w + L.pub w else 0)
      + ∑ x ∈ N, (∑ p ∈ list x, L.worth t a (L.word p) - ∑ y ∈ L.S.filter fun y => R.acct y = x, R.cost y a)
      + ∑ p ∈ L.pos.filter (L.isOpen t), Chain.face a (L.word p) ≤ ∑ d ∈ L.P, Chain.face a (L.word (.inr d)) := by
  set M := N ∪ L.S.image R.acct
  set own := fun x => L.pos.filter (L.claimable t x)
  set sp := fun x => ∑ y ∈ L.S.filter fun y => R.acct y = x, R.cost y a
  have a1 : ∑ x ∈ N, (∑ p ∈ list x, L.worth t a (L.word p) - sp x) ≤ ∑ x ∈ M, (∑ p ∈ own x, L.worth t a (L.word p) - sp x) :=
    (sum_le_sum fun x hx => Nat.sub_le_sub_right (sum_le_sum_of_subset fun p hp => mem_filter.2 ⟨(hl x hx p hp).1, hl x hx p hp⟩) _).trans
      (sum_le_sum_of_subset subset_union_left)
  have a2 : ∑ x ∈ M, (∑ p ∈ own x, L.worth t a (L.word p) - sp x) + ∑ x ∈ M, sp x = ∑ x ∈ M, ∑ p ∈ own x, L.worth t a (L.word p) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => Nat.sub_add_cancel (spent_le R hE ht x a)
  have a3 : ∑ x ∈ M, sp x = ∑ y ∈ L.S, R.cost y a := sum_fiberwise_of_maps_to (fun y hy => mem_union_right _ (mem_image_of_mem _ hy)) _
  have a4 : ∑ x ∈ M, ∑ p ∈ own x, L.worth t a (L.word p) + ∑ p ∈ L.pos.filter (L.isOpen t), Chain.face a (L.word p) ≤ ∑ p ∈ L.pos, L.worth t a (L.word p) := by
    rw [← sum_biUnion, sum_congr (s₁ := L.pos.filter (L.isOpen t)) rfl (g := fun p => L.worth t a (L.word p)), ← sum_union]
    · exact sum_le_sum_of_subset (union_subset (biUnion_subset.2 fun _ _ => filter_subset _ _) (filter_subset _ _))
    · refine disjoint_left.2 fun p h1 h2 => ?_
      obtain ⟨x, -, h⟩ := mem_biUnion.1 h1; obtain ⟨d, i, e, u, v⟩ := (mem_filter.1 h2).2
      exact ((mem_filter.1 h).2.2.2.2 d i e).elim u v
    · intro p hp; obtain ⟨d, i, e, u, -⟩ := (mem_filter.1 hp).2; simp [e, Chain.worth, u]
    · intro x _ y _ ne; refine disjoint_left.2 fun p h1 h2 => ne ?_
      have u := (mem_filter.1 h1).2.2.2.1; have v := (mem_filter.1 h2).2.2.2.1
      cases e : L.word p <;> simp only [e, Chain.owns] at u v <;> rw [← u, ← v]
  have a5 := worth_le_face R t a
  have a6 : ∑ p ∈ L.pos, Chain.face a (L.word p) = ∑ w ∈ L.S, ∑ j ∈ range (L.width w), Chain.face a (L.out w j) + ∑ d ∈ L.P, Chain.face a (L.word (.inr d)) := by
    rw [Chain.pos, sum_disjSum, sum_sigma]; rfl
  have a7 : ∑ w ∈ L.S, (if a = 0 then L.fee w + L.pub w else 0) + ∑ w ∈ L.S, ∑ j ∈ range (L.width w), Chain.face a (L.out w j) ≤ ∑ w ∈ L.S, R.cost w a := by
    rw [← sum_add_distrib]; refine sum_le_sum fun w hw => ?_
    obtain ⟨c, pb⟩ := R.r2 w hw; obtain ⟨o, k⟩ := R.r5 w hw
    rw [Witnesses.cost, c]
    by_cases q : a = R.asset w
    · rw [← q] at o pb; rw [if_pos q]
      by_cases z : a = 0
      · simp only [if_pos z]; omega
      · simp only [if_neg z]; omega
    · have : ∑ j ∈ range (L.width w), Chain.face a (L.out w j) = 0 := sum_eq_zero fun j hj => by
        obtain ⟨k1, k2⟩ := k j (mem_range.1 hj)
        cases e : L.out w j with
        | plain y b v => simp [Chain.face, k1 y b v e, Ne.symm q]
        | void => rfl
        | leg d i => simp [Chain.face, (k2 d i e).2.2.2, Ne.symm q]
      by_cases z : a = 0
      · rw [this, if_pos z, if_pos z, pb fun r => q (z.trans r.symm)]; omega
      · rw [this, if_neg z]; omega
  simp only [sp] at a1 a2 a3; omega
/-- Theorem 6(b2), the part about values: at any two times, claims of the two legs of a deal take the same branch -/
theorem same_branch {t u x y p q d} (a : L.claimable t x p) (b : L.claimable u y q) (hp : L.word p = .leg d false) (hq : L.word q = .leg d true) :
    x = d.who false ∧ y = d.who true ∧ ((L.ok t d ∧ L.ok u d) ∨ (L.abort t d ∧ L.abort u d ∧ ¬ L.ok t d ∧ ¬ L.ok u d)) := by
  refine ⟨by simpa [hp, Chain.owns, eq_comm] using a.2.2.1, by simpa [hq, Chain.owns, eq_comm] using b.2.2.1, ?_⟩
  rcases a.2.2.2 _ _ hp with c | c <;> rcases b.2.2.2 _ _ hq with e | e
  · exact .inl ⟨c, e⟩
  · exact (excl c e).elim
  · exact (excl e c).elim
  · exact .inr ⟨c, e, fun k => excl k c, fun k => excl k e⟩
/-- Theorem 6(b2): a claim of leg i counts what the partner gave on ok, and what its owner gave on abort -/
theorem payout {t d i a} : (L.ok t d → L.worth t a (.leg d i) = if d.asset (!i) = a then d.val (!i) else 0) ∧
    (L.abort t d → L.worth t a (.leg d i) = if d.asset i = a then d.val i else 0) :=
  ⟨fun h => by simp [Chain.worth, Chain.face, h], fun h => by simp [Chain.worth, Chain.face, show ¬ L.ok t d from fun k => excl k h]⟩

/-! Runs of the model. Alice (false) has 60 of asset 0 and gives 50. Bob (true) has 70 of asset 7, gives it all,
and pays his fee under Last. In the next epoch Alice claims her leg and pays the 70 on. -/
def deal : Deal Bool (Bool × ℕ) := ⟨0, 9, fun i => if i then 7 else 0, fun i => if i then 70 else 50, fun i => (i, 0), id, 0⟩
/-- The transactions are the two legs (some i) and Alice's later payment (none). -/
def chain (S : Finset (Option Bool)) : Chain Bool (Bool × ℕ) (Option Bool) Bool where
  E := 10
  S := S
  height w := w.elim 12 fun i => if i then 2 else 1
  tag w := w.elim (false, 1) fun i => (i, 0)
  fee _ := 1
  pub _ := 0
  width _ := 1
  out w _ := w.elim (.plain true 7 70) (.leg deal)
  P := univ
  dheight _ := 0
  dnote d := if d then (true, 7, 70) else (false, 0, 60)
  uniq := by rintro (_ | _ | _) - (_ | _ | _) - h - <;> simp_all
def keys : Keys Bool (Bool × ℕ) (Option Bool) := ⟨fun _ => 0, fun x _ n => (x, n),
  fun _ _ _ w a => (if a = 0 then 1 else 0) + if a = w.elim 7 deal.asset then w.elim 70 deal.val else 0⟩
theorem took {S} (i : Bool) (h : some i ∈ S) : (chain S).took (some i) (deal.tag i) deal.e := ⟨h, rfl, by cases i <;> simp [chain, deal]⟩
theorem deal_ok {t} (h : 3 ≤ t) : (chain univ).ok t deal :=
  ok_mono h fun i => ⟨_, took i (mem_univ _), by cases i <;> decide, by cases i <;> decide, by cases i <;> decide, rfl⟩
def witnesses : Witnesses (chain univ) keys where
  acct w := w.getD false
  n w := w.elim 1 fun _ => 0
  debit w := w.elim 70 deal.val
  asset w := w.elim 7 deal.asset
  claims w := w.elim {.inr false, .inl ⟨some false, 0⟩} fun i => {.inr i}
  past w a := w.elim (0 + keys.read false 0 0 (some false) a) fun _ => 0
  last w a := if w = some true then Chain.face a (.leg deal false) else 0
  r1 := by
    rintro (_ | _ | _) -
    · exact ⟨.miss (e := 0) (.hit .start (took false (mem_univ _)) (by decide))
        ⟨by decide, by rintro (_ | _ | _) ⟨-, a, b⟩ <;> simp [chain, keys] at a b⟩, rfl⟩
    all_goals exact ⟨.start, rfl⟩
  r2 _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  r3 := by
    rintro (_ | _ | _) - p hp <;> simp only [Option.elim, mem_insert, mem_singleton] at hp
    · rcases hp with rfl | rfl
      · exact ⟨by simp [Chain.pos, chain], by decide, rfl, fun _ _ h => by cases h⟩
      · exact ⟨by simp [Chain.pos, chain], by decide, rfl, fun _ _ h => by cases h; exact .inl (deal_ok (by decide))⟩
    all_goals (subst hp; exact ⟨by simp [Chain.pos, chain], by decide, rfl, fun _ _ h => by cases h⟩)
  r4 := by
    rintro (_ | _ | _) - a
    · simp only [Option.elim]
      rw [sum_pair (by simp)]
      erw [(payout (i := false) (a := a)).1 (deal_ok (t := 12) (by decide))]
      simp [keys, deal, chain, Chain.word, Chain.worth, Chain.face, eq_comm (a := a)]; split_ifs <;> omega
    all_goals simp [keys, deal, chain, Chain.word, Chain.worth, Chain.face] <;> split_ifs <;> omega
  r5 := by
    rintro (_ | i) -
    · exact ⟨by simp [chain, Chain.face], fun _ _ => ⟨fun _ _ _ h => by cases h; rfl, fun _ _ h => by cases h⟩⟩
    · exact ⟨by cases i <;> simp [chain, Chain.face, deal], fun j hj => ⟨fun _ _ _ h => (by cases h), fun d i h => by
        cases h
        exact ⟨by simpa [chain] using hj, took _ (mem_univ _), rfl, rfl⟩⟩⟩
  rlast := by
    rintro (_ | _ | _) -
    · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
    · exact .inr ⟨deal, true, by decide, rfl, ⟨_, took false (mem_univ _), by decide, by decide, by decide, rfl⟩, by decide, fun _ => rfl⟩
/-- If Bob sends nothing, Alice's leg is open during the epoch, and afterwards she can claim it on abort. -/
theorem deal_aborts : (chain {some false}).isOpen 9 (.inl ⟨some false, 0⟩) ∧ (chain {some false}).abort 10 deal ∧
    (chain {some false}).claimable 10 false (.inl ⟨some false, 0⟩) := by
  have none : ∀ w, ¬ (chain {some false}).took w (deal.tag true) deal.e := fun w ⟨a, b, _⟩ => by
    rw [mem_singleton.1 a] at b; cases b
  have ab : (chain {some false}).abort 10 deal := ⟨true, .inr ⟨by decide, none⟩⟩
  refine ⟨⟨deal, false, rfl, fun k => excl k ab, ?_⟩, ab, by simp [Chain.pos, chain], by decide, rfl, fun _ _ h => by cases h; exact .inr ab⟩
  rintro ⟨i, ⟨w, p, -, q⟩ | ⟨h, -⟩⟩
  · cases i
    · exact q (took_eq (took false (mem_singleton_self _)) p ▸ ⟨by decide, by decide, rfl⟩)
    · exact none w p
  · exact absurd h (by decide)
#print axioms same_branch
#print axioms payout
#print axioms witnesses
#print axioms deal_aborts
#print axioms supply
#print axioms decided
#print axioms decided_taken
end Swap

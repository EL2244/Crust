import Vrf.Hash.Walk.Proof.Tools
/-! The books of the survival argument: which indices were drawn, from which stream, and for whom. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Function
open scoped ENNReal
variable {k t q Q : ℕ} {Msg Y : Type}
abbrev Slot (k q Q : ℕ) := Fin k × (Fin q ⊕ Fin Q)
/-- T holds the values drawn, and U the same values by stream. a and b count the two streams of a table, and y names the
input of a member. C holds the members that were first to expose their secret, and R those that passed. -/
structure Books (k q Q : ℕ) (Msg Y : Type) where
  (T : Fin k × Msg → Option Y) (U : Slot k q Q → Option Y) (a : ℕ → ℕ) (b : Fin k → ℕ)
  (y : Fin k → Fin q → Msg) (C R : Fin k → Finset (Fin q))
variable (ps : Y → Fin t) (B : Books k q Q Msg Y)
def Books.Seen (j : Fin k) (v : Y) : Prop := (∃ n ∈ B.C j, ∃ u, B.U (j, .inl n) = some u ∧ ps u = ps v) ∨
  ∃ n : Fin Q, (n : ℕ) < B.b j ∧ ∃ u, B.U (j, .inr n) = some u ∧ ps u = ps v
/-- P j holds the inputs whose secret in table j is exposed, and c j bounds their number. -/
structure Books.Ok (P : Fin k → Msg → Prop) (c : Fin k → ℕ) (n₀ : ℕ) : Prop where
  freshA : ∀ (j : Fin k) (n : Fin q), B.a j ≤ n → B.U (j, .inl n) = none
  freshB : ∀ (j : Fin k) (n : Fin Q), B.b j ≤ n → B.U (j, .inr n) = none
  slot : ∀ j m v, ¬ P j m → B.T (j, m) = some v → ∃ n : Fin q, B.y j n = m ∧ B.U (j, .inl n) = some v
  chosen : ∀ j, ∀ n ∈ B.C j, P j (B.y j n) ∧ (n : ℕ) < B.a j
  count : ∀ j, #(B.C j) + B.b j ≤ c j
  shown : ∀ j m, P j m → ∃ v, B.T (j, m) = some v ∧ B.Seen ps j v
  passed : ∀ j, ∀ n ∈ B.R j, n ∉ B.C j ∧ (∃ v, B.U (j, .inl n) = some v ∧ B.Seen ps j v) ∧
    ∀ j' : Fin k, (j' : ℕ) = j + 1 → B.T (j', B.y j n) ≠ none
  next : ∀ j : Fin k, B.a (j + 1) ≤ #(B.R j)
  start : B.a 0 ≤ n₀
variable {ps B} {P : Fin k → Msg → Prop} {c : Fin k → ℕ} {n₀ : ℕ}
theorem Books.Ok.lt (h : B.Ok ps P c n₀) {j : Fin k} {n : Fin q} {v} (e : B.U (j, .inl n) = some v) : (n : ℕ) < B.a j :=
  lt_of_not_ge fun a => by rw [h.freshA j n a] at e; cases e

/-- The streams of the tables, as indices. -/
def streams (ps : Y → Fin t) (A : Slot k q Q → Y) (j : Fin k) : Streams t q Q :=
  (fun n => ps (A (j, .inl n)), fun n => ps (A (j, .inr n)))
theorem Books.Ok.le_Gm (h : B.Ok ps P c n₀) (hc : ∀ j, c j ≤ Q) (A) (j : Fin k) (R : Finset (Fin q))
    (hR : ∀ n ∈ R, n ∉ B.C j ∧ ∃ v, B.U (j, .inl n) = some v ∧ B.Seen ps j v) :
    #R ≤ Gm (streams ps (fill B.U A) j) (B.a j) := by
  have := h.count j; have := hc j
  refine Walk.le_Gm _ _ (B.C j) R (fun n hn => (h.chosen j n hn).2) (by omega) fun n hn => ?_
  obtain ⟨a, v, e, s⟩ := hR n hn
  refine ⟨h.lt e, a, s.imp (fun ⟨n', hn', u, e', s⟩ => ⟨n', hn', ?_⟩) fun ⟨n', hn', u, e', s⟩ => ⟨n', by omega, ?_⟩⟩ <;>
    simp only [streams, fill_some e, fill_some e', s]
/-- An input that is not proved and passes all tables makes the chain positive. -/
theorem Books.Ok.wins (h : B.Ok ps P c n₀) (hc : ∀ j, c j ≤ Q) (hn : n₀ ≤ q) (hq : 0 < q) {m} (hm : ∀ j, ¬ P j m)
    (all : ∀ j, ∃ v, B.T (j, m) = some v ∧ B.Seen ps j v) (A) : 1 ≤ chain k (streams ps (fill B.U A)) q := by
  have := le_chain k (streams ps (fill B.U A)) (update B.a k 1) q ?_ fun j => ?_
  · simpa using this
  · by_cases e : 0 = k
    · subst e; simpa using Nat.succ_le_of_lt hq
    · rw [update_of_ne e]; exact h.start.trans hn
  · rw [update_of_ne j.2.ne]
    by_cases e : (j : ℕ) + 1 = k
    · obtain ⟨v, a, s⟩ := all j
      obtain ⟨n, e₁, e₂⟩ := h.slot j m v (hm j) a
      rw [e, update_self]
      exact (card_singleton n).symm.trans_le (h.le_Gm hc A j {n} fun n' hn' => by
        rw [mem_singleton.1 hn']; exact ⟨fun a => hm j (e₁ ▸ (h.chosen j n a).1), v, e₂, s⟩)
    · rw [update_of_ne e]
      exact (h.next j).trans (h.le_Gm hc A j _ fun n hn => ⟨(h.passed j n hn).1, (h.passed j n hn).2.1⟩)

theorem keep {W : Type} {_ : DecidableEq W} {T : W → Option Y} {w w' v v'} (h : T w = none) (e : T w' = some v') :
    update T w (some v) w' = some v' := by
  rwa [update_of_ne]; rintro rfl; rw [h] at e; cases e
/-- A new value in the attacker's stream of table j. -/
def Books.look (B : Books k q Q Msg Y) (j : Fin k) (m : Msg) (n : Fin q) (R : Fin k → Finset (Fin q)) (v : Y) : Books k q Q Msg Y :=
  { B with T := update B.T (j, m) (some v), U := update B.U (j, .inl n) (some v), a := update B.a j (n + 1),
           y := update B.y j (update (B.y j) n m), R := R }
theorem Books.Ok.look (h : B.Ok ps P c n₀) {j : Fin k} {m} {n : Fin q} (hn : B.a j = n) (hT : B.T (j, m) = none) (hm : ¬ P j m)
    {R} (hR : ∀ i, ∀ n' ∈ R i, n' ∈ B.R i ∨ (j : ℕ) = i + 1 ∧ B.y i n' = m ∧ n' ∉ B.C i ∧ ∃ v, B.U (i, .inl n') = some v ∧ B.Seen ps i v)
    (hR' : ∀ i, #(B.R i) ≤ #(R i) ∧ ((j : ℕ) = i + 1 → n < #(R i))) (h₀ : (j : ℕ) = 0 → n < n₀) (v : Y) :
    (B.look j m n R v).Ok ps P c n₀ := by
  have hU : B.U (j, .inl n) = none := h.freshA j n hn.le
  have seen {i u} : B.Seen ps i u → (B.look j m n R v).Seen ps i u :=
    Or.imp (fun ⟨n, a, u, e, s⟩ => ⟨n, a, u, keep hU e, s⟩) fun ⟨n, a, u, e, s⟩ => ⟨n, a, u, keep hU e, s⟩
  have hy {i n' u} (e : B.U (i, .inl n') = some u) : (B.look j m n R v).y i n' = B.y i n' := by
    by_cases a : i = j
    · subst a; exact (congrFun (update_self ..) n').trans (update_of_ne (by rintro rfl; rw [hU] at e; cases e) ..)
    · exact congrFun (update_of_ne a ..) n'
  have ha (i : ℕ) : B.a i ≤ (B.look j m n R v).a i ∧ ((B.look j m n R v).a i = B.a i ∨ i = j ∧ (B.look j m n R v).a i = n + 1) := by
    by_cases a : i = j
    · subst a; simp [Books.look, hn]
    · simp [Books.look, update_of_ne a]
  refine ⟨fun i n' a => ?_, fun i n' a => ?_, fun i m' u a e => ?_, fun i n' a => ?_, h.count, fun i m' a => ?_, fun i n' a => ?_,
    fun i => ?_, ?_⟩
  · refine (update_of_ne ?_ ..).trans (h.freshA i n' ((ha i).1.trans a))
    intro e; cases e; simp [Books.look] at a
  · exact (update_of_ne (by simp) ..).trans (h.freshB i n' a)
  · by_cases e' : (i, m') = (j, m)
    · cases e'; exact ⟨n, by simp [Books.look], by simpa [Books.look] using e⟩
    · obtain ⟨n', e₁, e₂⟩ := h.slot i m' u a ((update_of_ne e' ..).symm.trans e)
      exact ⟨n', (hy e₂).trans e₁, keep hU e₂⟩
  · obtain ⟨a₁, a₂⟩ := h.chosen i n' a
    refine ⟨?_, a₂.trans_le (ha i).1⟩
    by_cases e : i = j
    · subst e; rwa [show (B.look i m n R v).y i n' = B.y i n' from
        (congrFun (update_self ..) n').trans (update_of_ne (by rintro rfl; omega) ..)]
    · rwa [show (B.look j m n R v).y i n' = B.y i n' from congrFun (update_of_ne e ..) n']
  · obtain ⟨u, e, s⟩ := h.shown i m' a; exact ⟨u, keep hT e, seen s⟩
  · rcases hR i n' a with a | ⟨a₁, a₂, a₃, u, e, s⟩
    · obtain ⟨a₁, ⟨u, e, s⟩, a₃⟩ := h.passed i n' a
      refine ⟨a₁, ⟨u, keep hU e, seen s⟩, fun j' hj => ?_⟩
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (a₃ j' hj)
      rw [hy e, show (B.look j m n R v).T _ = _ from keep hT hw]; simp
    · refine ⟨a₃, ⟨u, keep hU e, seen s⟩, fun j' hj => ?_⟩
      rw [hy e, a₂, show j' = j from Fin.ext (hj.trans a₁.symm)]; simp [Books.look]
  · have := h.next i; have := hR' i
    show _ ≤ #(R i); rcases (ha (i + 1)).2 with a | a <;> omega
  · have := h.start; rcases (ha 0).2 with a | a <;> omega

/-- The secret of m in table j is exposed. -/
def expose (P : Fin k → Msg → Prop) (j : Fin k) (m : Msg) : Fin k → Msg → Prop := fun i m' => P i m' ∨ i = j ∧ m' = m
def more (c : Fin k → ℕ) (j : Fin k) : Fin k → ℕ := update c j (c j + 1)
theorem le_more (j i : Fin k) : c i ≤ more c j i := by
  by_cases e : i = j
  · subst e; simp [more]
  · simp [more, update_of_ne e]
/-- A new value in the blind stream of table j. -/
def Books.blind (B : Books k q Q Msg Y) (j : Fin k) (m : Msg) (n : Fin Q) (v : Y) : Books k q Q Msg Y :=
  { B with T := update B.T (j, m) (some v), U := update B.U (j, .inr n) (some v), b := more B.b j }
theorem Books.Ok.blind (h : B.Ok ps P c n₀) {j : Fin k} {m} {n : Fin Q} (hn : B.b j = n) (hT : B.T (j, m) = none) (v : Y) :
    (B.blind j m n v).Ok ps (expose P j m) (more c j) n₀ := by
  have hU : B.U (j, .inr n) = none := h.freshB j n hn.le
  have seen {i u} : B.Seen ps i u → (B.blind j m n v).Seen ps i u :=
    Or.imp (fun ⟨n, a, u, e, s⟩ => ⟨n, a, u, keep hU e, s⟩) fun ⟨n, a, u, e, s⟩ => ⟨n, a.trans_le (le_more ..), u, keep hU e, s⟩
  refine ⟨fun i n' a => ?_, fun i n' a => ?_, fun i m' u a e => ?_, fun i n' a => (h.chosen i n' a).imp_left .inl, fun i => ?_,
    fun i m' a => ?_, fun i n' a => ?_, h.next, h.start⟩
  · exact (update_of_ne (by simp) ..).trans (h.freshA i n' a)
  · refine (update_of_ne ?_ ..).trans (h.freshB i n' ((le_more ..).trans a))
    intro e; cases e; simp [Books.blind, more, hn] at a
  · have e' : (i, m') ≠ (j, m) := fun e => a (.inr (Prod.mk.inj e))
    obtain ⟨n', e₁, e₂⟩ := h.slot i m' u (fun b => a (.inl b)) ((update_of_ne e' ..).symm.trans e)
    exact ⟨n', e₁, keep hU e₂⟩
  · have := h.count i
    by_cases e : i = j
    · subst e; simp only [Books.blind, more, update_self]; omega
    · simpa only [Books.blind, more, update_of_ne e] using this
  · rcases a with a | ⟨rfl, rfl⟩
    · obtain ⟨u, e, s⟩ := h.shown i m' a; exact ⟨u, keep hT e, seen s⟩
    · exact ⟨v, update_self .., .inr ⟨n, by simp [Books.blind, more, hn], v, update_self .., rfl⟩⟩
  · obtain ⟨a₁, ⟨u, e, s⟩, a₃⟩ := h.passed i n' a
    refine ⟨a₁, ⟨u, keep hU e, seen s⟩, fun j' hj => ?_⟩
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (a₃ j' hj)
    rw [show (B.blind j m n v).T (j', (B.blind j m n v).y i n') = _ from keep hT hw]; simp
/-- The index of m in table j was drawn before. If it is new among the exposed ones, its member is chosen. -/
theorem Books.Ok.known (h : B.Ok ps P c n₀) {j : Fin k} {m v} (hT : B.T (j, m) = some v) :
    ∃ C, ({ B with C := C } : Books ..).Ok ps (expose P j m) (more c j) n₀ := by
  by_cases s : B.Seen ps j v
  · refine ⟨B.C, h.freshA, h.freshB, fun i m' u a => h.slot i m' u fun b => a (.inl b),
      fun i n a => (h.chosen i n a).imp_left .inl, fun i => (h.count i).trans (le_more ..), ?_, h.passed, h.next, h.start⟩
    rintro i m' (a | ⟨rfl, rfl⟩); exacts [h.shown i m' a, ⟨v, hT, s⟩]
  have hm : ¬ P j m := fun a => by obtain ⟨u, e, s'⟩ := h.shown j m a; rw [hT] at e; cases e; exact s s'
  obtain ⟨n, e₁, e₂⟩ := h.slot j m v hm hT
  have mem (i n') : n' ∈ update B.C j (insert n (B.C j)) i ↔ n' ∈ B.C i ∨ i = j ∧ n' = n := by
    by_cases e : i = j
    · subst e; simp [or_comm]
    · simp [e]
  have seen {i u} : B.Seen ps i u → Books.Seen ps { B with C := update B.C j (insert n (B.C j)) } i u :=
    Or.imp_left fun ⟨n, a, r⟩ => ⟨n, (mem ..).2 (.inl a), r⟩
  refine ⟨update B.C j (insert n (B.C j)), h.freshA, h.freshB, fun i m' u a => h.slot i m' u fun b => a (.inl b), fun i n' a => ?_,
    fun i => ?_, ?_, fun i n' a => ?_, h.next, h.start⟩
  · rcases (mem ..).1 a with a | ⟨rfl, rfl⟩
    exacts [(h.chosen i n' a).imp_left .inl, ⟨.inr ⟨rfl, e₁⟩, h.lt e₂⟩]
  · have := h.count i
    by_cases e : i = j
    · subst e; have := card_insert_le n (B.C i); simp only [more, update_self]; omega
    · simpa only [more, update_of_ne e] using this
  · rintro i m' (a | ⟨rfl, rfl⟩)
    · exact (h.shown i m' a).imp fun _ => And.imp_right seen
    · exact ⟨v, hT, .inl ⟨n, (mem ..).2 (.inr ⟨rfl, rfl⟩), v, e₂, rfl⟩⟩
  · obtain ⟨a₁, ⟨u, e, s'⟩, a₃⟩ := h.passed i n' a
    refine ⟨fun b => ((mem ..).1 b).elim a₁ ?_, ⟨u, e, seen s'⟩, a₃⟩
    rintro ⟨rfl, rfl⟩; rw [e₂] at e; cases e; exact s s'
end Vrf.Hash.Walk

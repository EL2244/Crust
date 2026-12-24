import LedgerRules.AuthorityQuorumRows
import LedgerRules.SafeNum
import LedgerRules.FactHomomorphism
/-! The quorum rows: soundness off collisions, and the link to term algebras. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W}
omit [DecidableEq W] in
theorem root_tr (t d) (xs : List W) : root o t d xs = AppendTrees.root (nd o t) (zero o) d xs := by
  induction d generalizing xs with
  | zero => cases xs <;> rfl
  | succ d ih => cases xs with
    | nil => rfl
    | cons x r => simp only [root, AppendTrees.root, ih, nd]
abbrev allOk (l : Cks W UInt64 Bool) : Prop := ∀ c ∈ l, c.2.ok = true
def rowC (o : Ops W) (l : List (Row W UInt64 Bool)) : List (Call W) := l.flatMap fun r => (DomainTagNumber.kl, r.ws) :: climbC o DomainTagNumber.kn (o.H DomainTagNumber.kl r.ws) r.path
omit [DecidableEq W] in
theorem lt_val {j} {t : UInt64} (a : j < 2 ^ 64) : (val o).lt ((val o).cN (.ofNat j)) t = decide (j < t.toNat) := by
  simp only [val, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt a]
theorem rise_ok (t : UInt64) (kr : W) (l : List (Row W UInt64 Bool)) : ∀ (j : Nat) (p : UInt64), j + l.length < 2 ^ 64 → allOk (rise (val o) t kr j p l) →
    ∃ s : List (Row W UInt64 Bool), s ⊆ l ∧ t.toNat ≤ j + s.length ∧ (p :: s.map (·.place (val o))).Pairwise (· < ·) ∧ ∀ r ∈ l, (r.under (val o) kr).2.ok := by
  induction l with
  | nil => intro j p b k; exact ⟨[], by simp, by simpa [allOk, rise, Chk.ok, lt_val (j := j) b, show (val o).cB false = false from rfl] using k, by simp, nofun⟩
  | cons r l ih =>
    intro j p b k
    simp only [allOk, rise, List.forall_mem_cons, List.length_cons] at k b ⊢
    obtain ⟨s, a, c, e, f⟩ := ih (j + 1) _ (by omega) k.2.2
    by_cases g : j < t.toNat
    · have k2 : p < r.place (val o) := by have := k.2.1; rw [lt_val (by omega)] at this; simpa [Chk.ok, g, val] using this
      exact ⟨r :: s, List.cons_subset_cons _ a, by simp; omega, List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨k2, fun x m => UInt64.lt_trans k2 ((List.pairwise_cons.1 e).1 x m)⟩, e⟩, k.1, f⟩
    · exact ⟨[], by simp, by simp; omega, by simp, k.1, f⟩
/-- Met on the word of policy p: the keys of max(1, t) distinct places stand at ports with msg, off collisions among the calls D. -/
theorem quorum_sound (n : NumInj o) {D r d alg} {p : Quo W} {hd l msg} (c : NC o.H (zero o) D) (rl : r < 2 ^ 64)
    (sh : (hd :: l).map Row.shape = (quorum r d alg).shape) (k : allOk ((quorum r d alg).met (val o) (p.au o d alg) msg (hd :: l)))
    (d1 : (DomainTagNumber.au, [(val o).pk p.t (algW alg) (.ofNat d) 0, root o DomainTagNumber.kn d (p.lv o), p.hv]) ∈ D) (d2 : treeC o (zero o) DomainTagNumber.kn d (p.lv o) ⊆ D) (d5 : ∀ k ∈ p.ks, (DomainTagNumber.kl, [k.1, k.2]) ∈ D)
    (d3 : (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) (algW alg) (.ofNat d) 0 :: hd.ws) ∈ D) (d4 : rowC o l ⊆ D) :
    ∃ s : List Nat, s.Nodup ∧ s ≠ [] ∧ p.t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ k, p.ks[i]? = some k ∧ (k.1, msg) ∈ ports (val o) msg (hd :: l) := by
  cases l with
  | nil => simp [quorum, quorumMet, allOk, Chk.ok, Alg.tt, val] at k
  | cons x l =>
  simp only [quorum, quorumMet, allOk, List.forall_mem_cons] at k
  have sh := (List.cons.inj sh).2
  have e : p.au o d alg = auOf (val o) alg d (hd.ns.headD 0) hd.ws := by simpa [Chk.ok, Alg.tt, val, zero] using k.1
  have e := List.cons.inj (c.args d1 d3 e).2
  have kr : hd.key (val o) = root o DomainTagNumber.kn d (p.lv o) := by rw [Row.key, ← e.2]; rfl
  have ln : l.length + 1 = r := by simpa using congrArg List.length sh
  obtain ⟨s, a, t, q, f⟩ := rise_ok _ _ l 1 _ (by omega) k.2.2
  have a := List.cons_subset_cons x a; have f : ∀ r ∈ x :: l, (r.under (val o) (hd.key (val o))).2.ok = true := List.forall_mem_cons.2 ⟨k.2.1, f⟩
  refine ⟨(x :: s).map fun r => AppendTrees.idx r.path, List.pairwise_map.2 ((List.pairwise_map.1 (show ((x :: s).map (·.place (val o))).Pairwise (· < ·) from q)).imp fun z u => ?_), by simp, by simpa [(n.pk e.1).1, val, Nat.add_comm] using t, ?_⟩
  · simp only [Row.place, val, ofBits_idx, u] at z; exact UInt64.lt_irrefl _ z
  simp only [List.forall_mem_map]
  intro y m
  have pl : y.path.length = d := by
    have := List.mem_map_of_mem (f := Row.shape) (a m); rw [sh] at this
    simpa [Row.shape] using congrArg (·.2.2.2) (List.eq_of_mem_replicate this)
  have z := c.climb (fun _ z => d4 (List.mem_flatMap.2 ⟨y, a m, .tail _ z⟩)) d2 pl (by rw [← climb_val, ← root_tr, ← kr]; simpa [Row.under, Chk.ok, Alg.tt, val] using f y (a m))
  rw [List.getD_eq_getElem?_getD] at z
  have u := d4 (List.mem_flatMap.2 ⟨y, a m, .head _⟩)
  cases w : p.ks[AppendTrees.idx y.path]? with
  | none => simp [Quo.lv, w] at z; exact (c.ne u z).elim
  | some v =>
    simp [Quo.lv, w] at z
    exact ⟨v, rfl, List.mem_map.2 ⟨y, a m, by rw [Row.key, (c.args u (d5 v (List.mem_of_getElem? w)) z).2]; rfl⟩⟩
omit [DecidableEq W] in
theorem path_tr (t d) (xs : List W) (i) (h : i < xs.length) (b : i < 2 ^ d) :
    (val o).climb t (xs.getD i (zero o)) (pathOf o t d xs i) = root o t d xs ∧ (pathOf o t d xs i).length = d := by
  induction d generalizing xs i with
  | zero => cases xs with
    | nil => cases h
    | cons => obtain rfl : i = 0 := by omega
              exact ⟨rfl, rfl⟩
  | succ d ih =>
    cases xs with
    | nil => cases h
    | cons x r =>
      simp only [pathOf, root]; generalize x :: r = xs at *
      split
      · have := ih (xs.take (2 ^ d)) i (by simp; omega) ‹_›
        simp only [Alg.climb, List.foldl_append, List.length_append, this.2] at *
        rw [← this.1]; simp [val, *]
      · have := ih (xs.drop (2 ^ d)) (i - 2 ^ d) (by simp; omega) (by omega)
        simp only [Alg.climb, List.foldl_append, List.length_append, this.2] at *
        rw [← this.1]; simp [val, show 2 ^ d + (i - 2 ^ d) = i by omega]
omit [DecidableEq W] in
theorem path_idx (t d) : ∀ (xs : List W) i n, i < 2 ^ d → ((pathOf o t d xs i).map (·.1)).foldr (fun b n => 2 * n + b.toNat) n = i + 2 ^ d * n := by
  induction d with
  | zero => intro xs i n h; simp [pathOf]; omega
  | succ d ih =>
    intro xs i n h; rw [pathOf, Nat.pow_succ, Nat.mul_assoc]
    split <;> rw [List.map_append, List.foldr_append, ih _ _ _ (by omega)] <;> simp [Nat.mul_add]; omega
theorem rise_full (t : UInt64) (kr : W) (f : Nat → Row W UInt64 Bool) (s u : List Nat) (c : ∀ k ∈ s ++ u, ((f k).under (val o) kr).2.ok) :
    ∀ (j : Nat) p, j + s.length + u.length < 2 ^ 64 → t.toNat ≤ j + s.length → (p :: s.map fun k => (f k).place (val o)).Pairwise (· < ·) → allOk (rise (val o) t kr j p ((s ++ u).map f)) := by
  induction s with
  | nil =>
    induction u with
    | nil => intro j p a b _; simpa [allOk, rise, Chk.ok, lt_val (j := j) a] using .inl b
    | cons k u ih =>
      intro j p a b _
      simp only [List.nil_append, List.map_cons, rise, allOk, List.forall_mem_cons, List.length_cons, List.length_nil] at *
      exact ⟨c.1, by rw [lt_val (by omega)]; simpa [Chk.ok] using .inl b, ih c.2 _ _ (by omega) (by omega) (by simp)⟩
  | cons k s ih =>
    intro j p a b q
    simp only [List.cons_append, List.map_cons, rise, allOk, List.forall_mem_cons, List.length_cons] at *
    have q := List.pairwise_cons.1 q
    exact ⟨c.1, Bool.or_eq_true_iff.2 (.inr (decide_eq_true (q.1 _ (.head _)))), ih c.2 _ _ (by omega) (by omega) q.2⟩
/-- any t to r members, at rising places, fill the rows; only their keys stand at ports -/
theorem quorum_full {r d alg} (p : Quo W) (s : List Nat) (msg : W) (rl : r < 2 ^ 64) (dl : d ≤ 64) (n : p.ks.length ≤ 2 ^ d) (ne : s ≠ []) (a : ∀ i ∈ s, i < p.ks.length)
    (t : p.t.toNat ≤ s.length) (b : s.length ≤ r) (q : s.Pairwise (· < ·)) :
    (p.rows o r d s).map Row.shape = (quorum r d alg).shape ∧ allOk ((quorum r d alg).met (val o) (p.au o d alg) msg (p.rows o r d s)) ∧
      ∀ x ∈ ports (val o) msg (p.rows o r d s), ∃ i ∈ s, x = ((p.ks.getD i (zero o, zero o)).1, msg) := by
  have m : ∀ k ∈ s ++ List.replicate (r - s.length) (s.getLastD 0), k ∈ s := fun k h => (List.mem_append.1 h).elim id fun h => by
    rw [List.eq_of_mem_replicate h]; cases s; exact (ne rfl).elim; simp [List.getLastD]
  have c := fun k h => have i := a k (m k h); path_tr (o := o) DomainTagNumber.kn d (p.lv o) k (by simpa [Quo.lv] using i) (by omega)
  have u : ∀ k ∈ s ++ List.replicate (r - s.length) (s.getLastD 0), ((p.row o d k).under (val o) (root o DomainTagNumber.kn d (p.lv o))).2.ok := fun k h => by
    have := (c k h).1; simpa [Row.under, Quo.row, Chk.ok, Alg.tt, List.getD_eq_getElem?_getD, a k (m k h), Quo.lv, val] using this
  have v : (s.map fun k => (p.row o d k).place (val o)).Pairwise (· < ·) := List.pairwise_map.2 (q.imp_of_mem fun {x y} hx hy z => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) dl; have := a x hx; have := a y hy
    simp only [Row.place, Quo.row, val, ofBits]
    rw [path_idx _ _ _ _ _ (by omega), path_idx _ _ _ _ _ (by omega), UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Quo.rows, quorum, List.map_cons, List.map_map]
    refine congrArg _ (List.eq_replicate_iff.2 ⟨by simp; omega, ?_⟩)
    simp only [List.forall_mem_map]; intro k h; simp [Row.shape, Quo.row, (c k h).2]
  · cases s with
    | nil => exact (ne rfl).elim
    | cons x s =>
      simp only [Quo.rows, quorum, quorumMet, allOk, List.forall_mem_cons, List.cons_append, List.map_cons, List.length_cons] at u t b ⊢
      exact ⟨by simp [Chk.ok, Quo.au], u.1, rise_full _ _ _ s _ u.2 1 _ (by simp; omega) (by simpa [Nat.add_comm] using t) v⟩
  · simp only [Quo.rows, ports, List.tail_cons, List.map_map, List.forall_mem_map]; exact fun k h => ⟨k, m k h, rfl⟩
end LedgerRules.Safe
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A')
def rowMap (f : Fn W N B W' N' B') (r : Row W N B) : Row W' N' B' := ⟨r.ws.map f.w, r.ns.map f.n, r.bs.map f.b, r.path.map fun s => (f.b s.1, f.w s.2)⟩
include h
theorem q_z : f.w A.z = A'.z := by simp [Alg.z, Alg.n, Alg.n2, h.pk, h.cN]
theorem q_key (r : Row W N B) : (rowMap f r).key A' = f.w (r.key A) := by cases r with | mk ws => cases ws <;> simp [rowMap, Row.key, q_z h]
theorem q_climb (t x) (p : Path W B) : f.w (A.climb t x p) = A'.climb t (f.w x) (p.map fun s => (f.b s.1, f.w s.2)) := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => simpa [Alg.climb, h.nd] using ih (A.nd t s.1 x s.2)
theorem q_place (r : Row W N B) : (rowMap f r).place A' = f.n (r.place A) := by simp [Row.place, rowMap, h.bits, Function.comp_def]
theorem q_under (r : Row W N B) (kr) : (rowMap f r).under A' (f.w kr) = ((r.under A kr).1, (r.under A kr).2.map f) := by
  simp only [Row.under, Chk.map, q_climb h, h.H, Alg.tt, h.cB]; rfl
theorem rise_hom (t kr l) : ∀ j p, (rise A t kr j p l).map (fun c => (c.1, c.2.map f)) = rise A' (f.n t) (f.w kr) j (f.n p) (l.map (rowMap f)) := by
  induction l with
  | nil => intros; simp [rise, Chk.map, h.cB, h.lt, h.cN]
  | cons r l ih => intros; simp only [rise, List.map_cons, ih, q_under h, q_place h]; simp only [Chk.map, h.lt, h.cN]
theorem quorum_hom (alg d au) : ∀ l, (quorumMet A alg d au l).map (fun c => (c.1, c.2.map f)) = quorumMet A' alg d (f.w au) (l.map (rowMap f))
  | [] | [_] => by simp [quorumMet, Chk.map, Alg.tt, h.cB]
  | a :: r :: l => by
    have n : (rowMap f a).ns.headD (A'.cN 0) = f.n (a.ns.headD (A.cN 0)) := by cases a with | mk _ ns => cases ns <;> simp [rowMap, h.cN]
    simp only [quorumMet, List.map_cons, rise_hom h, n, q_key h, q_under h, q_place h]
    simp only [Chk.map, auOf, h.H, Alg.tt, h.cB, h.pk, h.cN, List.map_cons]; rfl
theorem ports_hom (m l) : (ports A m l).map (fun x => (f.w x.1, f.w x.2)) = ports A' (f.w m) (l.map (rowMap f)) := by
  cases l <;> simp [ports, q_key h]
omit h in
theorem quorum_nat (r d) (alg : UInt64 := 1) : (quorum r d alg).Nat := ⟨fun h au _ l => (quorum_hom h _ _ au l).symm, fun h _ m l => (ports_hom h m l).symm⟩
end LedgerRules.ChainCircuits
#print axioms LedgerRules.Safe.quorum_sound
#print axioms LedgerRules.Safe.quorum_full
#print axioms LedgerRules.ChainCircuits.quorum_nat

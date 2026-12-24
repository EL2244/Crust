import WordProgramProof.AccountFact
import LedgerRules.AuthorityOrderingSound
/-! The account fact, hash part: sound off collisions, natural. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W}
def rowCE (o : Ops W) (l : List (Row W UInt64 Bool)) : List (Call W) := l.flatMap fun r => (DomainTagNumber.kl, [r.key (val o), r.tk (val o)]) :: climbC o DomainTagNumber.kn (r.lf (val o)) r.path
theorem riseE_ok (t : UInt64) (kr : W) (l : List (Row W UInt64 Bool)) : ∀ (j : Nat) (p : UInt64), j + l.length < 2 ^ 64 → allOk (riseE (val o) true t kr j p l) →
    ∃ n ≤ l.length, t.toNat ≤ j + n ∧ (p :: (l.take n).map (·.place (val o))).Pairwise (· < ·) ∧ ∀ r ∈ l.take n, (r.up (val o) true kr).2.ok := by
  induction l with
  | nil => intro j p b k; exact ⟨0, by simp, by simpa [allOk, riseE, Chk.ok, lt_val (j := j) b, show (val o).cB false = false from rfl] using k, by simp, nofun⟩
  | cons r l ih =>
    intro j p b k
    simp only [allOk, riseE, List.forall_mem_cons, List.length_cons] at k b ⊢
    obtain ⟨n, a, c, e, f⟩ := ih (j + 1) _ (by omega) k.2.2
    by_cases g : j < t.toNat
    · rw [lt_val (by omega), decide_eq_true g] at k
      have k2 : p < r.place (val o) := by simpa [Chk.ok, val] using k.2.1
      exact ⟨n + 1, by omega, by omega, List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨k2, fun x m => UInt64.lt_trans k2 ((List.pairwise_cons.1 e).1 x m)⟩, e⟩, List.forall_mem_cons.2 ⟨k.1, f⟩⟩
    · exact ⟨0, by omega, by omega, by simp, nofun⟩
/-- a signed cell on the word of policy p: the first n >= max(1, t) rows hold the tk of members at distinct places, off collisions among the calls D -/
theorem e_sound (nj : NumInj o) {D r d alg} {p : Quo W} {hd l} (c : NC o.H (zero o) D) (rl : r < 2 ^ 64)
    (sh : (hd :: l).map Row.shape = ordShape r d) (k : allOk (eMet (val o) alg d true (p.au o d alg) (hd :: l)))
    (d1 : (DomainTagNumber.au, [(val o).pk p.t alg (.ofNat d) 0, root o DomainTagNumber.kn d (p.lv o), p.hv]) ∈ D) (d2 : treeC o (zero o) DomainTagNumber.kn d (p.lv o) ⊆ D) (d5 : ∀ k ∈ p.ks, (DomainTagNumber.kl, [k.1, k.2]) ∈ D)
    (d3 : (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) alg (.ofNat d) 0 :: hd.ws) ∈ D) (d4 : rowCE o l ⊆ D) :
    ∃ n ≤ l.length, 0 < n ∧ p.t.toNat ≤ n ∧ ((l.take n).map fun y => AppendTrees.idx y.path).Nodup ∧ ∀ y ∈ l.take n, ∃ m, p.ks[AppendTrees.idx y.path]? = some m ∧ y.tk (val o) = m.2 := by
  cases l with
  | nil => simp [eMet, allOk, Chk.ok, Alg.tt, val] at k
  | cons x l =>
  simp only [eMet, allOk, List.forall_mem_cons] at k
  have sh := (List.cons.inj sh).2
  have e : p.au o d alg = auOf (val o) alg d (hd.ns.headD 0) hd.ws := by simpa [Chk.ok, Alg.tt, val, zero] using k.1
  have e := List.cons.inj (c.args d1 d3 e).2
  have kr : hd.key (val o) = root o DomainTagNumber.kn d (p.lv o) := by rw [Row.key, ← e.2]; rfl
  have ln : l.length + 1 = r := by simpa using congrArg List.length sh
  obtain ⟨n, a, u, q, f⟩ := riseE_ok _ _ l 1 _ (by omega) k.2.2
  have f : ∀ r ∈ x :: l.take n, (r.up (val o) true (hd.key (val o))).2.ok = true := List.forall_mem_cons.2 ⟨k.2.1, f⟩
  refine ⟨n + 1, by simpa using a, by omega, by simpa [(nj.pk e.1).1, val, Nat.add_comm] using u,
    List.pairwise_map.2 ((List.pairwise_map.1 (show ((x :: l.take n).map (·.place (val o))).Pairwise (· < ·) from q)).imp fun z u => ?_), fun y m => ?_⟩
  · simp only [Row.place, val, ofBits_idx, u] at z; exact UInt64.lt_irrefl _ z
  have a := List.mem_of_mem_take m
  have pl : y.path.length = d := by
    have := List.mem_map_of_mem (f := Row.shape) a; rw [sh] at this
    simpa [Row.shape] using congrArg (·.2.2.2) (List.eq_of_mem_replicate this)
  have z := c.climb (fun _ z => d4 (List.mem_flatMap.2 ⟨y, a, .tail _ z⟩)) d2 pl (by rw [← climb_val, ← root_tr, ← kr]; simpa [Row.up, Chk.ok] using f y m)
  rw [List.getD_eq_getElem?_getD] at z
  have u2 := d4 (List.mem_flatMap.2 ⟨y, a, .head _⟩)
  cases w : p.ks[AppendTrees.idx y.path]? with
  | none => simp [Quo.lv, w] at z; exact (c.ne u2 z).elim
  | some v =>
    simp [Quo.lv, w] at z
    exact ⟨v, rfl, (List.cons.inj (List.cons.inj (c.args u2 (d5 v (List.mem_of_getElem? w)) z).2).2).1⟩
end LedgerRules.Safe
namespace LedgerRules.ChainCircuits
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A')
include h
theorem e_tk (r : Row W N B) : f.w (r.tk A) = (rowMap f r).tk A' := by cases r with | mk ws => rcases ws with _ | ⟨_, _ | _⟩ <;> simp [rowMap, Row.snd, h.z]
theorem e_al (r : Row W N B) : f.w (r.al A) = (rowMap f r).al A' := by cases r with | mk ws => rcases ws with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [rowMap, Row.al, h.z]
theorem e_up (r : Row W N B) (g kr) : (rowMap f r).up A' (f.b g) (f.w kr) = ((r.up A g kr).1, (r.up A g kr).2.map f) := by
  simp only [Row.up, Row.lf, Chk.map, q_climb h, h.H, q_key h, e_tk h, List.map_cons, List.map_nil]; rfl
theorem riseE_hom (hd t kr l) : ∀ j p, (riseE A hd t kr j p l).map (fun c => (c.1, c.2.map f)) = riseE A' (f.b hd) (f.n t) (f.w kr) j (f.n p) (l.map (rowMap f)) := by
  induction l with
  | nil => intros; simp [riseE, Chk.map, h.cB, h.lt, h.cN]
  | cons r l ih => intros; simp only [riseE, List.map_cons, ih, ← e_up h, q_place h]; simp only [Chk.map, h.lt, h.cN, h.and]
theorem eMet_hom (alg d hd au) : ∀ l, (eMet A alg d hd au l).map (fun c => (c.1, c.2.map f)) = eMet A' alg d (f.b hd) (f.w au) (l.map (rowMap f))
  | [] | [_] => by simp [eMet, Chk.map, Alg.tt, h.cB]
  | a :: r :: l => by
    have n : (rowMap f a).ns.headD (A'.cN 0) = f.n (a.ns.headD (A.cN 0)) := by cases a with | mk _ ns => cases ns <;> simp [rowMap, h.cN]
    simp only [eMet, List.map_cons, riseE_hom h, n, q_key h, e_up h, q_place h]
    simp only [Chk.map, auOf, h.H, Alg.tt, h.cB, h.pk, h.cN, List.map_cons]; rfl
theorem OIn.cksE_hom (P d) (i : OIn W N B) : OIn.cksE A' P d (Tr.oin.map f i) = mapC f (OIn.cksE A P d i) := by
  rw [OIn.cksE, OIn.cksE, mapC_app]
  refine congr (congrArg _ ?_) (eMet_hom h ..).symm
  show Lcore A' P (i.1.map f) (i.2.1.map f) ++ [(_, .eqN (f.b _) (f.n _) (f.n _)), (_, .isT _ (A'.lt (f.n _) _))] = _
  hom h [List.cons_append, List.nil_append, Lcore, openA, cellOf_hom h, rkOf_hom h, List.map_map, Function.comp_def, owOf_hom h, LW.map, SPub.map]
theorem OIn.blocks_hom (i : OIn W N B) : OIn.blocks A' (Tr.oin.map f i) = (OIn.blocks A i).map (Prod.map f.w f.w) := by
  show [(f.w _, f.w _), (A'.n (f.n _), f.w _)] ++ (i.2.2.map (rowMap f)).tail.map _ = _
  rw [OIn.blocks, List.map_append, ← List.map_tail, List.map_map, List.map_map, ← h.n]
  exact congrArg _ (List.map_congr_left fun r _ => Prod.ext (e_al h r).symm (e_tk h r).symm)
end LedgerRules.ChainCircuits
#print axioms LedgerRules.Safe.e_sound
#print axioms LedgerRules.ChainCircuits.OIn.cksE_hom

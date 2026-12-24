import CommitFirst.CensusSoundness
import CommitFirst.CircuitCutToJoin
import CommitFirst.IdealCipherStep
/-! The census on the tables: with unread control words cleared, the rows still hold and no block call lies in the protocol's slice. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.CounterCensusModel
open TowerField RowChecker CompiledCircuits RecursiveGate LedgerRules.BackendDecider
/-- w with the unread control words cleared -/
def sw (idle : ℕ → Bool) (w : ℕ → K) (c : ℕ) : K := if off idle c then 0 else w c
/-- the columns of a wide file in the narrow reading w -/
def unr (xb : ℕ → Bool) (w : ℕ → K) (c : ℕ) : K := if xb (c / 256) then if c % 256 = 167 then w c ^^^ 2 ^ 63 else
  w (if 180 ≤ c % 256 ∧ c % 256 < 184 then c + 60 else if 190 ≤ c % 256 ∧ c % 256 < 194 then c - 10 else c) else w c
variable {xb idle : ℕ → Bool} {w : ℕ → K}
theorem bk_off {Lg j} (h : Leaf.BK Lg (blk w j)) : Leaf.BK Lg (blk (sw idle w) j) := by
  have e : ∀ i < 256, i ≠ 167 → blk (sw idle w) j i = blk w j i := fun i l n => if_neg (by simp [off]; omega)
  have s : ∀ i, (blk (sw idle w) j 167).getLsbD i → blk (sw idle w) j 167 = blk w j 167 := fun i => by unfold blk sw; split <;> simp
  refine ⟨fun x => ?_, fun u l x => ?_, ?_⟩
  · have := h.1 (s _ x ▸ x); simpa (disch := decide) only [Leaf.d4, e, s _ x] using this
  · rw [e _ (by omega) (by omega), e _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact h.2.1 u l (s _ x ▸ x)
  · unfold Block.AluRel Block.cin; rw [e 188 (by decide) (by decide), e 189 (by decide) (by decide), e 190 (by decide) (by decide), e 191 (by decide) (by decide), e 192 (by decide) (by decide)]; exact h.2.2
theorem ren_iff (o : w 168 = 1#64) (r) : (WideChildrenModel.ren xb r).Holds w ↔ r.Holds (unr xb w) := by
  unfold WideChildrenModel.ren; extract_lets g f
  have e : ∀ l, lcv w (f l) = lcv (unr xb w) l := fun l => by
    induction l with
    | nil => rfl
    | cons x l i =>
      rw [lcv_cons, ← i]; refine (lcv_append ..).trans (congrArg (fadd · _) ?_)
      simp only [g, unr]; split_ifs <;> simp only [lcv_cons, lcv_nil, fadd_zero]
      rw [o, ← kT_add, show kT 1#64 = one from rfl]; tf; ring
  have d : ∀ l : List (Lc × Lc), dotv w (l.map fun p => (f p.1, f p.2)) = dotv (unr xb w) l := fun l => by
    induction l with | nil => rfl | cons x l i => rw [List.map_cons, dotv, dotv, i, e, e]
  rw [holds_norm, Row.Holds, Row.Holds, d, e]
theorem tab_iff {b} : (∀ r ∈ tableC b, r.Holds w) ↔ (glueC b).Sat w := by
  simp only [tableC, List.mem_toArray, List.forall_mem_cons, List.forall_mem_flatMap, parts_iff, rowsG_iff]; exact and_iff_right rfl
variable {g : Gt} {i : ℕ}
theorem rows_iff : g.Rows i w ↔ w 168 = 1#64 ∧ (∀ j < g.cap i, Leaf.BK Leaf.RealLg (blk w j)) ∧ (glueC (g.R.C i)).Sat (unr (if g.wd i then g.xb i else fun _ => false) w) :=
  and_congr_right fun o => and_congr_right fun _ => by
    split
    · simp only [ren_iff o, tab_iff]
    · rfl
variable {l ix} (k : cenOk (g.R.C i) (if g.wd i then 0 else g.cap i) (g.cap i) l ix idle = true) (r : g.Rows i w)
include k r
theorem rows_sw : g.Rows i (sw idle w) := by
  obtain ⟨o, b, s⟩ := rows_iff.1 r
  refine rows_iff.2 ⟨o, fun j p => bk_off (b j p), cen_sat k s fun c e => ?_⟩
  have n : ∀ c, c % 256 ≠ 167 → sw idle w c = w c := fun c p => if_neg (by simp [off, p])
  have m : sw idle w c = w c := if_neg (by simp [e])
  generalize (if g.wd i then g.xb i else _) = x
  unfold unr; rw [m]; split_ifs <;> first | rfl | exact m | exact n _ (by omega)
theorem rows_cen : ∀ j < g.cap i, idle j = true ∨ (w (256 * j + 167)).getLsbD 56 = false ∨ (w (256 * j + 166)).toNat / 2 ^ 54 ≠ 4 := fun j p => by
  obtain ⟨o, b, s⟩ := rows_iff.1 r
  have := cen_ok (w := unr _ w) (by simpa [unr] using o) (fun j q => by
    cases u : g.wd i <;> rw [u] at q; exacts [(b j q).2.2.2.2.2, absurd q (Nat.not_lt_zero _)]) k s j p
  generalize (if g.wd i then g.xb i else _) = x at this
  simp only [unr, show (256 * j + 167) % 256 = 167 by omega, show (256 * j + 166) % 256 = 166 by omega, Nat.reduceEqDiff, Nat.reduceLeDiff, false_and, if_false, if_true, ite_self] at this
  split at this
  · rwa [BitVec.getLsbD_xor, show BitVec.getLsbD (2 ^ 63 : K) 56 = false by decide +kernel, Bool.xor_false] at this
  · exact this
/-- **The census**: sw keeps the rows and every word but unread control words; no call of its blocks is in the slice -/
theorem census : g.Rows i (sw idle w) ∧ (∀ c, c % 256 ≠ 167 → sw idle w c = w c) ∧ ∀ u, g.Calls i (sw idle w) u → u.1.toNat / 2 ^ 54 ≠ 4 ∧ ¬ Tg (CipherLift.zi u) := by
  refine ⟨rows_sw k r, fun c p => if_neg (by simp [off, p]), fun u ⟨_, _, _, j, p, o, e⟩ => ?_⟩
  have : u.1.toNat / 2 ^ 54 ≠ 4 := by
    rw [show u.1 = _ from congrArg (·.1) e]
    refine ((rows_cen k (rows_sw k r) j p).resolve_left fun x => ?_).resolve_left (Bool.eq_false_iff.not_left.2 o)
    rw [blk, sw, if_pos (by simp [off, show (256 * j + 167) / 256 = j by omega, x])] at o; cases o
  exact ⟨this, fun t => this t.2.1⟩
/-- each call of the cleared table is a true call of any c that is BLAKE3 off tag 4 -/
theorem census_any {c : Cf} (e : ∀ t : K, t.toNat / 2 ^ 54 ≠ 4 → c t = realC t) : ∀ j < g.cap i, Leaf.BK (fun t f a p q x y => c t f a p q = (x, y)) (blk (sw idle w) j) := fun j p =>
  have b := blk_bk (rows_sw k r).2.1 j p
  ⟨fun o => (b.1 o).imp fun _ y => ⟨by
    dsimp only; rw [e (blk (sw idle w) j 166) ((census k r).2.2 (_, _, _, _, _) ⟨_, _, y.1⟩).1]; exact real_graph _ _ _ _ _ _ _ y.1.1, y.2⟩, b.2⟩
omit k r in
/-- the protocol's table needs no clearing if the hints give idle control words no term -/
theorem sw_tab {b Cn} {h : LayoutChecks.Hint} {v} (z : ∀ j, idle j = true → h.D (256 * j + 167) = []) : sw idle (tabOf b Cn h v) = tabOf b Cn h v := funext fun c => by
  unfold sw; split; swap; rfl
  next p =>
    simp only [off, Bool.and_eq_true, decide_eq_true_eq] at p
    rw [tabOf, LayoutChecks.wit, if_neg (by simp [LayoutChecks.free, p.1]), LayoutChecks.dv, show c = 256 * (c / 256) + 167 by omega, z _ p.2]; rfl
omit r in
/-- the table that the protocol names makes no call in the slice -/
theorem tab_off {b Cn} {h : LayoutChecks.Hint} {v} (z : ∀ j, idle j = true → h.D (256 * j + 167) = []) (r : g.Rows i (tabOf b Cn h v)) : ∀ u, g.Calls i (tabOf b Cn h v) u → ¬ Tg (CipherLift.zi u) :=
  fun u c => ((census k r).2.2 u (by rwa [sw_tab z])).2
/-! whole messages (headers, transcripts, trees of the recursion) use counters below 257 -/
omit k r
variable {c c' : Cf} (e : ∀ t : K, t.toNat / 2 ^ 54 ≠ 4 → c t = c' t) (a : Leaf.Dg) (m : List K)
theorem n64_lo {n} (h : n < 257) : (Leaf.n64 n).toNat / 2 ^ 54 = 0 := Nat.div_eq_of_lt ((Nat.mod_le ..).trans_lt (by omega))
include e
theorem lo_any {u : Cu} (h : u.1.toNat / 2 ^ 54 = 0) : lo c u = lo c' u := by rw [lo, e _ (by omega), lo]
theorem chn_any (s) : ∀ j, s + j < 256 → chn c a m s j = chn c' a m s j ∧ ∀ u ∈ (chn c' a m s j).1 :: (chn c' a m s j).2, u.1.toNat / 2 ^ 54 = 0
  | 0, h => ⟨rfl, List.forall_mem_singleton.2 (n64_lo (by omega))⟩
  | j + 1, h => have ⟨p, q⟩ := chn_any s j (by omega)
    ⟨by simp only [chn, p, lo_any e (q _ (.head _))], List.forall_mem_cons.2 ⟨n64_lo (by omega), q⟩⟩
theorem tr_any : ∀ h s n f, s + 2 ^ h ≤ 16 → tr c a m h s n f = tr c' a m h s n f ∧ ∀ u ∈ (tr c' a m h s n f).1 :: (tr c' a m h s n f).2, u.1.toNat / 2 ^ 54 = 0
  | 0, s, _, _, l => chn_any e a m _ _ (by omega)
  | h + 1, s, n, f, l => by
    have := Nat.two_pow_pos h
    rw [tr, tr]; split; · exact tr_any h s n f (by omega)
    obtain ⟨p, q⟩ := tr_any h s (2 ^ h) false (by omega); obtain ⟨x, y⟩ := tr_any h (s + 2 ^ h) (n - 2 ^ h) false (by omega)
    simp only [List.forall_mem_cons, List.forall_mem_append] at *
    exact ⟨by rw [p, x, lo_any e q.1, lo_any e y.1], rfl, q.1, y.1, q.2, y.2⟩
theorem xof_any {j} (h : j < 257) : xof c a m j = xof c' a m j := by rw [RecursiveGate.xof, RecursiveGate.xof, top, (tr_any e a m _ _ _ _ le_rfl).1, e _ (by rw [n64_lo h]; omega), top]
/-- the messages of a set of calls do not depend on c at tag 4 -/
theorem WB_any (B) : WB c B = WB c' B := funext fun z => by
  rw [WB, WB, top, (tr_any e _ _ _ _ _ _ le_rfl).1, show xo c z.1 = xo c' z.1 from funext fun j => by rw [xo, xof_any e _ _ j.2, xo], top]
end CommitFirst.CounterCensusModel
#print axioms CommitFirst.CounterCensusModel.WB_any
#print axioms CommitFirst.CounterCensusModel.census
#print axioms CommitFirst.CounterCensusModel.census_any
#print axioms CommitFirst.CounterCensusModel.tab_off

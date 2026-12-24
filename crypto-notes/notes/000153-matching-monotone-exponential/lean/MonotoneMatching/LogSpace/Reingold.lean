import MonotoneMatching.LogSpace.Reingold.Squaring
import MonotoneMatching.LogSpace.Torus

/-!
# Reingold's theorem: undirected connectivity is in logarithmic space

The paper cites this theorem for Corollary 5.2(b). The proof here is that of Rozenman and Vadhan. After logarithmically many
derandomized squarings every component is a clique (`reachable_iff_squared`), and there are only polynomially many labels to
try. A step after `m` squarings consists of `2 ^ m` steps in the original graph, and the label of each is found by going down
the binary digits of its number. So one has to remember only a label, a counter and the present vertex.
-/

noncomputable section

namespace MonotoneMatching

namespace Reingold

/-! ## Unfolding the squarings -/

theorem loop_add (start : ℕ) (step : ℕ → ℕ → ℕ) (m n : ℕ) :
    loop start step (m + n) = loop (loop start step m) (fun i => step (m + i)) n :=
  n.rec rfl fun _ ih => congrArg _ ih

theorem loop_congr {start n : ℕ} {step step' : ℕ → ℕ → ℕ} (eq : ∀ i < n, step i = step' i) :
    loop start step n = loop start step' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, loop, ih fun i hi => eq i (by omega), eq n n.lt_succ_self]

/-- A step with the label `t` after `m + 1` squarings has two halves. This is the label of the half that contains the `j`-th
step in the original graph. -/
def halfLabel (r j m t : ℕ) : ℕ :=
  if j / 2 ^ m % 2 = 0 then t % (side r m * side r m) else secondLabel (side r m) (walkLength r m) t

/-- The label of the `j`-th step in the original graph, within the step that has the label `t` after `m` squarings. -/
def baseLabel (r j m t : ℕ) : ℕ := loop t (fun i => halfLabel r j (m - 1 - i)) m

theorem baseLabel_succ (r j m t : ℕ) : baseLabel r j (m + 1) t = baseLabel r j m (halfLabel r j m t) := by
  rw [baseLabel, Nat.add_sub_cancel, Nat.add_comm, loop_add]
  exact loop_congr fun i _ => by rw [Nat.sub_sub]

/-- A step after `m` squarings is a loop of `2 ^ m` exchanges. They may be numbered from any multiple of `2 ^ m` on. -/
theorem squared_eq_loop (G : SimpleGraph ℕ) (r m c t v : ℕ) :
    squared G r m t v = loop v (fun j => exchange G (side r 0) (baseLabel r (2 ^ m * c + j) m t)) (2 ^ m) := by
  induction m generalizing c t v with
  | zero => rfl
  | succ m ih =>
    have digit (c : ℕ) {j : ℕ} (lt : j < 2 ^ m) : (2 ^ m * c + j) / 2 ^ m = c := by
      rw [Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt lt, Nat.add_zero]
    have first (j : ℕ) : 2 ^ (m + 1) * c + j = 2 ^ m * (2 * c) + j := by ring
    have second (j : ℕ) : 2 ^ (m + 1) * c + (2 ^ m + j) = 2 ^ m * (2 * c + 1) + j := by ring
    refine Eq.trans ?_ (congrArg (loop v _) (Nat.two_pow_succ m).symm)
    rw [loop_add,
      loop_congr (start := v) fun j lt => by rw [first, baseLabel_succ, halfLabel, digit _ lt, ite_eq_left (by omega)], ← ih,
      loop_congr fun j lt => by rw [second, baseLabel_succ, halfLabel, digit _ lt, ite_eq_right (by omega)], ← ih]
    rfl

theorem neighbor_lt {q : ℕ} [NeZero q] (a : ℕ) {x : ℕ} (lt : x < q * q) : ∀ k, neighbor q a x k < q * q
  | 0 => lt
  | _ + 1 => number_lt _

theorem halfLabel_lt (r j m t : ℕ) : halfLabel r j m t < side r m * side r m := by
  have first := Nat.mod_lt t (NeZero.pos (side r m * side r m))
  unfold halfLabel
  split
  exacts [first, neighbor_lt _ first _]

theorem digits_le (r m : ℕ) : digits r m ≤ 2000 * 2 ^ r := by
  have := Nat.pow_le_pow_right Nat.two_pos (min_le_right (m - 100 * 2 ^ r) (r + 2))
  rw [pow_add] at this
  unfold digits
  omega

/-! ## Computing a step -/

variable {k : ℕ} {q a x r j m t : Env → ℕ}

theorem logFun_shearStep [∀ e, NeZero (q e)] (hq : LogFun k q) (ha : LogFun k a) (hx : LogFun k x) :
    LogFun k fun e => shearStep (q e) (a e) (x e) := by
  have fixed (g : Generator) : LogFun k fun e => number (Margulis.family (q e) g (point (q e) (x e))) := by
    obtain ⟨y, z, hy, hz, eq⟩ := LogPoint.generator (p := fun e => point (q e) (x e)) hq ⟨_, _, hx, hx.div hq, fun _ => rfl⟩ g
    simp only [eq, number, ZMod.val_natCast]
    logspace
  -- There are eight cases for the generator.
  refine .of_lt_iff
    (fun e i => ∃ d : Fin 8, a e % 8 = d ∧ i < number (Margulis.family (q e) (finSumFinEquiv.symm d) (point (q e) (x e))))
    (fun _ _ le hi => .exists_finite fun d => .and (by logspace) (.lt hi ((fixed _).mono le))) (hq.mul hq)
    (fun _ => (number_lt _).le) fun e i => ⟨fun lt => ⟨.ofNat 8 (a e), rfl, lt⟩, fun ⟨d, eq, lt⟩ => ?_⟩
  obtain rfl : Fin.ofNat 8 (a e) = d := Fin.ext eq
  exact lt

@[logspace] theorem logFun_secondLabel [∀ e, NeZero (q e)] (hq : LogFun k q) (hm : LogFun k m) (ht : LogFun k t) :
    LogFun k fun e => secondLabel (q e) (m e) (t e) :=
  .recurrence (fun e i => secondLabel (q e) i (t e)) (fun e i => shearStep (q e) (t e / (q e * q e) / 8 ^ i)) (ht.mod (hq.mul hq))
    (fun _ _ _ le hi hv => logFun_shearStep (hq.mono le) (.div_pow (by logspace) 8 hi) hv) hm (hq.mul hq).polyBounded
    (fun _ _ _ => rfl) fun _ _ _ => (neighbor_lt _ (Nat.mod_lt _ (NeZero.pos _)) _).le

@[logspace] theorem logFun_exchange {G : Env → SimpleGraph ℕ} (hG : LogPred₂ k fun e => (G e).Adj) (hq : LogFun k q)
    (ht : LogFun k t) (hx : LogFun k x) : LogFun k fun e => exchange (G e) (q e) (t e) (x e) := by
  simp only [exchange, DFunLike.ite_apply, Equiv.swap_apply_def, Equiv.Perm.one_apply]
  logspace

/-- The parameter `r` is computed, and is so small that `2 ^ 2 ^ r` is polynomially bounded. -/
structure LogLog (k : ℕ) (r : Env → ℕ) : Prop where
  self : LogFun k r
  tower : LogFun k fun e => 2 ^ 2 ^ r e

namespace LogLog
variable (hr : LogLog k r)
include hr

theorem mono {k' : ℕ} (le : k ≤ k') : LogLog k' r := ⟨hr.self.mono le, hr.tower.mono le⟩

theorem two_pow : LogFun k fun e => 2 ^ r e := hr.self.pow_of_le Nat.two_pos hr.tower fun _ => Nat.lt_two_pow_self.le

theorem logFun_rounds : LogFun k fun e => rounds (r e) := ((LogFun.const 100).mul hr.two_pow).add hr.self.succ.succ

theorem logFun_digits (hm : LogFun k m) : LogFun k fun e => digits (r e) (m e) := by
  have := hr.self
  have := hr.two_pow
  have : LogFun k fun e => 2 ^ min (m e - 100 * 2 ^ r e) (r e + 2) :=
    .pow_of_le_mul Nat.two_pos 2 (by logspace) hr.tower fun e => by have := (r e).lt_two_pow_self; omega
  unfold digits
  logspace

theorem logFun_side (hm : LogFun k m) : LogFun k fun e => side (r e) (m e) :=
  .pow_of_le_mul (by norm_num) _ (hr.logFun_digits hm) hr.tower fun _ => digits_le _ _

theorem logFun_halfLabel (hj : LogFun k j) (hm : LogFun k m) (ht : LogFun k t) :
    LogFun k fun e => halfLabel (r e) (j e) (m e) (t e) := by
  have := hj.div_pow 2 hm
  have := hr.logFun_side hm
  have : LogFun k fun e => walkLength (r e) (m e) := (LogFun.const 2).mul ((hr.logFun_digits hm.succ).sub (hr.logFun_digits hm))
  unfold halfLabel
  logspace

theorem logFun_baseLabel (hj : LogFun k j) (hm : LogFun k m) (ht : LogFun k t) :
    LogFun k fun e => baseLabel (r e) (j e) (m e) (t e) := by
  obtain ⟨b, hb, le⟩ : ∃ b, LogFun k b ∧ ∀ e m, side (r e) m ≤ b e :=
    ⟨_, .pow_of_le_mul (c := 8) (by norm_num) _ ((LogFun.const _).mul hr.two_pow) hr.tower fun _ => le_rfl,
      fun _ _ => Nat.pow_le_pow_right (by norm_num) (digits_le _ _)⟩
  refine ht.loop_of_polyBounded (fun _ _ _ le hi hv => (hr.mono le).logFun_halfLabel (hj.mono le) (by logspace) hv) hm
    (ht.add (hb.mul hb)).polyBounded fun e i _ => ?_
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i => exact Nat.le_add_left_of_le ((halfLabel_lt ..).le.trans (Nat.mul_le_mul (le e _) (le e _)))

/-- A step in the last of the graphs is computed in logarithmic space. -/
theorem logFun_squared {G : Env → SimpleGraph ℕ} (hG : LogPred₂ k fun e => (G e).Adj) {n : Env → ℕ} (hn : LogFun k n)
    (below : ∀ e u v, (G e).Adj u v → v < n e) (ht : LogFun k t) (hx : LogFun k x) :
    LogFun k fun e => squared (G e) (r e) (rounds (r e)) (t e) (x e) := by
  have steps : LogFun k fun e => 2 ^ rounds (r e) :=
    .pow_of_le_mul Nat.two_pos 102 hr.logFun_rounds hr.tower fun e => by have := (r e).lt_two_pow_self; unfold rounds; omega
  have small (e : Env) (q t v : ℕ) (le : v ≤ x e + n e) : exchange (G e) q t v ≤ x e + n e := by
    unfold exchange
    split_ifs with adj
    · have := below e _ _ adj
      have := below e _ _ adj.symm
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · exact le
  simp only [squared_eq_loop _ _ _ 0, Nat.mul_zero, Nat.zero_add]
  refine hx.loop_of_polyBounded (fun k' j v le hj hv => ?_) steps (hx.add hn).polyBounded
    fun e i _ => i.rec (Nat.le_add_right _ _) fun _ ih => small e _ _ _ ih
  exact logFun_exchange (by logspace) ((hr.mono le).logFun_side .zero)
    ((hr.mono le).logFun_baseLabel hj (hr.mono le).logFun_rounds (ht.mono le)) hv

end LogLog

/-- There is a suitable parameter for any polynomial number of vertices. -/
theorem exists_logLog {n : Env → ℕ} (hn : LogFun k n) : ∃ r, LogLog k r ∧ ∀ e, n e < side (r e) 0 := by
  have pow_log2_le (n : ℕ) : 2 ^ n.log2 ≤ n + 1 := Nat.log2_eq_log_two ▸ Nat.pow_log_le_add_one 2 n
  have double {f : Env → ℕ} (hf : LogFun k f) : LogFun k fun e => 2 ^ ((f e).log2 + 1) :=
    hf.log2.succ.pow_of_le Nat.two_pos (hf.succ.mul (.const 2)) fun e => Nat.mul_le_mul_right 2 (pow_log2_le (f e))
  refine ⟨fun e => (n e).log2.log2 + 1, ⟨by logspace, ?_⟩, fun e => ?_⟩
  · exact .pow_of_le_mul Nat.two_pos 2 (double hn.log2) (double hn) fun e => by have := pow_log2_le (n e).log2; omega
  · rw [side_zero]
    calc n e < 2 ^ ((n e).log2 + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ 2 ^ ((n e).log2.log2 + 1) := Nat.pow_le_pow_right Nat.two_pos Nat.lt_log2_self
      _ ≤ _ := Nat.pow_le_pow_left (by norm_num) _

end Reingold

open Reingold in
/-- **Reingold's theorem.** If adjacency in a graph with polynomially many vertices is decided in logarithmic space, then so is
connectivity. -/
theorem LogPred.reachable {k : ℕ} {G : Env → SimpleGraph ℕ} {n s t : Env → ℕ} (hG : LogPred₂ k fun e => (G e).Adj)
    (hn : LogFun k n) (below : ∀ e u v, (G e).Adj u v → v < n e) (hs : LogFun k s) (ht : LogFun k t) :
    LogPred k fun e => (G e).Reachable (s e) (t e) := by
  obtain ⟨r, hr, fits⟩ := exists_logLog (hs.add hn)
  have component (e : Env) (v : ℕ) (connected : (G e).Reachable (s e) v) : v < side (r e) 0 :=
    connected.imp (P := (· < side (r e) 0)) (fun u v adj _ => by have := below e u v adj; have := fits e; omega)
      ((Nat.le_add_right _ _).trans_lt (fits e))
  have last := hr.logFun_side hr.logFun_rounds
  refine .congr (.exists_lt (last.mul last) fun k' label le hlabel => ?_) fun e => reachable_iff_squared (component e) (t e)
  exact .eq ((hr.mono le).logFun_squared (by logspace) (hn.mono le) below hlabel (hs.mono le)) (ht.mono le)

end MonotoneMatching

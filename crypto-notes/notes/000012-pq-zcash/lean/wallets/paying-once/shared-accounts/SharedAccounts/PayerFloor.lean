import SharedAccounts.HostIssueSlots
import SharedAccounts.RhoRuns
/-! One path climbed twice: a leaf under the floor lies under the root that extends it. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
/-- right siblings read as 0 -/
def leftOf (p : List (Bool × W)) : List (Bool × W) := p.map fun s => (s.1, if s.1 then s.2 else zero o)
def floorOk (X rt x : W) (p : List (Bool × W)) : Bool := p.length ≤ P.dH && X == (val o).climb DomainTagNumber.nd x (leftOf o p) && rt == (val o).climb DomainTagNumber.nd x p
end LedgerRules.ChainCircuits
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {D : List (Call W)} {r d tf : Nat} {m : Mask W} {KL : W → W × W}
  {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)} {M : List (Nat × Mk W)} {z : WB W} {iss : W → List (Card W)}
theorem snocC {t x s} {p : List (Bool × W)} : climbC o t x (p ++ [s]) ⊆ D ↔ climbC o t x p ⊆ D ∧
    (t, if s.1 then [s.2, AppendTrees.climb (nd o t) x p] else [AppendTrees.climb (nd o t) x p, s.2]) ∈ D := by
  obtain ⟨b, s⟩ := s
  cases b <;> simp [climbC, calls_append, ndC, AppendTrees.calls, AppendTrees.arg]
theorem snocV {t x s} {p : List (Bool × W)} : AppendTrees.climb (nd o t) x (p ++ [s]) = o.H t (if s.1 then [s.2, AppendTrees.climb (nd o t) x p] else [AppendTrees.climb (nd o t) x p, s.2]) := by
  obtain ⟨b, s⟩ := s
  rw [AppendTrees.climb_append]; cases b <;> rfl
theorem NC.floorB (h : NC o.H (zero o) D) {t x y} (n : y ≠ zero o) : ∀ k (p q : List (Bool × W)), p.length = k → q.length = k → climbC o t x p ⊆ D → climbC o t x (leftOf o p) ⊆ D →
    climbC o t y q ⊆ D → AppendTrees.climb (nd o t) y q = AppendTrees.climb (nd o t) x (leftOf o p) →
    ∃ u : List (Bool × W), u.length = k ∧ climbC o t y u ⊆ D ∧ AppendTrees.climb (nd o t) y u = AppendTrees.climb (nd o t) x p ∧ AppendTrees.idx u ≤ AppendTrees.idx p ∧ u.map (·.1) = q.map (·.1) := by
  intro k; induction k with
  | zero => intro p q a b _ _ _ e; cases length_eq_zero_iff.1 a; cases length_eq_zero_iff.1 b; exact ⟨[], rfl, by simp [climbC, ndC, AppendTrees.calls], e, .refl, rfl⟩
  | succ k ih =>
    intro p q a b c1 c2 c3 e
    obtain ⟨p, ⟨f, s⟩, rfl⟩ := (eq_nil_or_concat' p).resolve_left (by rintro rfl; cases a)
    obtain ⟨q, ⟨g, w⟩, rfl⟩ := (eq_nil_or_concat' q).resolve_left (by rintro rfl; cases b)
    simp only [length_append, length_singleton, Nat.add_right_cancel_iff] at a b
    rw [show leftOf o (p ++ [(f, s)]) = leftOf o p ++ [(f, if f then s else zero o)] by simp [leftOf]] at c2 e
    rw [snocC] at c1 c2 c3; rw [snocV, snocV] at e
    have e := (h.args c3.2 c2.2 e).2
    have lt := b ▸ AppendTrees.idx_lt q
    cases f <;> cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true, cons.injEq, and_true] at e c1
    · obtain ⟨u, l, k1, k2, k3, k4⟩ := ih p q a b c1.1 c2.1 c3.1 e.1
      exact ⟨u ++ [(false, s)], by simp [l], snocC.2 ⟨k1, by simpa [k2] using c1.2⟩, by rw [snocV, snocV, k2], by simpa [AppendTrees.idx_append, AppendTrees.idx] using k3, by simp [k4]⟩
    · exact absurd e.2 (h.climb_nz _ _ n c3.1)
    · exact ⟨q ++ [(false, AppendTrees.climb (nd o t) x p)], by simp [b], snocC.2 ⟨c3.1, by simpa [e.1] using c1.2⟩, by rw [snocV, snocV, e.1]; rfl,
        by simp [AppendTrees.idx_append, AppendTrees.idx, a]; omega, by simp⟩
    · obtain ⟨u, l, k1, k2, k3, k4⟩ := ih p q a b c1.1 c2.1 c3.1 e.2
      exact ⟨u ++ [(true, s)], by simp [l], snocC.2 ⟨k1, by simpa [k2] using c1.2⟩, by rw [snocV, snocV, k2], by simpa [AppendTrees.idx_append, AppendTrees.idx, l, a] using k3, by simp [k4]⟩
theorem idx_bits : ∀ {a b : List (Bool × W)}, a.map (·.1) = b.map (·.1) → AppendTrees.idx a = AppendTrees.idx b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by simp only [map_cons, cons.injEq] at h; simp only [AppendTrees.idx, h.1, idx_bits h.2]
/-- a leaf under X is under rt, at the same place, below the floor -/
theorem Cx.lift (c : Cx o P D) {y x rt g} {p q : List (Bool × W)} (n : y ≠ zero o) (ql : q.length = P.dI + P.dH) (qc : climbC o DomainTagNumber.nd y q ⊆ D) (u : g ≤ P.dH) (pl : p.length = P.dH - g)
    (h : floorOk o P (AppendTrees.climb (nd o DomainTagNumber.nd) y q) rt x p = true) (hc : climbC o DomainTagNumber.nd x p ++ climbC o DomainTagNumber.nd x (leftOf o p) ⊆ D) : ∃ v : List (Bool × W), v.length = P.dI + P.dH ∧ climbC o DomainTagNumber.nd y v ⊆ D ∧
    AppendTrees.climb (nd o DomainTagNumber.nd) y v = rt ∧ AppendTrees.idx (v.drop P.dI) = AppendTrees.idx (q.drop P.dI) ∧ AppendTrees.idx (q.drop P.dI) < (AppendTrees.idx p + 1) * 2 ^ g := by
  simp only [floorOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, climb_val] at h
  obtain ⟨⟨_, e1⟩, rfl⟩ := h
  have s4 := qc
  rw [← take_append_drop (P.dI + g) q] at s4 e1
  simp only [climbC, calls_append, ndC, map_append, append_subset] at s4
  rw [AppendTrees.climb_append] at e1
  obtain ⟨v, vl, vc, ve, vi, vb⟩ := c.nc.floorB (c.nc.climb_nz _ _ n s4.1) _ p (q.drop (P.dI + g)) rfl (by simp [ql]; omega) (append_subset.1 hc).1 (append_subset.1 hc).2 s4.2 e1
  have b : AppendTrees.idx ((q.take (P.dI + g) ++ v).drop P.dI) = AppendTrees.idx (q.drop P.dI) := idx_bits (by rw [map_drop, map_drop, map_append, vb, ← map_append, take_append_drop])
  refine ⟨q.take (P.dI + g) ++ v, by simp [ql, vl]; omega, by simp only [climbC, calls_append, ndC, map_append, append_subset]; exact ⟨s4.1, vc⟩, by rw [AppendTrees.climb_append, ve], b, ?_⟩
  have t1 : ((q.take (P.dI + g)).drop P.dI).length = g := by simp [ql]; omega
  have w1 := t1 ▸ AppendTrees.idx_lt ((q.take (P.dI + g)).drop P.dI)
  rw [← b, drop_append_of_le_length (by simp [ql]), AppendTrees.idx_append, t1]
  have w2 : 2 ^ g * (AppendTrees.idx v + 1) ≤ 2 ^ g * (AppendTrees.idx p + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_comm _ (2 ^ g)]; rw [Nat.mul_add] at w2; omega
theorem BOk.clears {Au Sg} {N : Slot o P Hs} (c : Cx o P D) (h : BOk Au N Sg D z) {k} (hk : k < z.c) : ∃ j < z.c, (z.vw j).clr (val o) (z.x o P j) = true ∧ (z.vw j).rho = (z.vw k).rho := by
  obtain ⟨n, en⟩ : ∃ n, z.c = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (h.cells c).1).symm⟩
  have pv : ∀ j < n, (z.vw (j + 1)).prev = z.lk o P j := fun j hj => by simpa using h.prev c (show j + 1 < z.c by omega)
  refine (run_good (fun j => (z.vw j).clr (val o) (z.x o P j) = true) (fun j => (z.vw j).rho) (fun j => (z.lk o P j).owed) n (fun j hj e => ?_) (fun j hj e => ?_) ?_ k (by omega)).imp fun j u => ⟨by omega, u.2.1, u.2.2 j (by omega)⟩
  · obtain ⟨v, _⟩ := h.v j (by omega)
    cases cl : (z.vw j).clr (val o) (z.x o P j) with
    | true => exact .inl rfl
    | false =>
      simp only [WB.lk, VWit.link, cl, vand, vor, vnot, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff] at e
      cases j with
      | zero => have := v.new1 rfl; simp [e.1] at this
      | succ i => exact .inr ⟨i, rfl, pv i (by omega) ▸ e.2, by rw [v.keep e.1, pv i (by omega)]; rfl⟩
  · have v := (h.v (j + 1) (by omega)).1
    cases nw : (z.vw (j + 1)).nw with
    | true => have := v.newOk nw; rw [pv j hj] at this; simp [this] at e
    | false => rw [v.keep nw, pv j hj]; rfl
  · have v := (h.v 0 (by omega)).1
    have := v.newOk (v.new1 rfl)
    rw [h.prev c (by omega)] at this; simpa [en] using this
end LedgerRules.Safe

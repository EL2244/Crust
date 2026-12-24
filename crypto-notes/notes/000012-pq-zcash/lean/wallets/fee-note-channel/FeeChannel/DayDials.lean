import FeeChannel.FatPayments
/-! Fixed dials: bt marks own batons; c files are closed; a marked fact is asked in closed files only; passes run until no own head is new. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS LightReaderBox
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : Lst → W) (bt : Ft W → Bool) (Λ c : Nat)
def capD (x : Ft W) : Nat := if bt x then (x.t / P.E + Λ + 2) * P.E else 2 ^ 64
def lazyD (x : Ft W) (f : Nat) : Bool := bt x && (c ≤ f || x.t / P.E + Λ + 2 ≤ f)
def upD (tip : Nat) (a : WalH W) (x : Ft W) : Nat := if !x.rx && a.dead.any (·.2 == x) then if bt x then min c (x.t / P.E + Λ + 2) else c else tip / P.E + 1
/-- one Sync; f: where the stored headers leave the server's -/
def day (n f : Nat) (s : SrvH W) (a : WalH W) : Option (WalH W) := let bk := X.backH o P Hs au vr G
  passes (fun a => X.syncH o P Hs au vr G dg (capD P bt Λ) (lazyD P bt Λ c) (upD P bt Λ c s.tip (bk s.tip a)) (c * P.E) s (bk s.tip a)) n (bk f a)
variable {o P Hs X au vr G dg bt Λ c} {k tip tr : Nat} {bs : List (Rwf W)} {ms : Ms W} {a : WalH W}
local notation "YH" => FeePay.sysH o P Hs X au vr
local notation "V" => vw o P X k
theorem lzD (x f) (e : lazyD P bt Λ c x f = true) : min (c * P.E) (capD P bt Λ x) ≤ f * P.E := by
  simp only [lazyD, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
  rw [capD, ite_eq_left e.1, Nat.mul_min_mul_right]; exact Nat.mul_le_mul_right _ (by omega)
theorem upD_ok (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E) (l : c * P.E ≤ tip) (a x t) (u : x.rx = true → t < (tip / G + 1) * G)
    (v : x.rx = false → t < min (c * P.E) (capD P bt Λ x)) : t / P.E < upD P bt Λ c tip a x := by
  have p : 0 < P.E := Nat.two_pow_pos _
  unfold upD; cases r : x.rx
  · have v := v r
    split; split
    · rwa [capD, ite_eq_left ‹_›, Nat.mul_min_mul_right, ← Nat.div_lt_iff_lt_mul p] at v
    · exact (Nat.div_lt_iff_lt_mul p).2 (by omega)
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · rw [← al t, ← al tip]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul G0).2 (u r)))))
/-- A DAY. After any servers and blocks, one Sync on the true tables ends; it holds only facts of the record, all of Cr, all that lists and mints give and what follows
    from every hit on a fact that is no baton; and the whole record with all hits if batons are spent as Send spends them. -/
theorem day_exact (on : ∀ c, P.off c = false) (nd : (bs.map (·.2.A o)).Nodup) (G0 : 0 < G) (al : ∀ t, t / G * G / P.E = t / P.E) (T : Td o P Hs X au vr tip bs ms)
    (g : StoredH o P Hs X au vr k G dg (capD P bt Λ) bs ms tr a) (l : c * P.E ≤ tip) (l' : min a.h (P.x tip * P.E) ≤ c * P.E)
    (nc : ∀ w l, a.seen[w]? = some l → dg l = dg (X.lists o P G bs w) → l = X.lists o P G bs w) : let R := RcH o P Hs X au vr k bs ms
    ∃ a', X.day o P Hs au vr G dg bt Λ c (bs.length + 1) tr (X.indexH o P G dg k tip bs ms) a = some a' ∧ (∀ x ∈ a'.S, R x) ∧
      (∀ m ∈ a'.dead, ∃ b ∈ bs, b.1 = m.1 ∧ (YH).hit m.2 (V b) = true) ∧ (∀ y ∈ X.got o P Hs au vr bs, X.rcvF o au vr (X.hed o y.1) y.2 ⊆ a'.S) ∧ baseH o P X au vr k bs ms ⊆ a'.S ∧
      (∀ x ∈ a'.S, bt x = false → ∀ b ∈ bs, (YH).hit x (V b) = true → (b.1, x) ∈ a'.dead ∧ (YH).next x (V b) ⊆ a'.S) ∧
      ((∀ x, R x → bt x = true → ∀ b ∈ bs, (YH).hit x (V b) = true → (filed P b).head? = some (X.wordF o P Hs x (b.1 / P.E)) ∧
        (.own (X.hed o b) ∈ baseH o P X au vr k bs ms ∨ ∃ t y, R (.hld t y) ∧ bt (.hld t y) = false ∧ (YH).hit (.hld t y) (V b) = true)) →
        ∀ x, R x → x ∈ a'.S ∧ ∀ b ∈ bs, (YH).hit x (V b) = true → (b.1, x) ∈ a'.dead) := by
  intro R
  obtain ⟨a0, a', e, p, q, st⟩ := passes_end on nd G0 al T lzD (upD_ok G0 al l) (g.fork (Nat.min_le_right ..)) (Nat.lt_succ_of_le (length_filter_le ..))
    fun w u v => nc w u (Option.ite_none_right_eq_some.1 (getElem?_take.symm.trans v)).2
  have h0 : (X.backH o P Hs au vr G tip a0).h ≤ c * P.E := by
    obtain rfl | p := p <;> simp only [backH, on, Bool.false_eq_true, ite_false] <;> omega
  have u x : tip / P.E < upD P bt Λ c tip (X.backH o P Hs au vr G tip a0) x ∨ ∃ t, (t, x) ∈ (X.backH o P Hs au vr G tip a0).dead := by
    unfold upD; split
    · next v => obtain ⟨m, v, w⟩ := any_eq_true.1 (Bool.and_eq_true_iff.1 v).2; exact .inr ⟨m.1, beq_iff_eq.1 w ▸ v⟩
    · exact .inl (Nat.lt_succ_self _)
  exact ⟨a', e, q.tru, q.dead, q.got, (append_subset.1 q.base).2, fun x m n b mb v => (u x).elim (fun u => q.step x m b mb v (.inr ((Nat.lt_or_ge _ _).imp_right fun _ =>
      ⟨by omega, Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_of_lt (T.tip.2 b mb))) u, by simp [lazyD, n]⟩))) fun ⟨t, u⟩ => q.old x m b mb v t u,
    fun sd x r => q.whole on T h0 u (fun _ _ _ => st) (fun x r b mb v z => (sd x r (Bool.and_eq_true_iff.1 z).1 b mb v).imp_right
      (·.imp_right fun ⟨t, y, r, n, v⟩ => ⟨t, y, r, by simp [lazyD, n], v⟩)) r⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.day_exact

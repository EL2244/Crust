import MainLines.Order
/-! Ledger games and the ledger theorem. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

/-- What the main line of a ledger game provides. Acc: the ledger is accepted. Reader: the reader
succeeds on all blocks. Sel: the selected proofs with labels. -/
structure Game (S : Sys) (t : Tree S.Query S.Ans) where
  fresh : ∀ H, ((t.qlog H).map Prod.fst).Nodup
  Acc : t.Run → Prop
  Reader : t.Run → Prop
  Sel : t.Run → Finset S.Proof
  check : ∀ H, Acc H → Reader H → ∀ π ∈ Sel H, π.Check
  /-- untouched, and Derive accepted: all its queries were sampled with g = 0, in some order -/
  derive : ∀ H, Acc H → Reader H → ∀ π ∈ Sel H, π.trace ⊆ t.qlog H
  firsts : ∀ H, Acc H → Reader H → ∀ π ∈ Sel H, ∀ π' ∈ Sel H, (π.id, π.x, π.d 0) = (π'.id, π'.x, π'.d 0) → π = π'
  label : ∀ H, Acc H → Reader H → ∀ π ∈ Sel H, π.LabelOK

/-- W is a work factor for a finder whose version with tapes of length n has success succ n and mean time
time n. -/
def WorkFactor (W : ℝ) (succ time : ℕ → ℝ) : Prop := ∀ θ, (∀ n, time n ≤ θ) → ∀ n, succ n ≤ θ / W

/-- The problem C* (it contains C), the algorithm Brk and the meaning of a hit. -/
structure Break (S : Sys) (Run : Type) where
  Sol : Type
  Solved : Sol → Prop
  emb : S.Str × S.Str → Sol
  emb_ok : ∀ x, Coll S.h x → Solved (emb x)
  brk : Run → (S.Proof → Option S.Wit) → Sol
  Hit : Run → Sol → Prop

namespace MainLine
variable {S : Sys} (M : MainLine S)
/-- The witnesses that Ext returns. -/
noncomputable def wits (H : M.Run) (tp : M.Tapes) (π : S.Proof) : Option S.Wit :=
  if π ∈ M.Out H then (match M.Ext H tp π with | .wit w => some w | _ => none) else none
/-- Ext followed by Brk. -/
noncomputable def ExtBrk (b : Break S M.Run) (H : M.Run) (tp : M.Tapes) : b.Sol :=
  if h : ∃ x, Coll S.h x ∧ ∃ π ∈ M.Out H, M.Ext H tp π = .coll x then b.emb h.choose else b.brk H (M.wits H tp)
/-- Its time in units of T: the runs, Brk, and one unit for each opened proof. -/
noncomputable def ExtBrkTime (H : M.Run) (tp : M.Tapes) : ℝ := M.ExtRuns H tp + 1 + #(M.Out H)
end MainLine

namespace Game
variable {S : Sys} {t : Tree S.Query S.Ans} (G : Game S t)
def Open (H : t.Run) : Prop := G.Reader H ∧ Ordered t H
/-- Out is the selection on accepted, open runs and empty otherwise. It meets the definition of a main line. -/
noncomputable def line : MainLine S where
  t := t
  Out H := if G.Acc H ∧ G.Open H then G.Sel H else ∅
  fresh := G.fresh
  check H π h := by
    split_ifs at h with c
    exacts [G.check H c.1 c.2.1 π h, absurd h (notMem_empty _)]
  order H π h := by
    split_ifs at h with c
    exacts [c.2.2 π (G.derive H c.1 c.2.1 π h), absurd h (notMem_empty _)]
  firsts H π h π' h' e := by
    split_ifs at h h' with c
    · obtain ⟨e1, e2, e3⟩ := Sys.Proof.of_q e
      exact G.firsts H c.1 c.2.1 π h π' h' (by rw [e1, e2, Sys.Proof.d_eq e3])
    · exact absurd h (notMem_empty _)
  label H π h := by
    split_ifs at h with c
    exacts [G.label H c.1 c.2.1 π h, absurd h (notMem_empty _)]
/-- Win is an event of accepted runs, witnessed outside Short. -/
def Witnessed (b : Break S t.Run) (Win Short : t.Run → Prop) : Prop :=
  (∀ H, Win H → G.Acc H) ∧ ∀ H, G.Open H → Win H → ¬ Short H → ∀ w : S.Proof → Option S.Wit,
    (∀ π ∈ G.Sel H, ∃ z, w π = some z ∧ π.Witness z) → b.Solved (b.brk H w) ∨ b.Hit H (b.brk H w)

/-- The hypotheses of the ledger theorem on queries and the reader; m bounds the maximum over kinds. -/
structure Params (Q : ℕ) (κ T Wc m : ℝ) (W : S.Ty → ℕ → ℝ) : Prop where
  hQ : ∀ H, t.nq H ≤ Q
  hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ κ
  T0 : 0 ≤ T
  K1 : ∀ id, 1 ≤ S.K id 0
  m0 : 0 ≤ m
  hm : ∀ id, ∀ i ≤ (S.iop id).last, S.K id i / 2 ^ S.b id i *
    ((S.iop id).ε i + T / W id i + (if i = 0 then ((S.iop id).ℓ + 1) / Wc else 0) * T) ≤ m

/-- The union bound of the ledger theorem, before work factors. -/
theorem win_le (b : Break S t.Run) (Win Short : t.Run → Prop) (hw : G.Witnessed b Win Short) (n : ℕ) :
    G.line.law.P Win ≤ G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) + G.line.law.P (fun H => ¬ Ordered t H) +
      G.line.law.P Short +
      G.line.Pr n (fun H tp => (∀ π ∈ G.line.Out H, G.line.Ext H tp π ≠ .nothing) ∧ b.Hit H (G.line.ExtBrk b H tp)) +
      G.line.Pr n (fun H tp => ¬ G.line.ExtOk H tp) +
      G.line.Pr n fun H tp => G.line.ExtOk H tp ∧ b.Solved (G.line.ExtBrk b H tp) := by
  unfold Law.P MainLine.Pr
  simp only [← G.line.Mean_run n, ← MainLine.Mean_add]
  refine G.line.Mean_mono n fun H tp _ => ?_
  have key : Win H → (((((G.Acc H ∧ ¬ G.Reader H) ∨ ¬ Ordered t H) ∨ Short H) ∨
      (∀ π ∈ G.line.Out H, G.line.Ext H tp π ≠ .nothing) ∧ b.Hit H (G.line.ExtBrk b H tp)) ∨
      ¬ G.line.ExtOk H tp) ∨ G.line.ExtOk H tp ∧ b.Solved (G.line.ExtBrk b H tp) := by
    intro win
    by_contra hc
    simp only [not_or, not_and, not_not] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    have acc := hw.1 H win
    have rd : G.Open H := ⟨c1 acc, c2⟩
    unfold MainLine.ExtBrk at c4 c6
    split_ifs at c4 c6 with h
    · exact c6 c5 (b.emb_ok _ h.choose_spec.1)
    · have all := c5.resolve_left fun ⟨π, hπ, x, h1, h2⟩ => h ⟨x, h2, π, hπ, h1⟩
      refine (hw.2 H rd win c3 _ fun π hπ => ?_).elim (c6 c5) (c4 fun π hπ e => ?_)
      · have hπ' : π ∈ G.line.Out H := by simpa only [line, if_pos (And.intro acc rd)] using hπ
        obtain ⟨w, h1, h2⟩ := all π hπ'
        exact ⟨w, by simp only [MainLine.wits, if_pos hπ', h1], h2⟩
      · obtain ⟨w, h1, -⟩ := all π hπ
        cases h1.symm.trans e
  refine (ind_mono key).trans ?_
  iterate 4 refine (ind_or _ _).trans (add_le_add ?_ le_rfl)
  exact ind_or _ _

theorem cost_ExtBrk (K1 : ∀ id, 1 ≤ S.K id 0) (n : ℕ) :
    G.line.Mean n G.line.ExtBrkTime ≤ 2 + ∑ id, S.K id 0 * ((S.iop id).ℓ + 1) * G.line.N id 0 := by
  set M := G.line
  unfold MainLine.ExtBrkTime
  rw [M.Mean_add, M.Mean_add, M.Mean_const, M.Mean_run]
  have : ∑ id, M.N id 0 ≤ ∑ id, S.K id 0 * M.N id 0 := sum_le_sum fun id _ =>
    le_mul_of_one_le_left (M.N_nonneg id 0) (by exact_mod_cast K1 id)
  simp only [mul_add, add_mul, mul_one, sum_add_distrib]
  linarith [M.cost_Ext n, M.cost_Dec]

theorem assemble (b : Break S t.Run) (Win Short : t.Run → Prop) (hw : G.Witnessed b Win Short)
    {Q : ℕ} {κ T Wc m ξ Δ : ℝ} {W : S.Ty → ℕ → ℝ} (h : G.Params Q κ T Wc m W)
    (hδ : ∀ n, S.sumKinds (fun id i => G.line.Pr n (G.line.FWin id i)) ≤
      S.sumKinds (fun id i => T * (1 + S.K id i * G.line.N id i) / W id i) + Δ)
    (hc : ∀ n, G.line.Pr n (fun H tp => G.line.ExtOk H tp ∧ b.Solved (G.line.ExtBrk b H tp)) ≤
      T * (2 + ∑ id, S.K id 0 * ((S.iop id).ℓ + 1) * G.line.N id 0) / Wc)
    (hξ : ∀ n, G.line.Pr n (fun H tp => (∀ π ∈ G.line.Out H, G.line.Ext H tp π ≠ .nothing) ∧
      b.Hit H (G.line.ExtBrk b H tp)) ≤ ξ) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short + ξ + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc + Δ := by
  set M := G.line with hM
  have bud := M.query_budget Q h.hQ (fun id i => S.K id i * ((S.iop id).ε i + T / W id i +
    (if i = 0 then ((S.iop id).ℓ + 1) / Wc else 0) * T)) m h.m0 fun id i hi => by
      refine le_trans (le_of_eq ?_) (h.hm id i hi); rw [one_div, inv_pow]; ring
  have split : S.sumKinds (fun id i => S.K id i * (S.iop id).ε i * M.N id i + T * (1 + S.K id i * M.N id i) / W id i) +
      T * (2 + ∑ id, S.K id 0 * ((S.iop id).ℓ + 1) * M.N id 0) / Wc =
      S.sumKinds (fun id i => S.K id i * ((S.iop id).ε i + T / W id i +
        (if i = 0 then ((S.iop id).ℓ + 1) / Wc else 0) * T) * M.N id i) +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc := by
    rw [mul_add, add_div, mul_sum, sum_div, ← S.sumKinds_first, add_comm (T * 2 / Wc), ← add_assoc, ← S.sumKinds_add,
      ← S.sumKinds_add, mul_comm T 2]
    congr 2; funext id i
    split_ifs with h0
    · subst h0; ring
    · ring
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (M.draws / η)
  have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have small : M.draws / (n + 1 : ℕ) ≤ η := by
    rw [div_le_iff₀ n0]; rw [div_lt_iff₀ hη] at hn; push_cast; nlinarith
  have e1 := G.win_le b Win Short hw (n + 1)
  have e2 := M.all_witness_error (n + 1) n.succ_pos
  have e3 := hδ (n + 1)
  rw [S.sumKinds_add] at e2 split
  have e4 : M.law.P (fun H => ¬ Ordered t H) ≤ _ := order_lemma t G.fresh Q h.hQ
  linarith [h.hκ, hξ (n + 1), hc (n + 1)]
end Game
end TapeTheorems

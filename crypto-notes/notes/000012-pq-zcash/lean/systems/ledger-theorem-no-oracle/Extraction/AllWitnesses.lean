import MainLines.Candidates
/-! The all-witnesses theorem and the query budget. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

theorem Law.E_listSum {α ι : Type} [Fintype α] (μ : Law α) (l : List ι) (f : ι → α → ℝ) :
    μ.E (fun a => (l.map fun e => f e a).sum) = (l.map fun e => μ.E (f e)).sum := by
  induction l with
  | nil => simp [Law.E_const]
  | cons e l ih => simp only [List.map_cons, List.sum_cons, Law.E_add, ih]
theorem fReads_le_eReads {Ω V : Type} (val : Ω → Option V) (K : ℕ) (pos : Ω → Finset ℕ) (u : V) (W : Finset ℕ)
    (l : List Ω) : fReads val K u ∅ l ≤ eReads val K pos u W l := by
  unfold eReads; split_ifs
  · exact (Nat.sInf_mem (s := {j | fReads val K u ∅ l ≤ j ∧ (W ⊆ opened val pos u (l.take j) ∨ j = l.length)})
      ⟨l.length, fReads_le val K u l ∅, Or.inr rfl⟩).1
  · exact le_rfl

namespace Sys
variable (S : Sys)
theorem sumKinds_mono {f g : S.Ty → ℕ → ℝ} (h : ∀ id, ∀ i ≤ (S.iop id).last, f id i ≤ g id i) :
    S.sumKinds f ≤ S.sumKinds g :=
  sum_le_sum fun id _ => sum_le_sum fun i hi => h id i (Nat.lt_succ_iff.mp (mem_range.mp hi))
theorem sumKinds_add (f g : S.Ty → ℕ → ℝ) :
    S.sumKinds (fun id i => f id i + g id i) = S.sumKinds f + S.sumKinds g := by
  simp only [sumKinds, sum_add_distrib]
theorem sumKinds_first (f : S.Ty → ℝ) : S.sumKinds (fun id i => if i = 0 then f id else 0) = ∑ id, f id := by
  simp [sumKinds]
theorem le_sumKinds {f : S.Ty → ℕ → ℝ} (h0 : ∀ id i, 0 ≤ f id i) (id : S.Ty) (i : ℕ) (hi : i ≤ (S.iop id).last) :
    f id i ≤ S.sumKinds f :=
  (single_le_sum (f := f id) (fun _ _ => h0 _ _) (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
    (single_le_sum (f := fun id => ∑ i ∈ range ((S.iop id).last + 1), f id i)
      (fun _ _ => sum_nonneg fun _ _ => h0 _ _) (mem_univ id))
theorem sumKinds_nonneg {f : S.Ty → ℕ → ℝ} (h0 : ∀ id i, 0 ≤ f id i) : 0 ≤ S.sumKinds f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h0 _ _
theorem P_chal (q : S.Query) (A : S.Chal → Prop) :
    (S.oracle.law q).P (fun a => A a.2) = ((S.iop q.id).law q.i).P A := by
  simp only [oracle, Law.P, Law.E_prod, Law.E_const]
end Sys

namespace MainLine
open Sys.Proof
variable {S : Sys} (M : MainLine S)
noncomputable abbrev reach (s : M.Fork) : ℝ := M.t.reach S.oracle s

/-- N_i = Σ_s Pr[s] over kind i. -/
theorem N_eq (id : S.Ty) (i : ℕ) :
    M.N id i = ∑ s, M.reach s * ind ((M.t.qry s).id = id ∧ (M.t.qry s).i = i) := by
  have := M.t.lift_ans S.oracle fun s _ => ind ((M.t.qry s).id = id ∧ (M.t.qry s).i = i)
  simp only [Law.E_const] at this
  simpa only [N, Tree.qlog, List.map_map, Function.comp_def] using this
theorem N_nonneg (id : S.Ty) (i : ℕ) : 0 ≤ M.N id i := by
  rw [N_eq]; exact sum_nonneg fun s _ => mul_nonneg (Tree.reach_nonneg _ _ s) (ind_nonneg _)
theorem sum_forks (f : S.Ty → ℕ → ℝ) : S.sumKinds (fun id i => f id i * M.N id i) =
    ∑ s, M.reach s * if (M.t.qry s).i ≤ (S.iop (M.t.qry s).id).last then f (M.t.qry s).id (M.t.qry s).i else 0 := by
  simp only [Sys.sumKinds, N_eq, mul_sum]
  rw [sum_congr rfl fun id _ => sum_comm, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (M.t.qry s).id]
  · split_ifs with hi
    · rw [sum_eq_single (M.t.qry s).i]
      · simp [ind, mul_comm]
      · intro j _ h; simp [ind, h.symm]
      · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) h
    · rw [mul_zero]; refine sum_eq_zero fun j hj => ?_
      have : (M.t.qry s).i ≠ j := by have := mem_range.mp hj; omega
      simp [ind, this]
  · intro id _ h; simp [ind, h.symm]
  · simp

/-- Query budget. -/
theorem query_budget (Q : ℕ) (hQ : ∀ H, M.t.nq H ≤ Q) (Λ : S.Ty → ℕ → ℝ) (m : ℝ) (m0 : 0 ≤ m)
    (hm : ∀ id, ∀ i ≤ (S.iop id).last, (1 / 2) ^ S.b id i * Λ id i ≤ m) :
    S.sumKinds (fun id i => Λ id i * M.N id i) ≤ Q * m := by
  rw [sum_forks]
  refine (M.t.budget S.oracle (fun q => if q.i ≤ (S.iop q.id).last then Λ q.id q.i else 0) m fun q => ?_).trans ?_
  · split_ifs with h
    · exact hm _ _ h
    · simpa using m0
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Law.E_le _ fun H => by exact_mod_cast hQ H) m0

/-! ### Error half, for every family of tapes -/
/-- f_(s,u) -/
noncomputable def tab (s : M.Fork) (u : S.Val) (l : List M.Run) (p : ℕ) : S.Sym :=
  ((M.table s u p l).map (·.col)).getD default
/-- The bad set of a candidate; l holds the draws that make its table and chain. -/
def bad (l : List M.Run) (id : S.Ty) (X : S.Stmt × S.Port) (c : List (S.Chal × S.Msg)) (s : M.Fork) (u : S.Val)
    (ρ : S.Chal) : Prop :=
  let I := S.iop id
  let Acc (j : ℕ) (ρ : S.Chal) := I.pos ρ ⊆ opened (M.val s) (M.posAt s) u (l.take j) ∧ I.V X c ρ (M.tab s u l)
  if c.length < I.last then I.B X (M.tab s u l) c ρ else ∃ j, (I.law I.last).P (Acc j) ≤ I.ε I.last ∧ Acc j ρ
theorem bad_small (tp : List M.Run) (id X c s u) (hc : c.length ≤ (S.iop id).last) :
    ((S.iop id).law c.length).P (M.bad tp id X c s u) ≤ (S.iop id).ε c.length := by
  unfold bad
  by_cases h : c.length < (S.iop id).last
  · simp only [h, if_true]; exact (S.iop id).B_small _ _ _ h
  · simp only [h, if_false]
    rw [show c.length = (S.iop id).last by omega]
    exact chain _ _ (fun i j hij ρ hρ => ⟨hρ.1.trans (opened_mono _ _ _ _ hij), hρ.2⟩) _ ((S.iop id).ε0 _)
/-- B(s, u) -/
def BadAt (tp : M.Fork → S.Val → List M.Run) (s : M.Fork) (u : S.Val) (ρ : S.Chal) : Prop :=
  ∃ H π s1, M.At s H π ∧ π.val (M.t.qry s).i = u ∧ M.node H π 0 = some s1 ∧
    M.bad (tp s1 (π.val 0)) π.id (π.x, π.y) (π.c (M.t.qry s).i) s1 (π.val 0) ρ
theorem badAt_small (tp : M.Fork → S.Val → List M.Run) (s : M.Fork) (u : S.Val) :
    ((S.iop (M.t.qry s).id).law (M.t.qry s).i).P (M.BadAt tp s u) ≤
    if (M.t.qry s).i ≤ (S.iop (M.t.qry s).id).last then (S.iop (M.t.qry s).id).ε (M.t.qry s).i else 0 := by
  by_cases h : ∃ H π s1, M.At s H π ∧ π.val (M.t.qry s).i = u ∧ M.node H π 0 = some s1
  · obtain ⟨H0, π0, s0, h0, v0, n0⟩ := h
    have hi : (M.t.qry s).i ≤ (S.iop π0.id).last := h0.2.2.1
    have := M.bad_small (tp s0 (π0.val 0)) π0.id (π0.x, π0.y) (π0.c (M.t.qry s).i) s0 (π0.val 0) (by simpa using hi)
    rw [c_length] at this
    rw [h0.id, if_pos hi]
    refine (Law.P_mono _ ?_).trans this
    rintro ρ ⟨H, π, s1, h1, v1, n1, hb⟩
    obtain ⟨e1, e2, -, e3, e4⟩ := M.candidates h1 h0
    obtain ⟨eτ, eβ⟩ := Prod.mk.inj (v1.trans v0.symm)
    obtain rfl : s1 = s0 := Option.some.inj (n1.symm.trans (e4.trans n0))
    rwa [e1, e2, (of_τ eτ).1, c_eq eτ e3, show π.val 0 = π0.val 0 from Prod.ext (τ_zero eτ) eβ] at hb
  · refine (Law.P_mono _ (B := fun _ => False) ?_).trans ?_
    · rintro ρ ⟨H, π, s1, h1, v1, n1, -⟩; exact h ⟨H, π, s1, h1, v1, n1⟩
    · rw [Law.P_false]; split_ifs; exacts [(S.iop _).ε0 _, le_rfl]
/-- The event Bad: lists come from tp, tables from tb. -/
def Bad (H : M.Run) (tp : M.Tapes) (tb : M.Fork → S.Val → List M.Run) : Prop :=
  ∃ e ∈ M.t.log H, ∃ u ∈ lst (M.val e.1) (S.K (M.t.qry e.1).id (M.t.qry e.1).i) ∅ (tp e.1), M.BadAt tb e.1 u e.2.2
theorem bad_prob (tp : M.Tapes) (tb : M.Fork → S.Val → List M.Run) :
    M.law.P (fun H => M.Bad H tp tb) ≤ S.sumKinds fun id i => S.K id i * (S.iop id).ε i * M.N id i := by
  rw [sum_forks]
  refine (M.t.union S.oracle fun s a => ∃ u ∈ lst (M.val s) (S.K (M.t.qry s).id (M.t.qry s).i) ∅ (tp s),
    M.BadAt tb s u a.2).trans (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (Tree.reach_nonneg _ _ s))
  refine (Law.P_exists _ _ _).trans ((sum_le_sum fun u _ => (S.P_chal _ _).trans_le (M.badAt_small tb s u)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  split_ifs
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast lst_card _ _ _) ((S.iop _).ε0 _)
  · simp

/-- Correctness for one proof: all its values are listed, its positions are covered, Bad fails. -/
theorem close_ok {H : M.Run} {tp : M.Tapes} {src : M.Fork → S.Val → List M.Run} {π : S.Proof} {s : M.Fork} {j : ℕ}
    (hπ : π ∈ M.Out H) (hl : ∀ i ≤ π.last, M.Fil i H tp π = .pass) (hs : M.node H π 0 = some s)
    (cov : π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) ((src s (π.val 0)).take j)) (hb : ¬ M.Bad H tp src) :
    (∃ x, M.close s π ((src s (π.val 0)).take j) = .coll x ∧ Coll S.h x) ∨
    ∃ w, M.close s π ((src s (π.val 0)).take j) = .wit w ∧ π.Witness w := by
  obtain ⟨hat, h0⟩ := M.at_of_node hπ (Nat.zero_le _) hs
  have nb : ∀ i ≤ π.last, ¬ M.bad (src s (π.val 0)) π.id (π.x, π.y) (π.c i) s (π.val 0) (π.ρ i) := by
    intro i hi hbad
    obtain ⟨si, h1, h2⟩ := M.node_spec hπ i hi
    obtain ⟨h3, h4⟩ := M.at_of_node hπ hi h1
    have := hl i hi
    simp only [Fil, h1, Option.elim_some, pass_iff] at this
    exact hb ⟨_, h2, π.val i, by simpa only [h3.id, h4] using this, H, π, s, h3, by rw [h4], hs, by rw [h4]; exact hbad⟩
  generalize src s (π.val 0) = l at cov nb ⊢
  unfold close
  obtain ⟨-, c2, c3⟩ := M.check H π hπ
  split_ifs with hz
  · left
    refine ⟨_, rfl, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hz.choose_spec
    obtain ⟨H', π', hat', hv, hp, ho⟩ := M.table_src _ _ _ _ h2
    obtain ⟨n', r'⟩ := (M.check H' π' hat'.2.1).2.1 _ hp
    obtain ⟨n, r⟩ := c2 _ h1
    rw [h0] at hv
    rw [ho] at n' r'
    refine clash_coll _ _ S.node_inj _ _ _ _ _ (fun e => h3 (Prod.mk.inj (S.leaf_inj e)).2) ?_ ?_
    · rw [n, n', ← hat.id, hat'.id]
    · rw [r, r', (of_τ (Prod.mk.inj hv).1).2]
  · right
    refine ⟨_, rfl, ?_⟩
    have tb := fun p => M.table_append s (π.val 0) p (l.take j) (l.drop j)
    simp only [List.take_append_drop] at tb
    have res : (fun p => (M.table s (π.val 0) p (l.take j)).map (·.col)) = fun p =>
        if p ∈ opened (M.val s) (M.posAt s) (π.val 0) (l.take j) then some (M.tab s (π.val 0) l p) else none := by
      funext p; split_ifs with hp
      · obtain ⟨o, h1, h2⟩ := (tb p).1 hp; simp [tab, h1, h2]
      · simp [(tb p).2 hp]
    have acc : (S.iop π.id).V (π.x, π.y) (π.c π.last) (π.ρ π.last) (M.tab s (π.val 0) l) := by
      refine (S.iop π.id).V_local _ _ _ _ _ (fun p hp => ?_) c3
      obtain ⟨o, h1, h2⟩ := (tb p).1 (cov hp)
      have : o.col = (π.opn p).col := by by_contra hne; exact hz ⟨(p, o), hp, h1, hne⟩
      simp [tab, h2, this]
    rw [res]
    refine (S.iop π.id).CK _ _ _ (c_length _) (good fun i hi hB => nb i hi.le ?_) _ ?_ ?_
    · unfold bad; simp only [c_length]; rw [if_pos hi]; exact hB
    · intro p hp
      obtain ⟨a, -, -, hp⟩ := (mem_opened _ _ _ _ _).mp hp
      exact hat.id ▸ M.posAt_sub s a hp
    · by_contra hsm
      refine nb _ le_rfl ?_
      unfold bad; simp only [c_length]; rw [if_neg (show ¬ π.last < (S.iop π.id).last from lt_irrefl _)]
      exact ⟨j, not_lt.mp hsm, cov, acc⟩

theorem correct {H : M.Run} {tp : M.Tapes} {src : M.Fork → S.Val → List M.Run} {π : S.Proof} (hπ : π ∈ M.Out H)
    (hl : ∀ i ≤ π.last, M.Fil i H tp π = .pass) (hne : M.Ext H tp π ≠ .nothing)
    (hsrc : ∀ s, M.node H π 0 = some s → src s (π.val 0) = tp s) (hb : ¬ M.Bad H tp src) :
    (∃ x, M.Ext H tp π = .coll x ∧ Coll S.h x) ∨ ∃ w, M.Ext H tp π = .wit w ∧ π.Witness w := by
  obtain ⟨s, hs, -⟩ := M.node_spec hπ 0 (Nat.zero_le _)
  simp only [Ext, hs, Option.elim_some, finish] at hne ⊢
  split_ifs at hne ⊢ with c
  · generalize M.reads s π (tp s) = j at c
    rw [← hsrc s hs] at c ⊢
    exact M.close_ok hπ hl hs c.2 hb
  · exact absurd rfl hne
/-- After a pass, Ext returns nothing only if it read the whole tape. -/
theorem nothing_reads {H : M.Run} {tp : M.Tapes} {π : S.Proof} {s : M.Fork} (hs : M.node H π 0 = some s)
    (hp : M.Fil 0 H tp π = .pass) (hE : M.Ext H tp π = .nothing) : M.reads s π (tp s) = (tp s).length := by
  simp only [Fil, Ext, hs, Option.elim_some] at hp hE
  refine (eReads_spec _ _ _ _ _ _ hp).resolve_left fun cov => ?_
  have pass := (pass_iff _ _ _ _).mpr (pass_take _ _ _ _ _ _ hp (fReads_le_eReads _ _ (M.posAt s) _ π.pos _))
  unfold finish close at hE
  rw [if_pos ⟨pass, cov⟩] at hE
  split_ifs at hE

/-- The all-witnesses theorem, error half, for every family of finite tapes. -/
theorem error_half (tp : M.Tapes) :
    M.law.P (fun H => (∀ π ∈ M.Out H, (∀ i ≤ π.last, M.Fil i H tp π = .pass) ∧ M.Ext H tp π ≠ .nothing) ∧ ¬ M.ExtOk H tp) ≤
    S.sumKinds fun id i => S.K id i * (S.iop id).ε i * M.N id i := by
  refine (Law.P_mono _ fun H ⟨h1, h2⟩ => ?_).trans (M.bad_prob tp fun s _ => tp s)
  by_contra hb
  apply h2
  by_cases hc : ∃ π ∈ M.Out H, ∃ x, M.Ext H tp π = .coll x ∧ Coll S.h x
  · exact Or.inl hc
  · exact Or.inr fun π hπ => (M.correct hπ (h1 π hπ).1 (h1 π hπ).2 (fun _ _ => rfl) hb).resolve_left fun h => hc ⟨π, hπ, h⟩

/-- A failure of a filter of F_i solves S_i. -/
theorem fail_solves {H : M.Run} {tp : M.Tapes} {π : S.Proof} {i : ℕ} {U : Finset S.Val} (hπ : π ∈ M.Out H)
    (hi : i ≤ π.last) (h : M.Fil i H tp π = .fail U) : S.Solves π.id i (insert (π.val i) U) := by
  obtain ⟨s, hs, -⟩ := M.node_spec hπ i hi
  obtain ⟨hat, rfl⟩ := M.at_of_node hπ hi hs
  simp only [Fil, hs, Option.elim_some] at h
  obtain ⟨h1, h2⟩ := fail_spec _ _ _ _ _ h
  rw [← hat.id] at h1 ⊢
  refine M.values_solve s _ (fun u hu => ?_) (by convert h1)
  rcases mem_insert.mp hu with rfl | hu
  · exact ⟨H, hat.val⟩
  · obtain ⟨a, -, ha⟩ := h2 u hu; exact ⟨a, ha⟩

/-! ### Cost half -/
theorem Mean_mono (n : ℕ) {f g : M.Run → M.Tapes → ℝ} (h : ∀ H tp, (∀ s, (tp s).length = n) → f H tp ≤ g H tp) :
    M.Mean n f ≤ M.Mean n g := Law.E_mono _ fun _ => h _ _ fun _ => by simp
theorem Mean_add (n : ℕ) (f g : M.Run → M.Tapes → ℝ) :
    M.Mean n (fun H tp => f H tp + g H tp) = M.Mean n f + M.Mean n g := Law.E_add _ _ _
theorem Mean_sub (n : ℕ) (f g : M.Run → M.Tapes → ℝ) :
    M.Mean n (fun H tp => f H tp - g H tp) = M.Mean n f - M.Mean n g := Law.E_sub _ _ _
theorem Mean_div (n : ℕ) (f : M.Run → M.Tapes → ℝ) (c : ℝ) :
    M.Mean n (fun H tp => f H tp / c) = M.Mean n f / c := Law.E_div _ _ _
theorem Mean_mul (n : ℕ) (c : ℝ) (f : M.Run → M.Tapes → ℝ) :
    M.Mean n (fun H tp => c * f H tp) = c * M.Mean n f := Law.E_mul _ _ _
theorem Mean_const (n : ℕ) (c : ℝ) : M.Mean n (fun _ _ => c) = c := Law.E_const _ _
theorem Mean_run (n : ℕ) (f : M.Run → ℝ) : M.Mean n (fun H _ => f H) = M.law.E f := by
  simp only [Mean, space, Law.E_prod, Law.E_const]
theorem Mean_kinds (n : ℕ) (f : S.Ty → ℕ → M.Run → M.Tapes → ℝ) :
    M.Mean n (fun H tp => S.sumKinds fun id i => f id i H tp) = S.sumKinds fun id i => M.Mean n (f id i) := by
  simp only [Mean, Sys.sumKinds, Law.E_sum]
theorem Mean_le (n : ℕ) {f : M.Run → M.Tapes → ℝ} {c : ℝ} (h : ∀ tp, M.law.E (fun H => f H tp) ≤ c) :
    M.Mean n f ≤ c := by
  simp only [Mean, space, Law.E_prod]; rw [Law.E_comm]; exact Law.E_le _ fun _ => h _
theorem Mean_log (n : ℕ) (G : M.Fork → M.Run → List M.Run → ℝ) :
    M.Mean n (fun H tp => ((M.t.log H).map fun e => G e.1 H (tp e.1)).sum) =
    ∑ s, M.reach s * (M.t.draw S.oracle s).E fun H => (M.t.draw S.oracle s).Ex n (G s H) := by
  rw [← M.t.lift_draw S.oracle fun s H => (M.t.draw S.oracle s).Ex n (G s H)]
  simp only [Mean, space, Law.E_prod]
  refine Law.E_congr _ fun H => ?_
  rw [Law.E_listSum]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  exact Law.E_pi (fun s => Law.pi fun _ : Fin n => M.t.draw S.oracle s) e.1 fun v => G e.1 H (List.ofFn v)
theorem sum_node (H : M.Run) (i : ℕ) (F : Finset S.Proof) (hF : ∀ π ∈ F, π ∈ M.Out H ∧ i ≤ π.last)
    (g : S.Proof → M.Fork → ℕ) (G : M.Fork → ℝ) (G0 : ∀ s, 0 ≤ G s)
    (hG : ∀ π ∈ F, ∀ s, M.At s H π → (M.t.qry s).i = i → g π s ≤ G s) :
    ((∑ π ∈ F, (M.node H π i).elim 0 (g π) : ℕ) : ℝ) ≤ ((M.t.log H).map fun e => G e.1).sum := by
  have nd : (M.t.log H).Nodup := List.Nodup.of_map _ (List.Nodup.of_map _ (M.fresh H))
  rw [← List.sum_toFinset _ nd]; push_cast
  have h1 : ∀ π ∈ F, (((M.node H π i).elim 0 (g π) : ℕ) : ℝ) ≤
      ∑ e ∈ (M.t.log H).toFinset, ind (M.prf e.1 H = some π) * G e.1 := by
    intro π hπ
    obtain ⟨s, hs, he⟩ := M.node_spec (hF π hπ).1 i (hF π hπ).2
    obtain ⟨hat, hi⟩ := M.at_of_node (hF π hπ).1 (hF π hπ).2 hs
    refine le_trans ?_ (single_le_sum (fun e _ => mul_nonneg (ind_nonneg _) (G0 _)) (List.mem_toFinset.mpr he))
    rw [hs, ind_pos (M.prf_eq.mpr hat), one_mul]; exact hG π hπ s hat hi
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]; refine sum_le_sum fun e _ => ?_
  rw [← sum_mul, sum_ind]
  refine mul_le_of_le_one_left (G0 _) ?_
  refine Nat.cast_le_one.mpr (card_le_one.mpr fun a ha b hb => ?_)
  exact Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

/-- A replay from s has the law of a run given that it goes through s, and reach s is Pr[s]. -/
theorem draw_cond (s : M.Fork) (f : M.Run → ℝ) :
    M.law.E (fun H => ind (M.On s H) * f H) = M.reach s * (M.t.draw S.oracle s).E f := by
  have := M.t.lift_draw S.oracle fun s' H => ind (s' = s) * f H
  rw [sum_eq_single s (fun s' _ h => by simp [ind_neg h, Law.E_const]) (by simp), ind_pos rfl] at this
  simp only [one_mul] at this
  rw [← this]; refine Law.E_congr _ fun H => ?_
  rw [← List.sum_toFinset _ (List.Nodup.of_map _ (List.Nodup.of_map _ (M.fresh H))), ← sum_mul]
  refine congrArg (· * f H) ?_
  by_cases h : M.On s H
  · obtain ⟨a, ha⟩ := h
    rw [ind_pos ⟨a, ha⟩, sum_eq_single (s, a) (fun e he ne => ind_neg fun e' =>
      ne (M.uniq (List.mem_toFinset.mp he) ha (congrArg _ e'))) (fun h => absurd (List.mem_toFinset.mpr ha) h), ind_pos rfl]
  · rw [ind_neg h, sum_eq_zero fun e he => ind_neg fun e' => h ⟨e.2, e' ▸ List.mem_toFinset.mp he⟩]
theorem reach_eq (s : M.Fork) : M.reach s = M.law.P (M.On s) := by
  simpa only [mul_one, Law.E_const, Law.P] using (M.draw_cond s fun _ => 1).symm
/-- Exchange at a fork point. -/
theorem exchange_at (s : M.Fork) (New : List M.Run → M.Run → Prop) (c n : ℕ)
    (hc : ∀ l : List M.Run, #{j ∈ range l.length | NewAt New l j} ≤ c) (read : M.Run → List M.Run → Finset ℕ)
    (hr : ∀ H l, ∀ j ∈ read H l, M.On s H ∧ j < l.length ∧ New (l.take j) H) :
    M.Mean n (fun H tp => #(read H (tp s))) ≤ c * M.law.P (M.On s) := by
  rw [← reach_eq, mul_comm]
  refine le_trans ?_ ((M.draw_cond s _).trans_le (mul_le_mul_of_nonneg_left
    (exchange _ New c n hc read fun H l j hj => (hr H l j hj).2) (Tree.reach_nonneg _ _ s)))
  simp only [Mean, space, Law.E_prod]
  refine Law.E_mono _ fun H => ((Law.E_pi (fun s => Law.pi fun _ : Fin n => M.t.draw S.oracle s) s
    fun v => #(read H (List.ofFn v))).trans_le ?_)
  by_cases h : M.On s H
  · rw [ind_pos h, one_mul]; rfl
  · rw [ind_neg h, zero_mul]
    exact Law.E_le _ fun v => by rw [eq_empty_of_forall_notMem fun j hj => h (hr _ _ j hj).1]; simp

/-- The all-witnesses theorem, runs of F_i. -/
theorem cost_F (n : ℕ) (id : S.Ty) (i : ℕ) (hi : i ≤ (S.iop id).last) :
    M.Mean n (fun H tp => M.FRuns id i H tp) ≤ 1 + S.K id i * M.N id i := by
  let G : M.Fork → M.Run → List M.Run → ℝ := fun s H l => ind ((M.t.qry s).id = id ∧ (M.t.qry s).i = i) *
    (((M.val s H).elim 0 fun u => fReads (M.val s) (S.K id i) u ∅ l : ℕ) : ℝ)
  refine (M.Mean_mono n (g := fun H tp => 1 + ((M.t.log H).map fun e => G e.1 H (tp e.1)).sum) fun H tp _ => ?_).trans ?_
  · rw [FRuns, Nat.cast_add, Nat.cast_one, add_le_add_iff_left]
    refine M.sum_node H i _ (fun π hπ => ?_) _ (fun s => G s H (tp s))
      (fun s => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)) fun π hπ s hat hs => ?_
    · obtain ⟨h1, rfl⟩ := mem_filter.mp hπ; exact ⟨h1, hi⟩
    · obtain ⟨h1, rfl⟩ := mem_filter.mp hπ
      simp only [G, hat.id, and_self, ind_pos trivial, hat.val, hs, Option.elim_some, one_mul, le_refl]
  · rw [Mean_add, Mean_const, Mean_log, N_eq, mul_sum, add_le_add_iff_left]
    refine sum_le_sum fun s _ => ?_
    simp only [G, Law.Ex_mul, Law.E_mul]
    rw [mul_comm (S.K id i : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (filter_cost _ _ _ _) (ind_nonneg _))
      (Tree.reach_nonneg _ _ s)

theorem sum_first (f : S.Ty → ℝ) :
    ∑ id, f id * M.N id 0 = ∑ s, M.reach s * (ind ((M.t.qry s).i = 0) * f (M.t.qry s).id) := by
  simp only [N_eq, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (M.t.qry s).id]
  · simp only [true_and]; ring
  · intro id _ h; simp [ind, h.symm]
  · simp
/-- The all-witnesses theorem, runs of Ext. -/
theorem cost_Ext (n : ℕ) :
    M.Mean n (fun H tp => M.ExtRuns H tp) ≤ 1 + ∑ id, S.K id 0 * (S.iop id).ℓ * M.N id 0 := by
  let G : M.Fork → M.Run → List M.Run → ℝ := fun s H l => ind ((M.t.qry s).i = 0) *
    (((M.val s H).elim 0 fun u => eReads (M.val s) (S.K (M.t.qry s).id 0) (M.posAt s) u (M.posAt s H) l : ℕ) : ℝ)
  refine (M.Mean_mono n (g := fun H tp => 1 + ((M.t.log H).map fun e => G e.1 H (tp e.1)).sum) fun H tp _ => ?_).trans ?_
  · rw [ExtRuns, Nat.cast_add, Nat.cast_one, add_le_add_iff_left]
    refine M.sum_node H 0 _ (fun π hπ => ⟨hπ, Nat.zero_le _⟩) _ (fun s => G s H (tp s))
      (fun s => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _)) fun π hπ s hat hs => ?_
    simp only [G, reads, ind_pos trivial, hat.val, hat.pos, hat.id, hs, Option.elim_some, one_mul, le_refl]
  · rw [Mean_add, Mean_const, Mean_log, sum_first, add_le_add_iff_left]
    refine sum_le_sum fun s _ => ?_
    simp only [G, Law.Ex_mul, Law.E_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (cover_cost _ _ _ _ _ (M.posAt_sub s) (fun a u h => ?_) n) (ind_nonneg _)) (Tree.reach_nonneg _ _ s)
    obtain ⟨π, hat, -⟩ := M.val_eq.mp h
    rw [hat.pos]; exact (S.iop π.id).pos_ne _
/-- The all-witnesses theorem, calls of Dec: at most one for each opened proof. -/
theorem cost_Dec : M.law.E (fun H => #(M.Out H)) ≤ ∑ id, M.N id 0 := by
  have := M.sum_first fun _ => 1
  simp only [one_mul, mul_one] at this
  have e := M.t.lift_ans S.oracle fun s _ => ind ((M.t.qry s).i = 0)
  simp only [Law.E_const] at e
  rw [this, ← e]
  refine Law.E_mono _ fun H => le_trans ?_ (M.sum_node H 0 (M.Out H) (fun π hπ => ⟨hπ, Nat.zero_le _⟩) (fun _ _ => 1)
    (fun s => ind ((M.t.qry s).i = 0)) (fun _ => ind_nonneg _) fun π _ s _ hs => by simp [ind_pos hs])
  rw [card_eq_sum_ones]
  exact_mod_cast sum_le_sum fun π hπ => by
    obtain ⟨s, hs, -⟩ := M.node_spec hπ 0 (Nat.zero_le _); simp [hs]

/-- A value that is not listed: a filter failed, or it read the whole tape. -/
theorem unlisted {H : M.Run} {tp : M.Tapes} {n : ℕ} (n0 : (0 : ℝ) < n) (len : ∀ s, (tp s).length = n) :
    ind (∃ π ∈ M.Out H, ∃ i ≤ π.last, M.Fil i H tp π ≠ .pass) ≤ S.sumKinds (fun id i => ind (M.FWin id i H tp)) +
      S.sumKinds (fun id i => (M.FRuns id i H tp : ℝ) - 1) / n := by
  have b0 : ∀ id i, 0 ≤ (M.FRuns id i H tp : ℝ) - 1 := fun id i => by
    rw [FRuns]; push_cast; simp only [add_sub_cancel_left]; positivity
  have k2 := S.sumKinds_nonneg fun id i => ind_nonneg (M.FWin id i H tp)
  have k4 := div_nonneg (S.sumKinds_nonneg b0) n0.le
  refine ind_le (by linarith) fun ⟨π, hπ, i, hi, hne⟩ => ?_
  cases hv : M.Fil i H tp π with
  | pass => exact absurd hv hne
  | fail U =>
    have := S.le_sumKinds (fun id i => ind_nonneg (M.FWin id i H tp)) π.id i hi
    rw [ind_pos ⟨π, hπ, rfl, U, hv⟩] at this; linarith
  | undecided =>
    obtain ⟨s, hs, -⟩ := M.node_spec hπ i hi
    simp only [Fil, hs, Option.elim_some] at hv
    have h2 : n ≤ ∑ π' ∈ M.Out H with π'.id = π.id,
        (M.node H π' i).elim 0 fun s => fReads (M.val s) (S.K π'.id i) (π'.val i) ∅ (tp s) := by
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hπ, rfl⟩))
      simp [hs, undecided_reads _ _ _ _ _ hv, len s]
    have h3 : (n : ℝ) ≤ (M.FRuns π.id i H tp : ℝ) - 1 := by
      rw [FRuns, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]; exact_mod_cast h2
    have := (one_le_div n0).mpr (h3.trans (S.le_sumKinds b0 π.id i hi))
    linarith
theorem unlisted_prob (n : ℕ) (hn : 0 < n) : M.Pr n (fun H tp => ∃ π ∈ M.Out H, ∃ i ≤ π.last, M.Fil i H tp π ≠ .pass) ≤
    S.sumKinds (fun id i => M.Pr n (M.FWin id i)) + S.sumKinds (fun id i => S.K id i * M.N id i) / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (M.Mean_mono n fun H tp len => M.unlisted n0 len).trans ?_
  rw [Mean_add, Mean_div, Mean_kinds, Mean_kinds]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (S.sumKinds_mono fun id i hi => ?_) n0.le)
  rw [Mean_sub, Mean_const]; linarith [M.cost_F n id i hi]

/-- The mean number of draws that all readings take. -/
noncomputable def draws : ℝ :=
  S.sumKinds (fun id i => S.K id i * M.N id i) + ∑ id, S.K id 0 * (S.iop id).ℓ * M.N id 0

/-- The all-witnesses theorem, failure probability with tapes of n draws. -/
theorem all_witness_error (n : ℕ) (hn : 0 < n) : M.Pr n (fun H tp => ¬ M.ExtOk H tp) ≤
    S.sumKinds (fun id i => S.K id i * (S.iop id).ε i * M.N id i + M.Pr n (M.FWin id i)) + M.draws / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  let X := fun H tp => (∀ π ∈ M.Out H, (∀ i ≤ π.last, M.Fil i H tp π = .pass) ∧ M.Ext H tp π ≠ .nothing) ∧ ¬ M.ExtOk H tp
  refine (M.Mean_mono n (g := fun H tp => ind (X H tp) + S.sumKinds (fun id i => ind (M.FWin id i H tp)) +
    (S.sumKinds (fun id i => (M.FRuns id i H tp : ℝ) - 1) + ((M.ExtRuns H tp : ℝ) - 1)) / n) fun H tp len => ?_).trans ?_
  · have b0 : ∀ id i, 0 ≤ (M.FRuns id i H tp : ℝ) - 1 := fun id i => by
      rw [FRuns]; push_cast; simp only [add_sub_cancel_left]; positivity
    have e0 : 0 ≤ (M.ExtRuns H tp : ℝ) - 1 := by rw [ExtRuns]; push_cast; simp only [add_sub_cancel_left]; positivity
    have k1 := ind_nonneg (X H tp)
    have k2 := S.sumKinds_nonneg fun id i => ind_nonneg (M.FWin id i H tp)
    have k3 := S.sumKinds_nonneg b0
    have k4 := div_nonneg (add_nonneg k3 e0) n0.le
    refine ind_le (by linarith) fun hno => ?_
    by_cases hX : X H tp
    · rw [ind_pos hX]; linarith
    have : ∃ π ∈ M.Out H, (∀ i ≤ π.last, M.Fil i H tp π = .pass) → M.Ext H tp π = .nothing := by
      by_contra hc; push Not at hc; exact hX ⟨hc, hno⟩
    obtain ⟨π, hπ, h⟩ := this
    by_cases hl : ∀ i ≤ π.last, M.Fil i H tp π = .pass
    · obtain ⟨s, hs, -⟩ := M.node_spec hπ 0 (Nat.zero_le _)
      have : M.reads s π (tp s) = n := (M.nothing_reads hs (hl 0 (Nat.zero_le _)) (h hl)).trans (len s)
      have h2 : n ≤ ∑ π ∈ M.Out H, (M.node H π 0).elim 0 fun s => M.reads s π (tp s) := by
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hπ); simp [hs, this]
      have h3 : (n : ℝ) ≤ (M.ExtRuns H tp : ℝ) - 1 := by
        rw [ExtRuns, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]; exact_mod_cast h2
      have := (one_le_div n0).mpr (h3.trans (le_add_of_nonneg_left k3))
      linarith
    · push Not at hl
      obtain ⟨i, hi, hne⟩ := hl
      cases hv : M.Fil i H tp π with
      | pass => exact absurd hv hne
      | fail U =>
        have := S.le_sumKinds (fun id i => ind_nonneg (M.FWin id i H tp)) π.id i hi
        rw [ind_pos ⟨π, hπ, rfl, U, hv⟩] at this; linarith
      | undecided =>
        obtain ⟨s, hs, -⟩ := M.node_spec hπ i hi
        simp only [Fil, hs, Option.elim_some] at hv
        have h2 : n ≤ ∑ π' ∈ M.Out H with π'.id = π.id,
            (M.node H π' i).elim 0 fun s => fReads (M.val s) (S.K π'.id i) (π'.val i) ∅ (tp s) := by
          refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hπ, rfl⟩))
          simp [hs, undecided_reads _ _ _ _ _ hv, len s]
        have h3 : (n : ℝ) ≤ (M.FRuns π.id i H tp : ℝ) - 1 := by
          rw [FRuns, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]; exact_mod_cast h2
        have := (one_le_div n0).mpr ((h3.trans (S.le_sumKinds b0 π.id i hi)).trans (le_add_of_nonneg_right e0))
        linarith
  · rw [Mean_add, Mean_add, Mean_div, Mean_add, Mean_kinds, Mean_kinds, Sys.sumKinds_add, Mean_sub, Mean_const]
    refine add_le_add (add_le_add (M.Mean_le n fun tp => M.error_half tp) le_rfl) (div_le_div_of_nonneg_right ?_ n0.le)
    refine add_le_add (S.sumKinds_mono fun id i hi => ?_) (by linarith [M.cost_Ext n])
    rw [Mean_sub, Mean_const]; linarith [M.cost_F n id i hi]
end MainLine
end TapeTheorems

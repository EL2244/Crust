import Extraction.Signers
import Extraction.Grow
/-! Forking at the last challenge. Tapes are cut at length n. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
open Sys.Proof MainLine
variable {S : Sys}

/-- Column knowledge in the plus form, with a* = a; any Γ with Δ + 2Γ ≤ a* will do. -/
structure Plus (S : Sys) where
  (a Δ Γ : S.Ty → ℕ)
  a_pos : ∀ id, 0 < a id
  hΓ : ∀ id, Δ id + 2 * Γ id ≤ a id
  two : ∀ id, 0 < (S.iop id).last
  cov : ∀ id A, #A < a id → ((S.iop id).law (S.iop id).last).P (fun ρ => (S.iop id).pos ρ ⊆ A) ≤ (S.iop id).ε (S.iop id).last
  Dec : S.Ty → S.Stmt × S.Port → List (S.Chal × S.Msg) → List (ℕ × S.Sym) → S.Wit
  CK : ∀ id X f c, c.length = (S.iop id).last → Good ((S.iop id).B X f) c →
    (S.iop id).ε (S.iop id).last < ((S.iop id).law (S.iop id).last).P (fun ρ => (S.iop id).V X c ρ f) →
    ∀ cols : List (ℕ × S.Sym), (cols.map (·.1)).Nodup →
      (∀ e ∈ cols, ∃ ρ g, (S.iop id).V X c ρ g ∧ e.1 ∈ (S.iop id).pos ρ ∧ g e.1 = e.2) →
      Δ id + cols.countP (fun e => ¬ e.2 = f e.1) ≤ cols.countP (fun e => e.2 = f e.1) → (S.iop id).R X (Dec id X c cols)

theorem Law.pi_resample {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (μ : ι → Law α) (e : ι)
    (F : (ι → α) → α → ℝ) (hF : ∀ x b, F (Function.update x e b) = F x) :
    (Law.pi μ).E (fun x => F x (x e)) = (Law.pi μ).E fun x => (μ e).E (F x) := by
  have : ∀ x, F x (x e) = ∑ b, F x b * ind (x e = b) := fun x => by simp [ind]
  simp only [this, Law.E_sum, fun b => Law.pi_indep μ e (fun x => F x b) (fun x c => by rw [hF]) fun c => ind (c = b)]
  rw [Law.E_comm]; exact sum_congr rfl fun b _ => by simp [Law.E, ind, mul_comm]

namespace MainLine
variable (M : MainLine S)
theorem Mean_round (n : ℕ) (id : S.Ty) (i : ℕ) (hi : i ≤ (S.iop id).last) (g : M.Run → M.Tapes → S.Proof → M.Fork → ℝ) :
    M.Mean n (fun H tp => ∑ π ∈ M.Out H with π.id = id, (M.node H π i).elim 0 (g H tp π)) =
    ∑ s, M.reach s * (ind ((M.t.qry s).i = i ∧ (M.t.qry s).id = id) *
      (M.t.draw S.oracle s).E fun H => (M.tl n).E fun v => (M.prf s H).elim 0 fun π => g H (un v) π s) := by
  have := M.t.lift_draw S.oracle fun s H => (M.tl n).E fun v =>
    ind ((M.t.qry s).i = i ∧ (M.t.qry s).id = id) * (M.prf s H).elim 0 fun π => g H (un v) π s
  simp only [Law.E_mul] at this
  simp only [Mean, space, Law.E_prod, fun H => M.sum_round_eq H (· = id) i fun _ e => e ▸ hi, Law.E_listSum, Law.E_mul]
  exact this
theorem round_le (id : S.Ty) (i : ℕ) {f g : M.Fork → ℝ} (h : ∀ s, (M.t.qry s).i = i → (M.t.qry s).id = id → f s ≤ g s) :
    ∑ s, M.reach s * (ind ((M.t.qry s).i = i ∧ (M.t.qry s).id = id) * f s) ≤
    ∑ s, M.reach s * (ind ((M.t.qry s).i = i ∧ (M.t.qry s).id = id) * g s) :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
    by_cases c : (M.t.qry s).i = i ∧ (M.t.qry s).id = id
    · simpa only [ind_pos c, one_mul] using h s c.1 c.2
    · simp only [ind_neg c, zero_mul, le_refl]) (Tree.reach_nonneg _ _ s)
theorem round_N (id : S.Ty) (i : ℕ) (c : ℝ) :
    ∑ s, M.reach s * (ind ((M.t.qry s).i = i ∧ (M.t.qry s).id = id) * c) = c * M.N id i := by
  rw [N_eq, mul_sum]; exact sum_congr rfl fun s _ => by rw [and_comm]; ring
/-- Bad sets of any shape that depend on the candidate alone. -/
theorem bad_general (tp : M.Tapes)
    (bd : M.Fork → S.Val → S.Ty → S.Stmt × S.Port → List (S.Chal × S.Msg) → M.Fork → S.Val → S.Chal → Prop)
    (small : ∀ s u id X c s1 u1, c.length ≤ (S.iop id).last →
      ((S.iop id).law c.length).P (bd s u id X c s1 u1) ≤ (S.iop id).ε c.length) :
    M.law.P (fun H => ∃ π ∈ M.Out H, ∃ i ≤ π.last, ∃ s s1, M.node H π i = some s ∧ M.node H π 0 = some s1 ∧
      M.Fil i H tp π = .pass ∧ bd s (π.val i) π.id (π.x, π.y) (π.c i) s1 (π.val 0) (π.ρ i)) ≤
    S.sumKinds fun id i => S.K id i * (S.iop id).ε i * M.N id i := by
  let B := fun s u ρ => ∃ H π s1, M.At s H π ∧ π.val (M.t.qry s).i = u ∧ M.node H π 0 = some s1 ∧
    bd s u π.id (π.x, π.y) (π.c (M.t.qry s).i) s1 (π.val 0) ρ
  rw [sum_forks]
  refine (Law.P_mono _ ?_).trans ((M.t.union S.oracle fun s a => ∃ u ∈ lst (M.val s) (S.K (M.t.qry s).id (M.t.qry s).i) ∅
    (tp s), B s u a.2).trans (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (Tree.reach_nonneg _ _ s)))
  · rintro H ⟨π, hπ, i, hi, s, s1, h1, hs, p, hb⟩
    obtain ⟨s', h1', h2⟩ := M.node_spec hπ i hi
    obtain rfl : s = s' := Option.some.inj (h1.symm.trans h1')
    obtain ⟨h3, rfl⟩ := M.at_of_node hπ hi h1
    simp only [Fil, h1, Option.elim_some, pass_iff] at p
    exact ⟨_, h2, _, h3.id ▸ p, H, π, s1, h3, rfl, hs, hb⟩
  refine (Law.P_exists _ _ _).trans ((sum_le_sum (g := fun _ => if (M.t.qry s).i ≤ (S.iop (M.t.qry s).id).last then
    (S.iop (M.t.qry s).id).ε (M.t.qry s).i else 0) fun u _ => (S.P_chal _ (B s u)).trans_le ?_).trans ?_)
  · by_cases h : ∃ ρ, B s u ρ
    · obtain ⟨-, H0, π0, s0, h0, v0, n0, -⟩ := h
      have hi : (M.t.qry s).i ≤ (S.iop π0.id).last := h0.2.2.1
      have := small s u π0.id (π0.x, π0.y) (π0.c (M.t.qry s).i) s0 (π0.val 0) (by simpa using hi)
      rw [c_length] at this
      rw [h0.id, if_pos hi]
      refine (Law.P_mono _ ?_).trans this
      rintro ρ ⟨H, π, s1, h1, v1, n1, hb⟩
      obtain ⟨e1, e2, -, e3, e4⟩ := M.candidates h1 h0
      obtain ⟨eτ, eβ⟩ := Prod.mk.inj (v1.trans v0.symm)
      obtain rfl : s1 = s0 := Option.some.inj (n1.symm.trans (e4.trans n0))
      rwa [e1, e2, (of_τ eτ).1, c_eq eτ e3, show π.val 0 = π0.val 0 from Prod.ext (τ_zero eτ) eβ] at hb
    · refine (Law.P_mono _ (B := fun _ => False) fun ρ hρ => h ⟨ρ, hρ⟩).trans ?_
      rw [Law.P_false]; split_ifs; exacts [(S.iop _).ε0 _, le_rfl]
  · rw [sum_const, nsmul_eq_mul]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast lst_card _ _ _) ((S.iop _).ε0 _)
    · simp
/-- A column other than the table's: Ext finds a collision or reads the whole tape. -/
theorem off_table {H : M.Run} {tp : M.Tapes} {π : S.Proof} {s : M.Fork} {p : ℕ} (hπ : π ∈ M.Out H)
    (hs : M.node H π 0 = some s) (pass : M.Fil 0 H tp π = .pass) (hp : p ∈ π.pos)
    (ne : (π.opn p).col ≠ M.tab s (π.val 0) (tp s) p) :
    (∃ x, M.Ext H tp π = .coll x ∧ Coll S.h x) ∨ M.reads s π (tp s) = (tp s).length := by
  refine or_iff_not_imp_right.mpr fun hr => ?_
  have hne := fun h => hr (M.nothing_reads hs pass h)
  obtain ⟨hat, h0⟩ := M.at_of_node hπ (Nat.zero_le _) hs
  simp only [Ext, hs, Option.elim_some, finish] at hne ⊢
  split_ifs at hne ⊢ with c
  swap
  · exact absurd rfl hne
  obtain ⟨o, t1, t2⟩ := (M.table_append s (π.val 0) p _ ((tp s).drop (M.reads s π (tp s)))).1 (c.2 hp)
  rw [List.take_append_drop] at t2
  have hz : ∃ z : ℕ × S.Opening, z.1 ∈ π.pos ∧ M.table s (π.val 0) z.1 ((tp s).take (M.reads s π (tp s))) = some z.2 ∧
      z.2.col ≠ (π.opn z.1).col := ⟨(p, o), hp, t1, fun e => ne (by simp [tab, t2, ← e])⟩
  refine ⟨_, dif_pos hz, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hz.choose_spec
  obtain ⟨H', π', hat', hv, hp', ho⟩ := M.table_src _ _ _ _ h2
  obtain ⟨n', r'⟩ := (M.check H' π' hat'.2.1).2.1 _ hp'
  obtain ⟨n, r⟩ := (M.check H π hπ).2.1 _ h1
  rw [h0] at hv
  rw [ho] at n' r'
  exact clash_coll _ _ S.node_inj _ _ _ _ _ (fun e => h3 (Prod.mk.inj (S.leaf_inj e)).2)
    (by rw [n, n', ← hat.id, hat'.id]) (by rw [r, r', (of_τ (Prod.mk.inj hv).1).2])
end MainLine

namespace Plus
variable (C : Plus S) (M : MainLine S)
noncomputable def heldAt (s : M.Fork) (π : S.Proof) (l : List M.Run) : List (M.Run × ℕ) :=
  held (M.val s) (S.K π.id π.last) (M.posAt s) (π.val π.last) (C.a π.id) π.pos l
noncomputable def readsAt (s : M.Fork) (π : S.Proof) (l : List M.Run) : ℕ :=
  gReads (M.val s) (S.K π.id π.last) (M.posAt s) (π.val π.last) (C.a π.id) π.pos l
noncomputable def col (s : M.Fork) (e : M.Run × ℕ) : ℕ × S.Sym := (e.2, (M.prf s e.1).elim default fun π => (π.opn e.2).col)
/-- Ext': Dec+ on the columns held at the last fork point. -/
noncomputable def ext (H : M.Run) (tp : M.Tapes) (π : S.Proof) : Option S.Wit :=
  (M.node H π π.last).map fun s => C.Dec π.id (π.x, π.y) (π.c π.last) ((C.heldAt M s π (tp s)).map (col M s))
/-- Draws that Ext' reads for the proofs of one type. -/
noncomputable def draws (id : S.Ty) (H : M.Run) (tp : M.Tapes) : ℕ :=
  ∑ π ∈ M.Out H with π.id = id, (M.node H π (S.iop id).last).elim 0 fun s => C.readsAt M s π (tp s)
/-- F_0 picks j uniformly below Γ + 1 + a*: the main run with probability 1/ω, else a held draw. -/
noncomputable def pickRun (j : ℕ) (H : M.Run) (s : M.Fork) (π : S.Proof) (l : List M.Run) : Option M.Run :=
  if j ≤ C.Γ π.id then some H else (C.heldAt M s π l)[j - (C.Γ π.id + 1)]?.map (·.1)
def Win0 (id : S.Ty) (j : ℕ) (H : M.Run) (tp : M.Tapes) : Prop :=
  ∃ π ∈ M.Out H, π.id = id ∧ ∃ s H' π' x, M.node H π π.last = some s ∧ C.pickRun M j H s π (tp s) = some H' ∧
    M.prf s H' = some π' ∧ M.Ext H' tp π' = .coll x ∧ Coll S.h x
noncomputable def cmp (s : M.Fork) (tp : M.Tapes) (H' : M.Run) : ℕ :=
  (M.prf s H').elim 0 fun π' => (M.node H' π' 0).elim 0 fun s1 => M.reads s1 π' (tp s1)
/-- Draws that F_0 reads for its comparisons. -/
noncomputable def draws0 (id : S.Ty) (j : ℕ) (H : M.Run) (tp : M.Tapes) : ℕ :=
  ∑ π ∈ M.Out H with π.id = id, (M.node H π (S.iop id).last).elim 0 fun s =>
    (C.pickRun M j H s π (tp s)).elim 0 (cmp M s tp)
noncomputable def ω (id : S.Ty) : ℝ := 1 + C.a id / (C.Γ id + 1)
noncomputable def δ0 (id : S.Ty) (n : ℕ) : ℝ :=
  (∑ j ∈ range (C.Γ id + 1 + C.a id), M.Pr n (C.Win0 M id j)) / (C.Γ id + 1 + C.a id)

theorem cost (n : ℕ) (id : S.Ty) :
    M.Mean n (fun H tp => C.draws M id H tp) ≤ S.K id (S.iop id).last * C.a id * M.N id (S.iop id).last := by
  simp only [draws, Nat.cast_sum, Hidden.cast_elim]
  rw [M.Mean_round n id _ le_rfl, ← M.round_N]
  refine M.round_le id _ fun s h0 h1 => le_trans (Law.E_mono _ fun H => ?_)
    (grow_cost _ (M.val s) _ (M.posAt s) (C.a_pos id) (fun _ _ => M.pos_ne) n)
  rw [← M.E_un n _ s]
  refine Law.E_mono _ fun v => ?_
  cases hp : M.prf s H with
  | none => exact Nat.cast_nonneg _
  | some π => have hat := M.prf_eq.mp hp; simp [readsAt, last, hat.val, hat.pos, ← hat.id, h0, h1]
theorem cost0 (n : ℕ) (id : S.Ty) (j : ℕ) :
    M.Mean n (fun H tp => C.draws0 M id j H tp) ≤ S.K id 0 * (S.iop id).ℓ * M.N id 0 := by
  refine le_trans (b := M.Mean n fun H tp => ∑ π ∈ M.Out H with π.id = id,
    (M.node H π (S.iop id).last).elim 0 fun s => (cmp M s tp H : ℝ)) ?_ (le_trans (b := M.Mean n fun H tp =>
      ∑ π ∈ M.Out H with π.id = id, (M.node H π 0).elim 0 fun s => (M.reads s π (tp s) : ℝ)) ?_ ?_)
  · simp only [draws0, Nat.cast_sum, Hidden.cast_elim]
    rw [M.Mean_round n id _ le_rfl, M.Mean_round n id _ le_rfl]
    refine M.round_le id _ fun s h0 h1 => ?_
    have e : ∀ H tp, ((M.prf s H).elim 0 fun _ => (cmp M s tp H : ℝ)) = cmp M s tp H := fun H tp => by
      cases hp : M.prf s H <;> simp [cmp, hp]
    by_cases hj : j ≤ C.Γ id
    · refine Law.E_mono _ fun H => Law.E_mono _ fun v => ?_
      cases hp : M.prf s H with
      | none => exact le_rfl
      | some π => simp [pickRun, ← (M.prf_eq.mp hp).id, h1, hj]
    simp only [e]
    rw [Law.E_comm (M.t.draw S.oracle s) (M.tl n) fun H v => (cmp M s (un v) H : ℝ)]
    refine le_trans (le_of_eq ?_) (Law.E_mono _ fun v => dominate (M.t.draw S.oracle s) (M.val s) (S.K id (S.iop id).last)
      (M.posAt s) (C.a_pos id) (fun _ _ => M.pos_ne) (fun b => cmp M s (un v) b) (fun _ => Nat.cast_nonneg _) n
      (j - (C.Γ id + 1)))
    rw [Law.E_comm (M.tl n)]
    refine Law.E_congr _ fun H => Eq.trans (Law.E_congr _ fun v => ?_) (Law.pi_resample _ s (fun v b => (M.val s H).elim 0
      fun u => (held (M.val s) (S.K id (S.iop id).last) (M.posAt s) u (C.a id) (M.posAt s H) (List.ofFn b))[
        j - (C.Γ id + 1)]?.elim 0 fun e => (cmp M s (un v) e.1 : ℝ)) fun v b => ?_)
    · cases hp : M.prf s H with
      | none => simp [MainLine.val, hp]
      | some π =>
        have hat := M.prf_eq.mp hp
        simp only [pickRun, heldAt, last, hat.val, hat.pos, ← hat.id, h0, h1, if_neg hj, Option.elim_some, un]
        cases (held _ _ _ _ _ _ _)[j - (C.Γ id + 1)]? <;> rfl
    · have : cmp M s (un (Function.update v s b)) = cmp M s (un v) := funext fun H' => by
        unfold cmp
        cases hp : M.prf s H' with
        | none => rfl
        | some π' =>
          obtain ⟨s1, hs, -⟩ := M.node_spec (M.prf_eq.mp hp).2.1 0 (Nat.zero_le _)
          have ne : s1 ≠ s := fun e => by
            have := (M.at_of_node (M.prf_eq.mp hp).2.1 (Nat.zero_le _) hs).2
            have := C.two id
            subst e; omega
          simp only [Option.elim_some, hs, un, Function.update_of_ne ne]
      rw [this]
  · refine M.Mean_mono n fun H tp _ => ?_
    refine sum_le_sum fun π hπ => ?_
    obtain ⟨h1, rfl⟩ := mem_filter.mp hπ
    obtain ⟨s, hs, -⟩ := M.node_spec h1 (S.iop π.id).last le_rfl
    simp only [hs, cmp, M.prf_eq.mpr (M.at_of_node h1 le_rfl hs).1, Option.elim_some, Hidden.cast_elim, le_refl]
  · rw [M.Mean_round n id 0 (Nat.zero_le _), ← M.round_N]
    refine M.round_le id _ fun s h0 h1 => le_trans (Law.E_mono _ fun H => ?_)
      (cover_cost _ (M.val s) _ (M.posAt s) _ (h1 ▸ M.posAt_sub s) (fun _ _ => M.pos_ne) n)
    rw [← M.E_un n _ s]
    refine Law.E_mono _ fun v => ?_
    cases hp : M.prf s H with
    | none => exact Nat.cast_nonneg _
    | some π => have hat := M.prf_eq.mp hp; simp [reads, hat.val, hat.pos, ← hat.id, h0, h1]

def bd (tp : M.Tapes) (s : M.Fork) (u : S.Val) (id : S.Ty) (X : S.Stmt × S.Port) (c : List (S.Chal × S.Msg))
    (s1 : M.Fork) (u1 : S.Val) (ρ : S.Chal) : Prop :=
  let I := S.iop id
  let f := M.tab s1 u1 (tp s1)
  if c.length < I.last then I.B X f c ρ else if (I.law I.last).P (fun ρ => I.V X c ρ f) ≤ I.ε I.last then I.V X c ρ f
  else I.pos ρ ⊆ posns ((grow (M.val s) (M.posAt s) u ∅ (tp s)).take (C.a id - 1))
theorem bd_small (tp s u id X c s1 u1) (hc : c.length ≤ (S.iop id).last) :
    ((S.iop id).law c.length).P (C.bd M tp s u id X c s1 u1) ≤ (S.iop id).ε c.length := by
  unfold bd
  by_cases h : c.length < (S.iop id).last
  · simp only [h, if_true]; exact (S.iop id).B_small _ _ _ h
  simp only [h, if_false]
  rw [show c.length = (S.iop id).last by omega]
  split_ifs with h'
  · exact h'
  · refine C.cov id _ ((List.toFinset_card_le _).trans_lt ?_)
    have := C.a_pos id
    rw [List.length_map, List.length_take]; omega

/-- Without Bad, unlisted values and a cut, π has a witness or at least Γ + 1 picks meet another column. -/
theorem witness_or_off {H : M.Run} {tp : M.Tapes} {π : S.Proof} {n : ℕ} (len : ∀ s, (tp s).length = n) (hπ : π ∈ M.Out H)
    (hl : ∀ i ≤ π.last, M.Fil i H tp π = .pass) (ht : C.draws M π.id H tp < n)
    (nb : ∀ i ≤ π.last, ∀ s s1, M.node H π i = some s → M.node H π 0 = some s1 →
      ¬ C.bd M tp s (π.val i) π.id (π.x, π.y) (π.c i) s1 (π.val 0) (π.ρ i)) :
    (∃ w, C.ext M H tp π = some w ∧ π.Witness w) ∨ (C.Γ π.id + 1 : ℝ) ≤
      ∑ j ∈ range (C.Γ π.id + 1 + C.a π.id), ind (C.Win0 M π.id j H tp ∨ n ≤ C.draws0 M π.id j H tp) := by
  obtain ⟨s, hs, -⟩ := M.node_spec hπ π.last le_rfl
  obtain ⟨s1, hs1, -⟩ := M.node_spec hπ 0 (Nat.zero_le _)
  obtain ⟨hat, h0⟩ := M.at_of_node hπ le_rfl hs
  set f := M.tab s1 (π.val 0) (tp s1) with hf
  have same : ∀ {H' π'}, M.At s H' π' → π'.val π.last = π.val π.last → π'.id = π.id ∧ (π'.x, π'.y) = (π.x, π.y) ∧
      π'.c π.last = π.c π.last ∧ π'.val 0 = π.val 0 ∧ M.node H' π' 0 = some s1 := fun h v => by
    obtain ⟨e1, e2, -, e3, e4⟩ := M.candidates h hat
    obtain ⟨eτ, eβ⟩ := Prod.mk.inj v
    exact ⟨e1, Prod.ext e2 (of_τ eτ).1, c_eq eτ (h0 ▸ e3), Prod.ext (τ_zero eτ) eβ, e4.trans hs1⟩
  have off : ∀ j H' π' p, C.pickRun M j H s π (tp s) = some H' → M.At s H' π' → π'.val π.last = π.val π.last →
      p ∈ π'.pos → (π'.opn p).col ≠ f p → ind (C.Win0 M π.id j H tp ∨ n ≤ C.draws0 M π.id j H tp) = 1 := by
    intro j H' π' p pk h v hp ne
    obtain ⟨e1, -, -, e4, e5⟩ := same h v
    have p0 : M.Fil 0 H' tp π' = .pass := by simpa only [Fil, e5, hs1, e1, e4] using hl 0 (Nat.zero_le _)
    refine ind_pos ((M.off_table h.2.1 e5 p0 hp (e4 ▸ ne)).imp
      (fun ⟨x, h1, h2⟩ => ⟨π, hπ, rfl, s, H', π', x, hs, pk, M.prf_eq.mpr h, h1, h2⟩) fun r => ?_)
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hπ, rfl⟩))
    have hs' : M.node H π (S.iop π.id).last = some s := hs
    simp only [hs', pk, cmp, M.prf_eq.mpr h, e5, Option.elim_some, r, len]
  have spec := grow_spec (M.val s) (M.posAt s) (π.val π.last) ((tp s).take (C.readsAt M s π (tp s))) ∅
  have src : ∀ e ∈ C.heldAt M s π (tp s), ∃ π', M.At s e.1 π' ∧ π'.val π.last = π.val π.last ∧ e.2 ∈ π'.pos ∧
      col M s e = (e.2, (π'.opn e.2).col) := fun e he => by
    obtain ⟨h1, h2, -⟩ := spec.1 e (List.mem_of_mem_take he)
    obtain ⟨π', h, v⟩ := M.val_eq.mp h1
    exact ⟨π', h, h0 ▸ v, h.pos ▸ h2, by simp [col, M.prf_eq.mpr h]⟩
  rw [sum_range_add]
  have n1 := sum_nonneg fun j (_ : j ∈ range (C.Γ π.id + 1)) => ind_nonneg (C.Win0 M π.id j H tp ∨ n ≤ C.draws0 M π.id j H tp)
  have n2 := sum_nonneg fun j (_ : j ∈ range (C.a π.id)) => ind_nonneg (C.Win0 M π.id (C.Γ π.id + 1 + j) H tp ∨
    n ≤ C.draws0 M π.id (C.Γ π.id + 1 + j) H tp)
  by_cases own : ∃ p ∈ π.pos, (π.opn p).col ≠ f p
  · obtain ⟨p, hp, ne⟩ := own
    rw [sum_congr rfl fun j hj => off j H π p (if_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))) hat rfl hp ne]
    right; simpa using n2
  push Not at own
  have acc := (S.iop π.id).V_local _ _ _ _ _ own (M.check H π hπ).2.2
  have last := nb _ le_rfl s s1 hs hs1
  simp only [bd, c_length, if_neg (show ¬ π.last < (S.iop π.id).last from lt_irrefl _), ← hf] at last
  split_ifs at last with big
  · exact absurd acc last
  have hlen : (C.heldAt M s π (tp s)).length = C.a π.id := held_length _ _ _ _
    (by simpa only [Fil, hs, Option.elim_some] using hl _ le_rfl) (fun e => by
      have := single_le_sum (f := fun π' => (M.node H π' (S.iop π.id).last).elim 0 fun s => C.readsAt M s π' (tp s))
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hπ, rfl⟩ : π ∈ (M.Out H).filter fun π' => π'.id = π.id)
      rw [show M.node H π (S.iop π.id).last = some s from hs, Option.elim_some, readsAt, e, len] at this
      exact absurd ht (not_lt.mpr this)) last
  by_cases few : ((C.heldAt M s π (tp s)).map (col M s)).countP (fun e => ¬ e.2 = f e.1) ≤ C.Γ π.id
  · refine Or.inl ⟨_, by rw [ext, hs]; rfl, C.CK _ _ f _ (c_length _) (good fun i hi hB => ?_) (not_le.mp big) _ ?_ ?_ ?_⟩
    · obtain ⟨si, h1, -⟩ := M.node_spec hπ i hi.le
      refine nb i hi.le si s1 h1 hs1 ?_
      simp only [bd, c_length]; rw [if_pos (show i < (S.iop π.id).last from hi)]; exact hB
    · rw [List.map_map]; exact spec.2.1.sublist ((List.take_sublist _ _).map _)
    · intro e0 he0
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he0
      obtain ⟨π', h, v, hp, ec⟩ := src e he
      obtain ⟨e1, e2, e3, -, -⟩ := same h v
      have := (M.check _ π' h.2.1).2.2
      simp only [Sys.Proof.pos, Sys.Proof.last, e1] at this hp e3
      exact ⟨_, _, e3 ▸ e2 ▸ this, ec ▸ hp, ec ▸ rfl⟩
    · have := List.length_eq_countP_add_countP (fun e : ℕ × S.Sym => e.2 = f e.1) (l := (C.heldAt M s π (tp s)).map (col M s))
      have := C.hΓ π.id
      simp only [List.length_map, hlen, decide_eq_true_eq] at *
      omega
  · right
    refine le_trans ?_ (le_add_of_nonneg_left n1)
    have cnt : ∀ l : List (M.Run × ℕ), ((l.map (col M s)).countP (fun e => ¬ e.2 = f e.1) : ℝ) =
        ∑ m ∈ range l.length, ind (∃ e, l[m]? = some e ∧ ¬ (col M s e).2 = f (col M s e).1) := fun l => by
      induction l with
      | nil => simp
      | cons e l ih =>
        rw [List.map_cons, List.countP_cons, Nat.cast_add, ih, List.length_cons, sum_range_succ']
        simp [ind]
    refine le_trans (le_trans (by exact_mod_cast not_le.mp few) (cnt (C.heldAt M s π (tp s))).le) ?_
    rw [hlen]
    refine sum_le_sum fun m _ => ind_le (ind_nonneg _) fun ⟨e, he, ne⟩ => ?_
    obtain ⟨π', h, v, hp, ec⟩ := src e (List.mem_of_getElem? he)
    rw [ec] at ne
    exact (off _ e.1 π' e.2 (by simp [pickRun, he]; omega) h v hp ne).ge

/-- Failure probability of Ext' with tapes of n draws. -/
theorem error (n : ℕ) (hn : 0 < n) :
    M.Pr n (fun H tp => ¬ ∀ π ∈ M.Out H, ∃ w, C.ext M H tp π = some w ∧ π.Witness w) ≤
    S.sumKinds (fun id i => S.K id i * (S.iop id).ε i * M.N id i) + S.sumKinds (fun id i => M.Pr n (M.FWin id i)) +
    ∑ id, C.ω id * C.δ0 M id n + (S.sumKinds (fun id i => S.K id i * M.N id i) +
      ∑ id, (S.K id (S.iop id).last * C.a id * M.N id (S.iop id).last + C.ω id * (S.K id 0 * (S.iop id).ℓ * M.N id 0))) / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  let Bd := fun H tp => ∃ π ∈ M.Out H, ∃ i ≤ π.last, ∃ s s1, M.node H π i = some s ∧ M.node H π 0 = some s1 ∧
    M.Fil i H tp π = .pass ∧ C.bd M tp s (π.val i) π.id (π.x, π.y) (π.c i) s1 (π.val 0) (π.ρ i)
  let g := fun id H tp => (C.draws M id H tp : ℝ) / n + (∑ j ∈ range (C.Γ id + 1 + C.a id),
    (ind (C.Win0 M id j H tp) + (C.draws0 M id j H tp : ℝ) / n)) / (C.Γ id + 1)
  refine (M.Mean_mono n (g := fun H tp => ind (Bd H tp) + ind (∃ π ∈ M.Out H, ∃ i ≤ π.last, M.Fil i H tp π ≠ .pass) +
    ∑ id, g id H tp) fun H tp len => ?_).trans ?_
  · have g2 : ∀ id, 0 ≤ (∑ j ∈ range (C.Γ id + 1 + C.a id), (ind (C.Win0 M id j H tp) + (C.draws0 M id j H tp : ℝ) / n)) /
        (C.Γ id + 1) := fun id => div_nonneg (sum_nonneg fun _ _ => add_nonneg (ind_nonneg _) (by positivity)) (by positivity)
    have g0 : ∀ id ∈ univ, 0 ≤ g id H tp := fun id _ => add_nonneg (by positivity) (g2 id)
    refine (ind_mono (q := (_ ∨ _) ∨ 1 ≤ ∑ id, g id H tp) fun no => ?_).trans ((ind_or _ _).trans
      (add_le_add (ind_or _ _) (ind_le (sum_nonneg g0) id)))
    refine or_iff_not_imp_left.mpr fun hc => ?_
    push Not at hc no
    obtain ⟨π, hπ, no⟩ := no
    refine le_trans ?_ (single_le_sum g0 (mem_univ π.id))
    by_cases ht : C.draws M π.id H tp < n
    · refine le_add_of_nonneg_of_le (by positivity) ((one_le_div (by positivity)).mpr (le_trans
        ((C.witness_or_off M len hπ (hc.2 π hπ) ht fun i hi s s1 h1 h2 hb =>
          hc.1 ⟨π, hπ, i, hi, s, s1, h1, h2, hc.2 π hπ i hi, hb⟩).resolve_left fun ⟨w, h1, h2⟩ => no w h1 h2)
        (sum_le_sum fun j _ => (ind_or _ _).trans (add_le_add le_rfl (ind_le (by positivity) fun h =>
          (one_le_div n0).mpr (by exact_mod_cast h))))))
    · exact le_add_of_le_of_nonneg ((one_le_div n0).mpr (by exact_mod_cast not_lt.mp ht)) (g2 _)
  rw [Mean_add, Mean_add]
  have b1 : M.Mean n (fun H tp => ind (Bd H tp)) ≤ _ := M.Mean_le n fun tp => M.bad_general tp _ (C.bd_small M tp)
  have b2 := M.unlisted_prob n hn
  have b3 : M.Mean n (fun H tp => ∑ id, g id H tp) ≤ ∑ id, (C.ω id * C.δ0 M id n + (S.K id (S.iop id).last * C.a id *
      M.N id (S.iop id).last + C.ω id * (S.K id 0 * (S.iop id).ℓ * M.N id 0)) / n) := by
    refine (Law.E_sum _ _ _).trans_le (sum_le_sum fun id _ => ?_)
    simp only [g, Law.E_add, Law.E_div, Law.E_sum, sum_add_distrib]
    refine (add_le_add (div_le_div_of_nonneg_right (C.cost M n id) n0.le) (div_le_div_of_nonneg_right (add_le_add le_rfl
      (sum_le_sum fun j _ => div_le_div_of_nonneg_right (C.cost0 M n id j) n0.le)) (by positivity))).trans (le_of_eq ?_)
    simp only [ω, δ0, Pr, Mean, sum_const, card_range, nsmul_eq_mul]
    push_cast; field_simp; ring
  rw [sum_add_distrib, ← sum_div] at b3
  unfold Pr at b2 ⊢
  rw [add_div]; linarith

theorem cost_dec : M.law.E (fun H => #(M.Out H)) ≤ ∑ id, M.N id (S.iop id).last := by
  rw [← M.Mean_run 0]
  refine le_trans (b := ∑ id, M.Mean 0 fun H _ => ∑ π ∈ M.Out H with π.id = id,
    (M.node H π (S.iop id).last).elim 0 fun _ => (1 : ℝ)) ?_ (sum_le_sum fun id _ => ?_)
  · simp only [M.Mean_run, ← Law.E_sum]
    refine Law.E_mono _ fun H => ?_
    rw [card_eq_sum_ones, Nat.cast_sum, ← sum_fiberwise (M.Out H) (·.id)]
    refine sum_le_sum fun id _ => sum_le_sum fun π hπ => ?_
    obtain ⟨h1, rfl⟩ := mem_filter.mp hπ
    obtain ⟨s, hs, -⟩ := M.node_spec h1 (S.iop π.id).last le_rfl
    simp [hs]
  · rw [M.Mean_round 0 id _ le_rfl fun _ _ _ _ => 1, ← one_mul (M.N _ _), ← M.round_N]
    exact M.round_le id _ fun s _ _ => Law.E_le _ fun H => Law.E_le _ fun _ => by cases M.prf s H <;> simp
omit M
variable {t : Tree S.Query S.Ans} (G : Game S t)
/-- Ext' followed by Brk. -/
noncomputable def extBrk (b : Break S t.Run) (H : t.Run) (tp : G.line.Tapes) : b.Sol :=
  b.brk H fun π => if π ∈ G.line.Out H then C.ext G.line H tp π else none
noncomputable def χ (W0 Wc : ℝ) (id : S.Ty) (i : ℕ) : ℝ := (if i = 0 then C.ω id * (S.iop id).ℓ / W0 else 0) +
  if i = (S.iop id).last then C.ω id * C.a id / W0 + (C.a id + 1) / Wc else 0

/-- The reduction to Brk, for Ext'. -/
theorem ledger_last_challenge (b : Break S t.Run) (Win Short : t.Run → Prop) (hw : G.Witnessed b Win Short)
    {Q : ℕ} {κ T Wc W0 m ξ : ℝ} {W : S.Ty → ℕ → ℝ} (hQ : ∀ H, t.nq H ≤ Q)
    (hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ κ) (T0 : 0 ≤ T) (K1 : ∀ id, 1 ≤ S.K id (S.iop id).last)
    (m0 : 0 ≤ m) (hm : ∀ id, ∀ i ≤ (S.iop id).last, S.K id i / 2 ^ S.b id i *
      ((S.iop id).ε i + T / W id i + C.χ W0 Wc id i * T) ≤ m)
    (hW : ∀ id, ∀ i ≤ (S.iop id).last, WorkFactor (W id i) (fun n => G.line.Pr n (G.line.FWin id i))
      fun n => T * G.line.Mean n fun H tp => G.line.FRuns id i H tp)
    (hW0 : ∀ id, WorkFactor W0 (C.δ0 G.line id) fun n => T * (1 + G.line.Mean n (fun H tp => C.draws G.line id H tp) +
      (∑ j ∈ range (C.Γ id + 1 + C.a id), G.line.Mean n fun H tp => C.draws0 G.line id j H tp) / (C.Γ id + 1 + C.a id)))
    (hWc : WorkFactor Wc (fun n => G.line.Pr n fun H tp => b.Solved (C.extBrk G b H tp)) fun n =>
      T * (2 + ∑ id, G.line.Mean n (fun H tp => C.draws G.line id H tp) + G.line.law.E fun H => #(G.line.Out H)))
    (hξ : ∀ n, G.line.Pr n (fun H tp => b.Hit H (C.extBrk G b H tp)) ≤ ξ) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short + ξ + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc + ∑ id, C.ω id * T / W0 := by
  set M := G.line with hM
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((S.sumKinds (fun id i => S.K id i * M.N id i) + ∑ id, (S.K id (S.iop id).last *
    C.a id * M.N id (S.iop id).last + C.ω id * (S.K id 0 * (S.iop id).ℓ * M.N id 0))) / η)
  have n0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have e1 := (C.error M (k + 1) k.succ_pos).trans (add_le_add (add_le_add (add_le_add le_rfl (S.sumKinds_mono fun id i hi =>
    hW id i hi _ (fun n => mul_le_mul_of_nonneg_left (M.cost_F n id i hi) T0) _)) (sum_le_sum fun id _ =>
      mul_le_mul_of_nonneg_left (hW0 id (T * (1 + S.K id (S.iop id).last * C.a id * M.N id (S.iop id).last +
        S.K id 0 * (S.iop id).ℓ * M.N id 0)) (fun n => mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
          (C.cost M n id)) ((div_le_iff₀' (by positivity)).mpr ((sum_le_sum fun j _ => C.cost0 M n id j).trans_eq
            (by simp)))) T0) _) (by unfold ω; positivity))) (show _ ≤ η by
    rw [div_le_iff₀ n0]; rw [div_lt_iff₀ hη] at hk; push_cast; nlinarith))
  have e2 := hWc _ (fun n => mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (sum_le_sum fun id _ => C.cost M n id))
    ((cost_dec M).trans (sum_le_sum fun id _ => le_mul_of_one_le_left (a := (S.K id (S.iop id).last : ℝ))
      (M.N_nonneg id _) (by exact_mod_cast K1 id)))) T0) (k + 1)
  have e3 := M.query_budget Q hQ (fun id i => S.K id i * ((S.iop id).ε i + T / W id i + C.χ W0 Wc id i * T)) m m0
    fun id i hi => le_trans (le_of_eq (by rw [one_div, inv_pow]; ring)) (hm id i hi)
  have e4 : M.law.P (fun H => ¬ Ordered t H) ≤ _ := order_lemma _ G.fresh Q hQ
  have e5 : M.law.P Win ≤ M.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) + M.law.P (fun H => ¬ Ordered t H) + M.law.P Short +
      M.Pr (k + 1) (fun H tp => b.Hit H (C.extBrk G b H tp)) +
      M.Pr (k + 1) (fun H tp => ¬ ∀ π ∈ M.Out H, ∃ w, C.ext M H tp π = some w ∧ π.Witness w) +
      M.Pr (k + 1) fun H tp => b.Solved (C.extBrk G b H tp) := by
    unfold Law.P MainLine.Pr
    simp only [← M.Mean_run (k + 1), ← MainLine.Mean_add]
    refine M.Mean_mono _ fun H tp _ => ind_or6 fun win => ?_
    by_contra hc
    simp only [not_or, not_and, not_not] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    have op : G.Open H := ⟨c1 (hw.1 H win), c2⟩
    refine (hw.2 H op win c3 _ fun π hπ => ?_).elim c6 c4
    have hπ' : π ∈ G.line.Out H := (if_pos ⟨hw.1 H win, op⟩ : G.line.Out H = G.Sel H).ge hπ
    exact (c5 π hπ').imp fun w h => ⟨(if_pos hπ').trans h.1, h.2⟩
  have e6 : S.sumKinds (fun id i => S.K id i * ((S.iop id).ε i + T / W id i + C.χ W0 Wc id i * T) * M.N id i) +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc + ∑ id, C.ω id * T / W0 =
      S.sumKinds (fun id i => S.K id i * (S.iop id).ε i * M.N id i) +
      S.sumKinds (fun id i => T * (1 + S.K id i * M.N id i) / W id i) +
      ∑ id, C.ω id * (T * (1 + S.K id (S.iop id).last * C.a id * M.N id (S.iop id).last +
        S.K id 0 * (S.iop id).ℓ * M.N id 0) / W0) +
      T * (2 + ∑ id, S.K id (S.iop id).last * C.a id * M.N id (S.iop id).last +
        ∑ id, S.K id (S.iop id).last * M.N id (S.iop id).last) / Wc := by
    simp only [Sys.sumKinds, χ, mul_add, add_mul, add_div, sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq',
      mem_range, Nat.lt_succ_iff, Nat.zero_le, le_refl, if_true, mul_sum, sum_div, div_eq_mul_inv, sum_mul]
    simp only [mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc]
    ring
  linarith [hξ (k + 1)]
end Plus
end TapeTheorems

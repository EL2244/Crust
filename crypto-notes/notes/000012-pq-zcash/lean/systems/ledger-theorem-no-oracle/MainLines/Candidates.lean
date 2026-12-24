import MainLines.Model
/-! Structure of a main line: nodes of a proof, uniqueness, candidates, tables. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
namespace Sys.Proof
variable {S : Sys} {π π' : S.Proof}
@[simp] theorem q_id (i : ℕ) : (π.q i).id = π.id := by cases i <;> rfl
@[simp] theorem q_i (i : ℕ) : (π.q i).i = i := by cases i <;> rfl
@[simp] theorem q_x (i : ℕ) : (π.q i).x = π.x := by cases i <;> rfl
@[simp] theorem q_ds (i : ℕ) : (π.q i).ds = π.ds i := by cases i <;> rfl
@[simp] theorem c_length (i : ℕ) : (π.c i).length = i := by induction i with
  | zero => rfl
  | succ i ih => simp [c, ih]
theorem ds_down {i : ℕ} (h : π.ds i = π'.ds i) : ∀ j ≤ i, π.ds j = π'.ds j := by
  induction i with
  | zero => intro j hj; obtain rfl : j = 0 := by omega
            exact h
  | succ i ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact ih (List.cons.inj h).2 j (by omega)
    · exact h
theorem d_eq {i : ℕ} (h : π.ds i = π'.ds i) : π.d i = π'.d i := by cases i <;> exact (List.cons.inj h).1
theorem of_q {i : ℕ} (h : π.q i = π'.q i) : π.id = π'.id ∧ π.x = π'.x ∧ π.ds i = π'.ds i :=
  ⟨by simpa using congrArg Query.id h, by simpa using congrArg Query.x h, by simpa using congrArg Query.ds h⟩
theorem q_zero {i : ℕ} (h : π.q i = π'.q i) : π.q 0 = π'.q 0 := by
  obtain ⟨h1, h2, h3⟩ := of_q h
  simp only [q, h1, h2, ds_down h3 0 (Nat.zero_le _)]
theorem τ_zero {i : ℕ} (h : π.τ i = π'.τ i) : π.τ 0 = π'.τ 0 := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (Tau.next.inj h).1
theorem of_τ {i : ℕ} (h : π.τ i = π'.τ i) : π.y = π'.y ∧ π.rt = π'.rt :=
  ⟨(Tau.first.inj (τ_zero h)).1, (Tau.first.inj (τ_zero h)).2.1⟩
theorem c_eq {i : ℕ} (h : π.τ i = π'.τ i) (hρ : ∀ j < i, π.ρ j = π'.ρ j) : π.c i = π'.c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [c, hρ i (by omega), (Tau.next.inj h).2.1, ih (Tau.next.inj h).1 fun j hj => hρ j (by omega)]
theorem good {B : List (S.Chal × S.Msg) → S.Chal → Prop} {i : ℕ} (h : ∀ j < i, ¬ B (π.c j) (π.ρ j)) :
    Good B (π.c i) := by
  induction i with
  | zero => trivial
  | succ i ih => exact ⟨h i (by omega), ih fun j hj => h j (by omega)⟩
end Sys.Proof

theorem Tree.log_inj {Qry Ans : Type} {t : Tree Qry Ans} {H : t.Run} (hf : ((t.qlog H).map Prod.fst).Nodup)
    {e e' : t.Fork × Ans} (he : e ∈ t.log H) (he' : e' ∈ t.log H) (h : t.qry e.1 = t.qry e'.1) : e = e' := by
  simp only [Tree.qlog, List.map_map] at hf
  exact List.inj_on_of_nodup_map hf he he' h

namespace MainLine
open Sys.Proof
variable {S : Sys} (M : MainLine S)

theorem uniq {H : M.Run} {e e' : M.Fork × S.Ans} (he : e ∈ M.t.log H) (he' : e' ∈ M.t.log H)
    (h : M.t.qry e.1 = M.t.qry e'.1) : e = e' := Tree.log_inj (M.fresh H) he he' h

/-- The queries of an opened proof sit at fork points s_1 < ... < s_r of the run. -/
theorem nodes {H : M.Run} {π : S.Proof} (hπ : π ∈ M.Out H) (i : ℕ) (hi : i ≤ π.last) :
    ∃ s, (s, π.lk i, π.ρ i) ∈ M.t.log H ∧ M.t.qry s = π.q i ∧
      ∀ j < i, ∃ s', (s', π.lk j, π.ρ j) ∈ M.t.past s ∧ M.t.qry s' = π.q j := by
  obtain ⟨l, hl, e⟩ := List.sublist_map_iff.mp (M.order H π hπ)
  have len : l.length = π.last + 1 := by simpa [trace] using (congrArg List.length e).symm
  have get : ∀ j (hj : j < l.length), M.t.qry l[j].1 = π.q j ∧ l[j].2 = (π.lk j, π.ρ j) := by
    intro j hj
    have := congrArg (·[j]?) e
    simp only [trace, List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_range (len ▸ hj : j < π.last + 1), Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have pw := List.pairwise_iff_getElem.mp ((M.t.pairwise_past H).sublist hl)
  have hi' : i < l.length := by omega
  refine ⟨l[i].1, ?_, (get i hi').1, fun j hj => ⟨l[j].1, ?_, (get j (by omega)).1⟩⟩
  · rw [← (get i hi').2]; exact hl.subset (List.getElem_mem _)
  · rw [← (get j (by omega)).2]; exact pw j i (by omega) hi' hj

theorem prf_eq {s : M.Fork} {H : M.Run} {π : S.Proof} : M.prf s H = some π ↔ M.At s H π := by
  unfold prf; split_ifs with h
  · have h' := h.choose_spec
    refine ⟨fun e => Option.some.inj e ▸ h', fun hπ => congrArg some ?_⟩
    exact M.firsts H _ h'.2.1 _ hπ.2.1 (q_zero (h'.2.2.2.trans hπ.2.2.2.symm))
  · simp only [false_iff]; exact fun hπ => h ⟨π, hπ⟩
theorem node_eq {s : M.Fork} {H : M.Run} {π : S.Proof} {i : ℕ} :
    M.node H π i = some s ↔ M.On s H ∧ M.t.qry s = π.q i := by
  unfold node; split_ifs with h
  · have h' := h.choose_spec
    refine ⟨fun e => Option.some.inj e ▸ h', fun ⟨⟨a, ha⟩, hq⟩ => congrArg some ?_⟩
    obtain ⟨⟨a', ha'⟩, hq'⟩ := h'
    exact congrArg Prod.fst (M.uniq ha' ha (hq'.trans hq.symm))
  · simp only [false_iff]; exact fun hs => h ⟨s, hs⟩
theorem At.id {M : MainLine S} {s : M.Fork} {H : M.Run} {π : S.Proof} (h : M.At s H π) : (M.t.qry s).id = π.id := by
  rw [← h.2.2.2]; simp
theorem at_of_node {s : M.Fork} {H : M.Run} {π : S.Proof} {i : ℕ} (hπ : π ∈ M.Out H) (hi : i ≤ π.last)
    (h : M.node H π i = some s) : M.At s H π ∧ (M.t.qry s).i = i := by
  obtain ⟨h1, h2⟩ := M.node_eq.mp h
  have : (M.t.qry s).i = i := by rw [h2]; simp
  exact ⟨⟨h1, hπ, this ▸ hi, by rw [this, h2]⟩, this⟩
theorem node_spec {H : M.Run} {π : S.Proof} (hπ : π ∈ M.Out H) (i : ℕ) (hi : i ≤ π.last) :
    ∃ s, M.node H π i = some s ∧ (s, π.lk i, π.ρ i) ∈ M.t.log H := by
  obtain ⟨s, h1, h2, -⟩ := M.nodes hπ i hi
  exact ⟨s, M.node_eq.mpr ⟨⟨_, h1⟩, h2⟩, h1⟩
theorem val_eq {s : M.Fork} {H : M.Run} {u : S.Val} :
    M.val s H = some u ↔ ∃ π, M.At s H π ∧ π.val (M.t.qry s).i = u := by
  simp only [val, Option.map_eq_some_iff, prf_eq]
theorem At.val {M : MainLine S} {s : M.Fork} {H : M.Run} {π : S.Proof} (h : M.At s H π) :
    M.val s H = some (π.val (M.t.qry s).i) := M.val_eq.mpr ⟨π, h, rfl⟩
theorem At.pos {M : MainLine S} {s : M.Fork} {H : M.Run} {π : S.Proof} (h : M.At s H π) :
    M.posAt s H = π.pos := by simp [posAt, M.prf_eq.mpr h]
theorem posAt_sub (s : M.Fork) (H : M.Run) : M.posAt s H ⊆ range (S.iop (M.t.qry s).id).ℓ := by
  cases h : M.prf s H with
  | none => simp [posAt, h]
  | some π => have := M.prf_eq.mp h; rw [this.pos, this.id]; exact (S.iop π.id).pos_sub _
theorem At.past {M : MainLine S} {s : M.Fork} {H : M.Run} {π : S.Proof} (h : M.At s H π) :
    M.t.past s ⊆ M.t.log H ∧
    ∀ j < (M.t.qry s).i, ∃ s', (s', π.lk j, π.ρ j) ∈ M.t.past s ∧ M.t.qry s' = π.q j := by
  obtain ⟨⟨a, ha⟩, hπ, hi, hq⟩ := h
  obtain ⟨s1, h1, h2, h3⟩ := M.nodes hπ _ hi
  obtain rfl : s1 = s := congrArg Prod.fst (M.uniq h1 ha (h2.trans hq))
  exact ⟨M.t.past_sub H _ ha, h3⟩

/-- Candidates: s fixes the type, the statement, the earlier challenges and s_1. -/
theorem candidates {s : M.Fork} {H H' : M.Run} {π π' : S.Proof} (h : M.At s H π) (h' : M.At s H' π') :
    π.id = π'.id ∧ π.x = π'.x ∧ π.d (M.t.qry s).i = π'.d (M.t.qry s).i ∧
    (∀ j < (M.t.qry s).i, π.ρ j = π'.ρ j) ∧ M.node H π 0 = M.node H' π' 0 := by
  have hq := h.2.2.2.trans h'.2.2.2.symm
  obtain ⟨e1, e2, e3⟩ := of_q hq
  obtain ⟨sub, p⟩ := h.past
  obtain ⟨sub', p'⟩ := h'.past
  have step : ∀ j < (M.t.qry s).i, π.q j = π'.q j → (π.lk j, π.ρ j) = (π'.lk j, π'.ρ j) := by
    intro j hj e
    obtain ⟨a, ha, qa⟩ := p j hj
    obtain ⟨b, hb, qb⟩ := p' j hj
    exact congrArg Prod.snd (M.uniq (sub ha) (sub hb) (qa.trans (e.trans qb.symm)))
  have all : ∀ j < (M.t.qry s).i, π.q j = π'.q j := by
    intro j
    induction j with
    | zero => intro _; exact q_zero hq
    | succ j ih =>
      intro hj
      have := step j (by omega) (ih (by omega))
      simp only [q, e1, e2, ds_down e3 (j+1) hj.le, (Prod.mk.inj this).1]
  refine ⟨e1, e2, d_eq e3, fun j hj => (Prod.mk.inj (step j hj (all j hj))).2, ?_⟩
  rcases Nat.eq_zero_or_pos (M.t.qry s).i with h0 | h0
  · rw [M.node_eq.mpr ⟨h.1, by rw [← h.2.2.2, h0]⟩, M.node_eq.mpr ⟨h'.1, by rw [← h'.2.2.2, h0]⟩]
  · obtain ⟨a, ha, qa⟩ := p 0 h0
    rw [M.node_eq.mpr ⟨⟨_, sub ha⟩, qa⟩, M.node_eq.mpr ⟨⟨_, sub' ha⟩, qa.trans (q_zero hq)⟩]

/-- any K_i + 1 values at s solve S_i. -/
theorem values_solve (s : M.Fork) (U : Finset S.Val) (hU : ∀ u ∈ U, ∃ H, M.val s H = some u)
    (hc : S.K (M.t.qry s).id (M.t.qry s).i + 1 ≤ #U) : S.Solves (M.t.qry s).id (M.t.qry s).i U := by
  simp only [val_eq] at hU
  by_cases inj : Set.InjOn Prod.fst (U : Set S.Val)
  · left
    refine ⟨by rwa [card_image_of_injOn inj], ?_⟩
    obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < #U)
    obtain ⟨H0, π0, h0, -⟩ := hU u0 hu0
    refine ⟨π0.d (M.t.qry s).i, fun u hu => ?_⟩
    obtain ⟨H, π, h, rfl⟩ := hU u hu
    rw [(M.candidates h0 h).2.2.1, (M.check H π h.2.1).1 _ h.2.2.1, h.id]; rfl
  · right
    simp only [Set.InjOn, not_forall] at inj
    obtain ⟨u, hu, u', hu', e, ne⟩ := inj
    refine ⟨u, hu, u', hu', ?_⟩
    obtain ⟨H, π, h, rfl⟩ := hU u hu
    obtain ⟨H', π', h', rfl⟩ := hU u' hu'
    have l := M.label H π h.2.1
    have l' := M.label H' π' h'.2.1
    have hβ : π.β ≠ π'.β := fun e' => ne (Prod.ext e e')
    unfold LabelOK at l l'
    rw [← (M.candidates h h').1, ← (of_τ e).1] at l'
    cases hl : S.lab π.id with
    | none => simp only [hl] at l l'; exact absurd (l.trans l'.symm) hβ
    | some g =>
      simp only [hl] at l l'
      obtain ⟨a, ea, ha⟩ := l
      obtain ⟨a', ea', ha'⟩ := l'
      exact ⟨a, a', ea, ea', fun e' => hβ (by rw [ea, ea']; exact congrArg some e'), ha.trans ha'.symm⟩

variable (s : M.Fork) (u : S.Val) (p : ℕ)
theorem table_src {o : S.Opening} (l : List M.Run) (h : M.table s u p l = some o) :
    ∃ H π, M.At s H π ∧ π.val (M.t.qry s).i = u ∧ p ∈ π.pos ∧ π.opn p = o := by
  induction l with
  | nil => simp [table] at h
  | cons a l ih =>
    simp only [table] at h; split_ifs at h with hc
    · obtain ⟨π, h1, h2⟩ := Option.map_eq_some_iff.mp h
      have h3 := M.prf_eq.mp h1
      exact ⟨a, π, h3, Option.some.inj (h3.val.symm.trans hc.1), h3.pos ▸ hc.2, h2⟩
    · exact ih h
theorem table_append (l l' : List M.Run) :
    (p ∈ opened (M.val s) (M.posAt s) u l → ∃ o, M.table s u p l = some o ∧ M.table s u p (l ++ l') = some o) ∧
    (p ∉ opened (M.val s) (M.posAt s) u l → M.table s u p l = none) := by
  induction l with
  | nil => simp [opened, table]
  | cons a l ih =>
    by_cases hc : M.val s a = some u ∧ p ∈ M.posAt s a
    · obtain ⟨π, h, -⟩ := M.val_eq.mp hc.1
      refine ⟨fun _ => ⟨π.opn p, ?_, ?_⟩, fun h' => absurd ?_ h'⟩
      · simp only [table, if_pos hc, M.prf_eq.mpr h, Option.map_some]
      · simp only [List.cons_append, table, if_pos hc, M.prf_eq.mpr h, Option.map_some]
      · simp [opened, hc.1, hc.2]
    · have : p ∈ opened (M.val s) (M.posAt s) u (a :: l) ↔ p ∈ opened (M.val s) (M.posAt s) u l := by
        simp only [mem_opened, List.mem_cons, exists_eq_or_imp, hc, false_or]
      simpa only [List.cons_append, table, if_neg hc, this] using ih
end MainLine
end TapeTheorems

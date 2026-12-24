import Extraction.LedgerTheorem
/-! The hit bound for keys: the unfiltered reading depends on a key only through its digest. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
namespace Tree
variable {Qry Ans : Type} [Fintype Ans] {β : Type}

/-- Two programs with outputs are the same up to cuts: they take the same steps and give the same output,
except below nodes where both give none on every run (after Reveal). -/
inductive Same : (t : Tree Qry Ans) → (t.Run → Option β) → (t' : Tree Qry Ans) → (t'.Run → Option β) → Prop
  | leaf {o o'} : o () = o' () → Same leaf o leaf o'
  | coin {n μ nx nx' o o'} : (∀ i, Same (nx i) (fun H => o ⟨i, H⟩) (nx' i) fun H => o' ⟨i, H⟩) →
      Same (coin n μ nx) o (coin n μ nx') o'
  | sample {q fl fk fl' fk' o o'} : Same fl (fun H => o (.inl H)) fl' (fun H => o' (.inl H)) →
      (∀ a, Same (fk a) (fun H => o (.inr ⟨a, H⟩)) (fk' a) fun H => o' (.inr ⟨a, H⟩)) →
      Same (sample q fl fk) o (sample q fl' fk') o'
  | cut {t t' o o'} : (∀ H, o H = none) → (∀ H, o' H = none) → Same t o t' o'

variable (O : Oracle Qry Ans)
theorem Same.mean {t t' : Tree Qry Ans} {o : t.Run → Option β} {o'} (h : Same t o t' o') (g : Option β → ℝ) :
    (law O t).E (fun H => g (o H)) = (law O t').E fun H => g (o' H) := by
  induction h with
  | leaf e => exact Law.E_congr _ fun () => congrArg g e
  | coin _ ih => rw [E_coin, E_coin]; exact sum_congr rfl fun i _ => congrArg _ (ih i)
  | sample _ _ ih1 ih2 =>
    rw [E_sample, E_sample]
    exact congrArg₂ _ (congrArg _ ih1) (congrArg _ (sum_congr rfl fun a _ => congrArg _ (ih2 a)))
  | cut e e' => simp only [e, e', Law.E_const]
/-- Σ_s Pr[s] Ψ(query at s, law of the output of a draw from s) -/
noncomputable def forkSum (Ψ : Qry → ((Option β → ℝ) → ℝ) → ℝ) (t : Tree Qry Ans) (o : t.Run → Option β) : ℝ :=
  ∑ s, reach O t s * Ψ (t.qry s) fun g => (fresh O t s).E fun x => g (o (t.graft s x.1 x.2))
theorem Same.forks (Ψ : Qry → ((Option β → ℝ) → ℝ) → ℝ) (h0 : ∀ q, Ψ q (fun g => g none) = 0)
    {t t' : Tree Qry Ans} {o : t.Run → Option β} {o'} (h : Same t o t' o') : forkSum O Ψ t o = forkSum O Ψ t' o' := by
  unfold forkSum
  induction h with
  | leaf e => exact (Fintype.sum_empty (ι := Empty) _).trans (Fintype.sum_empty (ι := Empty) _).symm
  | coin _ ih =>
    rw [fsum_coin, fsum_coin]
    refine sum_congr rfl fun i _ => ?_
    simp only [reach, mul_assoc, ← mul_sum]
    exact congrArg _ (ih i)
  | @sample q fl fk fl' fk' o o' _ h2 ih1 ih2 =>
    rw [fsum_sample, fsum_sample]
    simp only [reach, mul_assoc, ← mul_sum]
    refine congrArg₂ _ (congrArg _ (congrArg (Ψ q) (funext fun g => ?_))) (congrArg₂ _ (congrArg _ ih1)
      (congrArg _ (sum_congr rfl fun a _ => congrArg _ (ih2 a))))
    refine (E_fresh O (Tree.sample q fl fk) none _).trans (Eq.trans ?_ (E_fresh O (Tree.sample q fl' fk') none _).symm)
    exact sum_congr rfl fun a _ => congrArg _ ((h2 a).mean O g)
  | cut e e' => simp only [e, e', Law.E_const, h0, mul_zero, sum_const_zero]
omit O in
theorem mem_log_graft (t : Tree Qry Ans) : ∀ s a H, (s, a) ∈ t.log (t.graft s a H) := by
  induction t with
  | leaf => intro s; exact s.elim
  | coin n μ nx ih => rintro ⟨i, s⟩ a H; exact List.mem_map_of_mem (ih i s a H)
  | sample q fl fk ih1 ih2 =>
    rintro (_ | s | ⟨b, s⟩) a H
    · exact List.mem_cons_self
    · exact List.mem_map_of_mem (ih1 s a H)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih2 b s a H))
end Tree

/-- Mean over n independent draws, from the mean e over one draw. -/
def ExF {β : Type} (e : (β → ℝ) → ℝ) : ℕ → (List β → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => e fun b => ExF e n fun l => f (b :: l)
theorem Ex_map {α β : Type} [Fintype α] (μ : Law α) (v : α → β) (n : ℕ) : ∀ f : List β → ℝ,
    ExF (fun g => μ.E fun a => g (v a)) n f = μ.Ex n fun l => f (l.map v) := by
  induction n with
  | zero => intro f; simp [ExF, Law.Ex_zero]
  | succ n ih => intro f; simp only [ExF, Law.Ex_succ, ih, List.map_cons]

/-- A guess whose law depends on z only through f z is right for total mass at most c |Y|. -/
theorem fibre {Z Y : Type} [Fintype Z] [Fintype Y] (f : Z → Y) (g : Z → Z → ℝ) (g0 : ∀ z z', 0 ≤ g z z')
    {c : ℕ} (g1 : ∀ z, ∑ z', g z z' ≤ c) (inv : ∀ z z', f z = f z' → g z = g z') :
    ∑ z, g z z ≤ c * Fintype.card Y := by
  rw [← sum_fiberwise univ f]
  refine (sum_le_sum (g := fun _ => (c : ℝ)) fun y _ => ?_).trans (by simp [mul_comm])
  rcases (univ.filter fun z => f z = y).eq_empty_or_nonempty with h | ⟨z0, h⟩
  · simp [h]
  · refine le_trans (le_trans (le_of_eq (sum_congr rfl fun z hz => ?_))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => g0 z0 z)) (g1 z0)
    rw [inv z z0 ((mem_filter.mp hz).2.trans (mem_filter.mp h).2.symm)]
theorem sum_update {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z] (j : ι) (F : (ι → Z) → ℝ) :
    Fintype.card Z * ∑ k, F k = ∑ k, ∑ z, F (Function.update k j z) := by
  have inv : Function.Involutive fun x : (ι → Z) × Z => (Function.update x.1 j x.2, x.1 j) := fun x => by simp
  rw [← Fintype.sum_prod_type', ← inv.bijective.sum_comp, Fintype.sum_prod_type]
  simp [mul_sum]

variable {S : Sys}
open Sys.Proof
/-- The proof in F with first query q and a label in Lab. -/
noncomputable def pick (Lab : Option S.Str → Prop) (q : S.Query) (F : Option (Finset S.Proof)) : Option S.Proof :=
  if h : ∃ π, π ∈ F.getD ∅ ∧ Lab π.β ∧ π.q 0 = q then some h.choose else none
noncomputable def table' (u : S.Val) (p : ℕ) : List (Option S.Proof) → Option S.Opening
  | [] => none
  | a :: l => if a.map (·.val 0) = some u ∧ p ∈ a.elim ∅ (·.pos) then a.map (·.opn p) else table' u p l
/-- The extractor without giving up, as a function of the labelled proofs on the tape. -/
noncomputable def guess (π : S.Proof) (l : List (Option S.Proof)) : S.Wit :=
  (S.iop π.id).Dec (π.x, π.y) (π.c π.last) fun p => (table' (π.val 0) p (l.take (sInf
    {j | π.pos ⊆ opened (Option.map (·.val 0)) (fun a => a.elim ∅ (·.pos)) (π.val 0) (l.take j)}))).map (·.col)
noncomputable def Ψ (n : ℕ) (Lab : Option S.Str → Prop) (A : S.Wit → Prop) (q : S.Query)
    (e : (Option (Finset S.Proof) → ℝ) → ℝ) : ℝ :=
  e fun F => (pick Lab q F).elim 0 fun π => ExF (fun g => e fun F => g (pick Lab q F)) n fun l => ind (A (guess π l))

namespace MainLine
variable (M : MainLine S)
noncomputable def view (Lab : Option S.Str → Prop) (s : M.Fork) (a : M.Run) : Option S.Proof :=
  pick Lab (M.t.qry s) (if M.On s a then some (M.Out a) else none)
theorem view_eq {Lab s a π} (h0 : (M.t.qry s).i = 0) : M.view Lab s a = some π ↔ M.At s a π ∧ Lab π.β := by
  have e : ∀ π : S.Proof, (π ∈ (if M.On s a then some (M.Out a) else none).getD ∅ ∧ Lab π.β ∧ π.q 0 = M.t.qry s) ↔
      M.At s a π ∧ Lab π.β := by
    intro π; unfold At; rw [h0]; split_ifs with h <;> simp [h]; tauto
  unfold view
  generalize (if M.On s a then some (M.Out a) else none) = F at e ⊢
  unfold pick; split_ifs with h
  · have h' := (e _).mp h.choose_spec
    exact ⟨fun x => Option.some.inj x ▸ h', fun x => (M.prf_eq.mpr h'.1).symm.trans (M.prf_eq.mpr x.1)⟩
  · simp only [false_iff]; exact fun x => h ⟨π, (e π).mpr x⟩
theorem view_tape {Lab s} {u : S.Val} (h0 : (M.t.qry s).i = 0) (hu : Lab u.2) (l : List M.Run) :
    opened (M.val s) (M.posAt s) u l =
      opened (Option.map (·.val 0)) (fun a => a.elim ∅ (·.pos)) u (l.map (M.view Lab s)) ∧
    ∀ p, M.table s u p l = table' u p (l.map (M.view Lab s)) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons a l ih =>
    simp only [opened, table, table', List.map_cons, ih.1, ih.2]
    by_cases hv : M.val s a = some u
    · obtain ⟨π, hat, e⟩ := M.val_eq.mp hv
      rw [h0] at e
      have : M.view Lab s a = some π := (M.view_eq h0).mpr ⟨hat, by subst e; exact hu⟩
      simp [hv, this, e, hat.pos, M.prf_eq.mpr hat]
    · have : ¬ (M.view Lab s a).map (·.val 0) = some u := by
        rw [Option.map_eq_some_iff]; rintro ⟨π, h1, h2⟩
        exact hv (M.val_eq.mpr ⟨π, ((M.view_eq h0).mp h1).1, h0 ▸ h2⟩)
      simp only [hv, this, false_and, if_false, implies_true, and_self]
/-- Without giving up, the extractor returns whatever Ext returns. -/
theorem Ext_guess {Lab H tp π s w} (hπ : π ∈ M.Out H) (hs : M.node H π 0 = some s) (hu : Lab π.β)
    (h : M.Ext H tp π = .wit w) : guess π ((tp s).map (M.view Lab s)) = w := by
  obtain ⟨hat, h0⟩ := M.at_of_node hπ (Nat.zero_le _) hs
  have vt := M.view_tape (u := π.val 0) h0 hu
  simp only [Ext, hs, Option.elim_some, finish, close] at h
  split_ifs at h with c1 c2
  have : sInf {j | π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) ((tp s).take j)} = M.reads s π (tp s) := by
    refine le_antisymm (Nat.sInf_le c1.2) (not_lt.mp fun hlt => ?_)
    have m := Nat.sInf_mem (s := {j | π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) ((tp s).take j)}) ⟨_, c1.2⟩
    unfold reads at hlt
    rw [← hat.pos] at hlt m
    obtain ⟨-, u, hv, -, hn⟩ := new_of_lt_eReads _ _ _ _ H (h0 ▸ hat.val) (hat.pos ▸ (S.iop π.id).pos_ne _) _ _ hlt
    obtain rfl : u = π.val 0 := Option.some.inj (hv.symm.trans (h0 ▸ hat.val))
    exact hn m
  simp only [guess, ← List.map_take, ← fun l => (vt l).1, ← fun l => (vt l).2, this]
  exact Res.wit.inj h
theorem hit_forks (n : ℕ) (Lab : M.Fork → Option S.Str → Prop) (A : M.Fork → S.Wit → Prop)
    (o : M.Run → Option (Finset S.Proof))
    (ho : ∀ s H, M.On s H → pick (Lab s) (M.t.qry s) (some (M.Out H)) = pick (Lab s) (M.t.qry s) (o H)) :
    M.Pr n (fun H tp => ∃ π ∈ M.Out H, ∃ s w, M.node H π 0 = some s ∧ Lab s π.β ∧ M.Ext H tp π = .wit w ∧ A s w) ≤
    ∑ s, M.reach s * Ψ n (Lab s) (A s) (M.t.qry s) fun g =>
      (M.t.fresh S.oracle s).E fun x => g (o (M.t.graft s x.1 x.2)) := by
  let G : M.Fork → M.Run → List M.Run → ℝ := fun s H l =>
    (M.view (Lab s) s H).elim 0 fun π => ind (A s (guess π (l.map (M.view (Lab s) s))))
  have G0 : ∀ H (tp : M.Tapes), ∀ x ∈ (M.t.log H).map fun e => G e.1 H (tp e.1), 0 ≤ x := by
    intro H tp x hx
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    simp only [G]; cases M.view (Lab e.1) e.1 H; exacts [le_rfl, ind_nonneg _]
  refine (M.Mean_mono n (g := fun H tp => ((M.t.log H).map fun e => G e.1 H (tp e.1)).sum) fun H tp _ =>
    ind_le (List.sum_nonneg (G0 H tp)) ?_).trans (le_of_eq ?_)
  · rintro ⟨π, hπ, s, w, hs, hl, hE, hA⟩
    obtain ⟨hat, h0⟩ := M.at_of_node hπ (Nat.zero_le _) hs
    obtain ⟨a, ha⟩ := hat.1
    refine List.single_le_sum (G0 H tp) _ (List.mem_map.mpr ⟨_, ha, ?_⟩)
    simp only [G, (M.view_eq h0).mpr ⟨hat, hl⟩, Option.elim_some, M.Ext_guess hπ hs hl hE, ind_pos hA]
  · rw [Mean_log]
    refine sum_congr rfl fun s _ => congrArg _ ?_
    have e : ∀ g : Option S.Proof → ℝ, ((M.t.fresh S.oracle s).E fun x =>
        g (pick (Lab s) (M.t.qry s) (o (M.t.graft s x.1 x.2)))) =
        (M.t.draw S.oracle s).E fun a => g (M.view (Lab s) s a) := by
      intro g
      rw [Tree.draw, Law.E_map]
      refine Law.E_congr _ fun x => ?_
      have on : M.On s (M.t.graft s x.1 x.2) := ⟨_, M.t.mem_log_graft s x.1 x.2⟩
      rw [view, if_pos on, ho s _ on]
    simp only [Ψ, e, Ex_map]
    rw [e fun v => v.elim 0 fun π => (M.t.draw S.oracle s).Ex n fun l =>
      ind (A s (guess π (l.map (M.view (Lab s) s))))]
    refine Law.E_congr _ fun H => ?_
    simp only [G]; cases M.view (Lab s) s H
    exacts [Law.Ex_const _ _ _, rfl]
end MainLine

theorem Ψ_none (n Lab A) (q : S.Query) : Ψ n Lab A q (fun g => g none) = 0 := by simp [Ψ, pick]
/-- With at most c labelled proofs on a run, the guesses have total mass at most c. -/
theorem forkSum_total {Z : Type} [Fintype Z] (n : ℕ) (Lab : Option S.Str → Prop) (key : S.Wit → Z)
    (t : Tree S.Query S.Ans) (hf : ∀ H, ((t.qlog H).map Prod.fst).Nodup) (o : t.Run → Option (Finset S.Proof))
    {c : ℕ} (few : ∀ H, ∑ π ∈ (o H).getD ∅, ind (Lab π.β) ≤ c) :
    (∀ z, 0 ≤ t.forkSum S.oracle (Ψ n Lab fun w => key w = z) o) ∧
    ∑ z, t.forkSum S.oracle (Ψ n Lab fun w => key w = z) o ≤ c := by
  simp only [Tree.forkSum, Ψ, Ex_map]
  constructor
  · refine fun z => sum_nonneg fun s _ => mul_nonneg (t.reach_nonneg _ s) (Law.E_nonneg _ fun x => ?_)
    cases pick Lab (t.qry s) (o (t.graft s x.1 x.2))
    · exact le_rfl
    · simp only [Option.elim_some]; exact Law.E_nonneg _ fun _ => ind_nonneg _
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) ((t.lift S.oracle fun s _ H => ind (pick Lab (t.qry s) (o H) ≠ none)).symm.trans_le
    (Law.E_le _ fun H => ?_))
  · refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, ← Law.E_sum]
    refine congrArg _ (Law.E_congr _ fun x => ?_)
    cases pick Lab (t.qry s) (o (t.graft s x.1 x.2)) with
    | none => simp [ind]
    | some π =>
      simp only [Option.elim_some]
      rw [← Law.Ex_sum]
      simp [ind, Law.Ex_const]
  · have nd : (t.log H).Nodup := List.Nodup.of_map _ (List.Nodup.of_map _ (hf H))
    rw [← List.sum_toFinset _ nd]
    refine le_trans ((sum_le_sum (g := fun e => ∑ π ∈ (o H).getD ∅, ind (Lab π.β) * ind (π.q 0 = t.qry e.1))
      fun e _ => ?_).trans (sum_comm.trans_le (sum_le_sum fun π _ => ?_))) (few H)
    · simp only [← ind_and]
      exact (ind_mono fun h => by by_contra hc; exact h (dif_neg hc)).trans (ind_exists _ _)
    · rw [← mul_sum, sum_ind]
      refine mul_le_of_le_one_right (ind_nonneg _) (Nat.cast_le_one.mpr (card_le_one.mpr fun a ha b hb => ?_))
      exact Tree.log_inj (hf H) (List.mem_toFinset.mp (mem_filter.mp ha).1) (List.mem_toFinset.mp (mem_filter.mp hb).1)
        ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
end TapeTheorems

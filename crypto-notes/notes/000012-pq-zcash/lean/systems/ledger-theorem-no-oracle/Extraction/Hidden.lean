import Extraction.SupplyAuthority
import Extraction.Level
import Extraction.Mark
/-! Hidden signers: the extractor with name tapes and table tapes, its error and its cost.
All tapes, nested ones too, are cut at length n. One name tape and one table tape serve all values at s;
a main run has one value at s. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512
namespace TapeTheorems
open Sys.Proof
variable {S : Sys}

/-- Approvals are tied to spends; a witness of the spend may name the approval. Hid a H: the key in the
name a is unrevealed in H. -/
structure Hidden (M : MainLine S) where
  Appr : S.Ty → Prop
  tie : M.Run → S.Proof → S.Proof
  name : M.Run → S.Proof → S.Wit → Option S.Str
  port : S.Port → S.Hash
  Hid : S.Str → M.Run → Prop
  nT : ℕ
  tie_mem : ∀ H, ∀ π ∈ M.Out H, Appr π.id → tie H π ∈ M.Out H ∧ ¬ Appr (tie H π).id
  tie_few : ∀ H σ, ∑ π ∈ M.Out H with Appr π.id, ind (tie H π = σ) ≤ nT
  name_ok : ∀ H π w a, name H π w = some a → S.h a = port π.y ∧ Hid a H

namespace MainLine
variable (M : MainLine S) (n : ℕ)
abbrev Raw := M.Fork → Fin n → M.Run
/-- An entry of a name tape: a draw with fresh tapes. -/
abbrev Entry := M.Run × M.Raw n
/-- List tapes, name tapes, table tapes. -/
abbrev Coins := M.Raw n × (M.Fork → Fin n → M.Entry n) × M.Raw n
noncomputable def tl : Law (M.Raw n) := Law.pi fun s => Law.pi fun _ => M.t.draw S.oracle s
noncomputable def el (s : M.Fork) : Law (M.Entry n) := (M.t.draw S.oracle s).prod (M.tl n)
noncomputable def coins : Law (M.Coins n) := (M.tl n).prod ((Law.pi fun s => Law.pi fun _ => M.el n s).prod (M.tl n))
noncomputable def Mean3 (f : M.Run → M.Coins n → ℝ) : ℝ := M.law.E fun H => (M.coins n).E (f H)
variable {M n}
def un {α : Type} (v : M.Fork → Fin n → α) (s : M.Fork) : List α := List.ofFn (v s)
/-- Runs and Dec for one call of Ext. -/
noncomputable def cst (H : M.Run) (tp : M.Tapes) (σ : S.Proof) : ℕ :=
  (M.node H σ 0).elim 0 fun s => M.reads s σ (tp s) + 1
end MainLine

namespace Hidden
open MainLine
variable {M : MainLine S} (D : Hidden M) {n : ℕ}
/-- The name of approval π, by Ext on its tied spend. -/
noncomputable def nm (H : M.Run) (tp : M.Tapes) (π : S.Proof) : Option S.Str :=
  (M.wits H tp (D.tie H π)).bind (D.name H π)
/-- The name that an entry yields for the value u, and the cost of reading the entry. -/
noncomputable def named (s : M.Fork) (u : S.Val) (e : M.Entry n) : Option S.Str :=
  (M.prf s e.1).bind fun π => if π.val 0 = u then D.nm e.1 (un e.2) π else none
noncomputable def ecost (s : M.Fork) (u : S.Val) (e : M.Entry n) : ℕ :=
  1 + (M.prf s e.1).elim 0 fun π => if π.val 0 = u then cst e.1 (un e.2) (D.tie e.1 π) else 0
/-- Draws that leave the key of a unrevealed. -/
noncomputable def gate (a : S.Str) (l : List M.Run) : List M.Run := l.filter fun b => D.Hid a b
noncomputable def tReads (s : M.Fork) (π : S.Proof) (a : S.Str) (l : List M.Run) : ℕ :=
  sInf {j | π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) (D.gate a (l.take j)) ∨ j = l.length}
/-- The extractor on an approval with name a at s: filter, first name, table. -/
noncomputable def extA (H : M.Run) (x : M.Coins n) (π : S.Proof) (s : M.Fork) (a : S.Str) : Res S :=
  if M.Fil 0 H (un x.1) π = .pass then
    ((un x.2.1 s).findSome? (D.named s (π.val 0))).elim .nothing fun a' =>
      if a' = a then
        let seen := D.gate a ((un x.2.2 s).take (D.tReads s π a (un x.2.2 s)))
        if π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) seen then M.close s π seen else .nothing
      else .coll (a', a)
  else .nothing
/-- Its runs: filter, Dec, name tape with nested calls, table tape. -/
noncomputable def timeA (H : M.Run) (x : M.Coins n) (π : S.Proof) (s : M.Fork) (a : S.Str) : ℕ :=
  fReads (M.val s) (S.K π.id 0) (π.val 0) ∅ (un x.1 s) + 1 + if M.Fil 0 H (un x.1) π = .pass then
    uncut (fun e => D.named s (π.val 0) e ≠ none) (D.ecost s (π.val 0)) (un x.2.1 s) +
    if (un x.2.1 s).findSome? (D.named s (π.val 0)) = some a then D.tReads s π a (un x.2.2 s) else 0 else 0
noncomputable def ext (H : M.Run) (x : M.Coins n) (π : S.Proof) : Res S :=
  if D.Appr π.id then (M.node H π 0).elim .nothing fun s => (D.nm H (un x.1) π).elim .nothing (D.extA H x π s)
  else M.Ext H (un x.1) π
/-- Units of T beyond the main run and Brk. -/
noncomputable def time (H : M.Run) (x : M.Coins n) : ℕ :=
  ∑ σ ∈ M.Out H with ¬ D.Appr σ.id, cst H (un x.1) σ +
  ∑ π ∈ M.Out H with D.Appr π.id, (M.node H π 0).elim 0 fun s => (D.nm H (un x.1) π).elim 0 (D.timeA H x π s)
/-- A collision, or witnesses for all spends and all named approvals. -/
def Ok (H : M.Run) (x : M.Coins n) : Prop :=
  (∃ π ∈ M.Out H, ∃ z, D.ext H x π = .coll z ∧ Coll S.h z) ∨
  ∀ π ∈ M.Out H, (D.Appr π.id → D.nm H (un x.1) π ≠ none) → ∃ w, D.ext H x π = .wit w ∧ π.Witness w

/-! ### Error -/
theorem nm_ok {H tp π a} (h : D.nm H tp π = some a) : S.h a = D.port π.y ∧ D.Hid a H := by
  obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.mp h; exact D.name_ok _ _ _ _ h
theorem le_uncut {Ω : Type} (Q : Ω → Prop) (c : Ω → ℕ) (c1 : ∀ a, 1 ≤ c a) (l : List Ω) (h : ∀ a ∈ l, ¬ Q a) :
    l.length ≤ uncut Q c l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := c1 a
    simp only [uncut, if_neg (h a List.mem_cons_self), List.length_cons]; omega
noncomputable def src (x : M.Coins n) (s : M.Fork) (u : S.Val) : List M.Run :=
  if D.Appr (M.t.qry s).id then ((un x.2.1 s).findSome? (D.named s u)).elim [] fun a => D.gate a (un x.2.2 s)
  else un x.1 s
theorem ok_of {H : M.Run} {x : M.Coins n} (hl : ∀ π ∈ M.Out H, ∀ i ≤ π.last, M.Fil i H (un x.1) π = .pass)
    (hb : ¬ M.Bad H (un x.1) (D.src x)) (ht : D.time H x < n) : D.Ok H x := by
  have len : ∀ {α : Type} (v : M.Fork → Fin n → α) s, (un v s).length = n := fun v s => by simp [un]
  by_cases hc : ∃ π ∈ M.Out H, ∃ z, D.ext H x π = .coll z ∧ Coll S.h z
  · exact Or.inl hc
  refine Or.inr fun π hπ hn => Or.resolve_left ?_ fun h => hc ⟨π, hπ, h⟩
  obtain ⟨s, hs, -⟩ := M.node_spec hπ 0 (Nat.zero_le _)
  obtain ⟨hat, h0⟩ := M.at_of_node hπ (Nat.zero_le _) hs
  have p0 := hl π hπ 0 (Nat.zero_le _)
  unfold time at ht
  by_cases ap : D.Appr π.id
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hn ap)
    have t := single_le_sum (f := fun π => (M.node H π 0).elim 0 fun s => (D.nm H (un x.1) π).elim 0 (D.timeA H x π s))
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hπ, ap⟩ : π ∈ (M.Out H).filter fun π => D.Appr π.id)
    simp only [hs, ha, Option.elim_some, timeA, if_pos p0] at t
    simp only [ext, if_pos ap, hs, ha, Option.elim_some, extA, if_pos p0]
    cases hf : (un x.2.1 s).findSome? (D.named s (π.val 0)) with
    | none =>
      have := le_uncut (fun e => D.named s (π.val 0) e ≠ none) (D.ecost s (π.val 0)) (fun _ => Nat.le_add_right _ _) _
        fun e he => not_not.mpr (List.findSome?_eq_none_iff.mp hf e he)
      rw [len] at this; omega
    | some a' =>
      simp only [Option.elim_some]
      by_cases e : a' = a
      · subst e
        rw [if_pos hf] at t
        have cov := (Nat.sInf_mem (s := {j | π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0)
          (D.gate a' ((un x.2.2 s).take j)) ∨ j = (un x.2.2 s).length}) ⟨_, Or.inr rfl⟩).resolve_right fun e => by
            have : D.tReads s π a' (un x.2.2 s) = n := e.trans (len _ _)
            omega
        change π.pos ⊆ opened _ _ _ (D.gate a' ((un x.2.2 s).take (D.tReads s π a' (un x.2.2 s)))) at cov
        rw [if_pos rfl, if_pos cov]
        have pre : D.gate a' ((un x.2.2 s).take (D.tReads s π a' (un x.2.2 s))) <+: D.src x s (π.val 0) := by
          simp only [src, hat.id, if_pos ap, hf, Option.elim_some]
          exact (List.take_prefix _ _).filter _
        rw [List.prefix_iff_eq_take.mp pre] at cov ⊢
        exact M.close_ok hπ (hl π hπ) hs cov hb
      · rw [if_neg e]
        obtain ⟨en, -, he⟩ := List.exists_of_findSome?_eq_some hf
        obtain ⟨π', -, he⟩ := Option.bind_eq_some_iff.mp he
        split_ifs at he with ev
        exact Or.inl ⟨_, rfl, e, by rw [(D.nm_ok he).1, (D.nm_ok ha).1, (of_τ (Prod.mk.inj ev).1).1]⟩
  · have t := single_le_sum (f := cst H (un x.1)) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hπ, ap⟩ : π ∈ (M.Out H).filter fun π => ¬ D.Appr π.id)
    simp only [ext, if_neg ap]
    refine M.correct hπ (hl π hπ) (fun hE => ?_) (fun s' hs' => ?_) hb
    · rw [cst, hs, Option.elim_some, M.nothing_reads hs p0 hE, len] at t; omega
    · rw [src, (M.at_of_node hπ (Nat.zero_le _) hs').1.id, if_neg ap]
end Hidden

/-! ### Cost -/
namespace MainLine
variable (M : MainLine S) (n : ℕ)
theorem Mean3_list (f : M.Run → M.Tapes → ℝ) : M.Mean3 n (fun H x => f H (un x.1)) = M.Mean n f := by
  simp only [Mean3, coins, Mean, space, Law.E_prod, Law.E_const]; rfl
theorem Mean3_table (f : M.Run → M.Tapes → ℝ) : M.Mean3 n (fun H x => f H (un x.2.2)) = M.Mean n f := by
  simp only [Mean3, coins, Mean, space, Law.E_prod, Law.E_const]; rfl
theorem E_un {α : Type} [Fintype α] (μ : M.Fork → Law α) (s : M.Fork) (f : List α → ℝ) :
    (Law.pi fun s => Law.pi fun _ : Fin n => μ s).E (fun v => f (un v s)) = (μ s).Ex n f :=
  Law.E_pi (fun s => Law.pi fun _ : Fin n => μ s) s fun v => f (List.ofFn v)
theorem sum_round_eq (H : M.Run) (Pd : S.Ty → Prop) [DecidablePred fun π : S.Proof => Pd π.id] (i : ℕ)
    (hi : ∀ id, Pd id → i ≤ (S.iop id).last) (g : S.Proof → M.Fork → ℝ) :
    ∑ π ∈ M.Out H with Pd π.id, (M.node H π i).elim 0 (g π) = ((M.t.log H).map fun e =>
      ind ((M.t.qry e.1).i = i ∧ Pd (M.t.qry e.1).id) * (M.prf e.1 H).elim 0 fun π => g π e.1).sum := by
  rw [← List.sum_toFinset _ (List.Nodup.of_map _ (List.Nodup.of_map _ (M.fresh H)))]
  refine (sum_congr rfl (g := fun π => ∑ e ∈ (M.t.log H).toFinset, ind (M.node H π i = some e.1) * g π e.1)
    fun π hπ => ?_).trans (sum_comm.trans (sum_congr rfl fun e he => ?_))
  · obtain ⟨s, hs, hm⟩ := M.node_spec (mem_filter.mp hπ).1 i (hi _ (mem_filter.mp hπ).2)
    rw [sum_eq_single (s, π.lk i, π.ρ i) (fun e he ne => by
      rw [ind_neg fun h => ne (M.uniq (List.mem_toFinset.mp he) hm (congrArg _ (Option.some.inj (h.symm.trans hs)))),
        zero_mul]) fun h => absurd (List.mem_toFinset.mpr hm) h]
    simp [hs, ind]
  · have key : ∀ π ∈ (M.Out H).filter fun π => Pd π.id, M.node H π i = some e.1 →
        M.prf e.1 H = some π ∧ (M.t.qry e.1).i = i ∧ Pd (M.t.qry e.1).id := fun π hπ h => by
      obtain ⟨hat, h0⟩ := M.at_of_node (mem_filter.mp hπ).1 (hi _ (mem_filter.mp hπ).2) h
      exact ⟨M.prf_eq.mpr hat, h0, hat.id ▸ (mem_filter.mp hπ).2⟩
    by_cases c : (M.t.qry e.1).i = i ∧ Pd (M.t.qry e.1).id
    · cases hp : M.prf e.1 H with
      | none => rw [sum_eq_zero fun π hπ => by rw [ind_neg fun h => by simpa [hp] using (key π hπ h).1, zero_mul]]; simp
      | some π0 =>
        have hat := M.prf_eq.mp hp
        rw [sum_eq_single π0 (fun π hπ ne => by
          rw [ind_neg fun h => ne (Option.some.inj ((key π hπ h).1.symm.trans hp)), zero_mul])
          fun h => absurd (mem_filter.mpr ⟨hat.2.1, hat.id ▸ c.2⟩) h,
          ind_pos (M.node_eq.mpr ⟨hat.1, by rw [← hat.2.2.2, c.1]⟩), ind_pos c]
        rfl
    · rw [ind_neg c, zero_mul]
      exact sum_eq_zero fun π hπ => by rw [ind_neg fun h => c (key π hπ h).2, zero_mul]
theorem Mean3_first (Pd : S.Ty → Prop) [DecidablePred fun π : S.Proof => Pd π.id]
    (g : M.Run → M.Coins n → S.Proof → M.Fork → ℝ) :
    M.Mean3 n (fun H x => ∑ π ∈ M.Out H with Pd π.id, (M.node H π 0).elim 0 (g H x π)) =
    ∑ s, M.reach s * (ind ((M.t.qry s).i = 0 ∧ Pd (M.t.qry s).id) *
      (M.t.draw S.oracle s).E fun H => (M.coins n).E fun x => (M.prf s H).elim 0 fun π => g H x π s) := by
  have := M.t.lift_draw S.oracle fun s H => (M.coins n).E fun x =>
    ind ((M.t.qry s).i = 0 ∧ Pd (M.t.qry s).id) * (M.prf s H).elim 0 fun π => g H x π s
  simpa only [Mean3, fun H => M.sum_round_eq H Pd 0 fun _ _ => Nat.zero_le _, Law.E_listSum, Law.E_mul] using this
theorem first_le (Pd : S.Ty → Prop) {f g : M.Fork → ℝ} (h : ∀ s, (M.t.qry s).i = 0 → Pd (M.t.qry s).id → f s ≤ g s) :
    ∑ s, M.reach s * (ind ((M.t.qry s).i = 0 ∧ Pd (M.t.qry s).id) * f s) ≤
    ∑ s, M.reach s * (ind ((M.t.qry s).i = 0 ∧ Pd (M.t.qry s).id) * g s) :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
    by_cases c : (M.t.qry s).i = 0 ∧ Pd (M.t.qry s).id
    · simpa only [ind_pos c, one_mul] using h s c.1 c.2
    · simp only [ind_neg c, zero_mul, le_refl]) (Tree.reach_nonneg _ _ s)
theorem first_N (Pd : S.Ty → Prop) (c : S.Ty → ℝ) :
    ∑ s, M.reach s * (ind ((M.t.qry s).i = 0 ∧ Pd (M.t.qry s).id) * c (M.t.qry s).id) =
    ∑ id, ind (Pd id) * c id * M.N id 0 := by
  rw [sum_first]; simp only [ind_and, mul_assoc]
theorem pos_ne {s : M.Fork} {a : M.Run} {u : S.Val} (h : M.val s a = some u) : (M.posAt s a).Nonempty := by
  obtain ⟨π, hat, -⟩ := M.val_eq.mp h
  rw [hat.pos]; exact (S.iop π.id).pos_ne _
end MainLine

namespace Hidden
open MainLine
variable {M : MainLine S} (D : Hidden M) (n : ℕ)
theorem cast_elim {α : Type} (o : Option α) (f : α → ℕ) : ((o.elim 0 f : ℕ) : ℝ) = o.elim 0 fun a => (f a : ℝ) := by
  cases o <;> simp
theorem cost_spends : M.Mean3 n (fun H x => ∑ σ ∈ M.Out H with ¬ D.Appr σ.id, (cst H (un x.1) σ : ℝ)) ≤
    ∑ id, ind (¬ D.Appr id) * (S.K id 0 * (S.iop id).ℓ + 1) * M.N id 0 := by
  simp only [cst, cast_elim]
  rw [M.Mean3_first n (fun id => ¬ D.Appr id), ← M.first_N]
  refine M.first_le (fun id => ¬ D.Appr id) fun s h0 _ => le_trans ?_ (add_le_add
    (cover_cost (M.t.draw S.oracle s) (M.val s) _ _ _ (M.posAt_sub s) (fun _ _ => M.pos_ne) n) le_rfl)
  rw [← Law.E_const (M.t.draw S.oracle s) 1, ← Law.E_add]
  refine Law.E_mono _ fun H => ?_
  simp only [coins, Law.E_prod, Law.E_const]
  rw [← M.E_un n _ s, ← Law.E_const (M.tl n) 1]
  refine le_trans (Law.E_mono _ fun v => ?_) (Law.E_add _ _ _).le
  cases hp : M.prf s H with
  | none => exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  | some π => have hat := M.prf_eq.mp hp; simp [reads, hat.val, hat.pos, hat.id, h0]

theorem nm_update {H π s} (hat : M.At s H π) (ap : D.Appr π.id) (v : M.Raw n) (b : Fin n → M.Run) :
    D.nm H (un (Function.update v s b)) π = D.nm H (un v) π := by
  obtain ⟨h1, h2⟩ := D.tie_mem H π hat.2.1 ap
  obtain ⟨s', hs, -⟩ := M.node_spec h1 0 (Nat.zero_le _)
  have ne : s' ≠ s := fun e => h2 (by rw [← (M.at_of_node h1 (Nat.zero_le _) hs).1.id, e, hat.id]; exact ap)
  simp only [nm, wits, MainLine.Ext, hs, Option.elim_some, un, Function.update_of_ne ne]

theorem cost_fork (s : M.Fork) (h0 : (M.t.qry s).i = 0) (ap : D.Appr (M.t.qry s).id) :
    ((M.t.draw S.oracle s).E fun H => (M.coins n).E fun x => (M.prf s H).elim 0 fun π =>
      (((D.nm H (un x.1) π).elim 0 (D.timeA H x π s) : ℕ) : ℝ)) ≤
    S.K (M.t.qry s).id 0 * ((S.iop (M.t.qry s).id).ℓ + 2) + 1 + (M.t.draw S.oracle s).E fun H =>
      (M.coins n).E fun x => (M.prf s H).elim 0 fun π => (cst H (un x.1) (D.tie H π) : ℝ) := by
  set K := S.K (M.t.qry s).id 0 with hK
  set μ := M.t.draw S.oracle s
  let X : S.Val → List (M.Entry n) → ℝ := fun u l => uncut (fun e => D.named s u e ≠ none) (D.ecost s u) l
  let val' : List M.Run → List (M.Entry n) → M.Run → Option S.Val := fun l y b => (M.val s b).filter fun u =>
    u ∈ lst (M.val s) K ∅ l ∧ ∃ a, y.findSome? (D.named s u) = some a ∧ D.Hid a b
  let g1 := fun H l => (((M.val s H).elim 0 fun u => fReads (M.val s) K u ∅ l : ℕ) : ℝ)
  let g2 := fun H (x : M.Coins n) => (M.prf s H).elim 0 fun π =>
    ind (D.nm H (un x.1) π ≠ none) * ind (π.val 0 ∈ lst (M.val s) K ∅ (un x.1 s)) * X (π.val 0) (un x.2.1 s)
  let g3 := fun l y H z => (((val' l y H).elim 0 fun u => eReads (val' l y) K (M.posAt s) u (M.posAt s H) z : ℕ) : ℝ)
  have v' : ∀ {l y b u}, val' l y b = some u ↔ M.val s b = some u ∧ u ∈ lst (M.val s) K ∅ l ∧
      ∃ a, y.findSome? (D.named s u) = some a ∧ D.Hid a b := by simp [val', Option.filter_eq_some_iff]
  refine (Law.E_mono _ fun H => Law.E_mono _ (g := fun x => g1 H (un x.1 s) + 1 + g2 H x +
    g3 (un x.1 s) (un x.2.1 s) H (un x.2.2 s)) fun x => ?_).trans ?_
  · have n3 : 0 ≤ g3 (un x.1 s) (un x.2.1 s) H (un x.2.2 s) := Nat.cast_nonneg _
    have n1 : 0 ≤ g1 H (un x.1 s) := Nat.cast_nonneg _
    cases hp : M.prf s H with
    | none => simp only [g2, hp, Option.elim_none]; linarith
    | some π =>
      have hat := M.prf_eq.mp hp
      have hv : M.val s H = some (π.val 0) := h0 ▸ hat.val
      have hs := M.node_eq.mpr ⟨hat.1, (h0 ▸ hat.2.2.2.symm : M.t.qry s = π.q 0)⟩
      have n2 : 0 ≤ X (π.val 0) (un x.2.1 s) := Nat.cast_nonneg _
      cases ha : D.nm H (un x.1) π with
      | none => simp [g2, hp, ha, ind]; linarith
      | some a =>
        simp only [g1, g2, hp, ha, hv, Option.elim_some, timeA, Fil, hs, pass_iff, ← hat.id, ← hK, ne_eq,
          reduceCtorEq, not_false_eq_true, ind_pos trivial, one_mul]
        split_ifs with c1 c2
        · have hv' := v'.mpr ⟨hv, c1, a, c2, (D.nm_ok ha).2⟩
          have op : ∀ l, opened (M.val s) (M.posAt s) (π.val 0) (D.gate a l) =
              opened (val' (un x.1 s) (un x.2.1 s)) (M.posAt s) (π.val 0) l := fun l => by
            ext p; simp only [mem_opened, gate, List.mem_filter, decide_eq_true_eq, v', c1, c2, Option.some.injEq,
              exists_eq_left', true_and]
            exact exists_congr fun b => by tauto
          have : D.tReads s π a (un x.2.2 s) ≤
              eReads (val' (un x.1 s) (un x.2.1 s)) K (M.posAt s) (π.val 0) π.pos (un x.2.2 s) := by
            refine Nat.sInf_le ?_
            simp only [Set.mem_setOf_eq, op]
            cases hf : filt (val' (un x.1 s) (un x.2.1 s)) K (π.val 0) ∅ (un x.2.2 s) with
            | pass => exact eReads_spec _ _ _ _ _ _ hf
            | undecided => right; rw [eReads, if_neg (by simp [hf])]; exact undecided_reads _ _ _ _ _ hf
            | fail U =>
              obtain ⟨f1, f2⟩ := fail_spec _ _ _ _ _ hf
              refine absurd (f1.trans ((card_le_card fun w hw => ?_).trans (lst_card (M.val s) K (un x.1 s)))) (by simp)
              simp only [mem_insert] at hw
              rcases hw with rfl | hw
              exacts [c1, (v'.mp (f2 w hw).choose_spec.2).2.1]
          simp only [g3, hv', Option.elim_some, hat.pos, ind_pos c1, one_mul, X]
          exact_mod_cast by omega
        · simp only [ind_pos c1, one_mul, X]; push_cast; linarith
        · simp only [ind_neg c1, zero_mul]; push_cast; linarith
  simp only [Law.E_add, Law.E_const]
  have b1 : μ.E (fun H => (M.coins n).E fun x => g1 H (un x.1 s)) ≤ K := by
    simp only [coins, tl, Law.E_prod, Law.E_const, E_un]; exact filter_cost _ _ _ _
  have b3 : μ.E (fun H => (M.coins n).E fun x => g3 (un x.1 s) (un x.2.1 s) H (un x.2.2 s)) ≤
      K * (S.iop (M.t.qry s).id).ℓ := by
    simp only [coins, Law.E_prod]
    rw [Law.E_comm]; refine Law.E_le _ fun v => ?_
    rw [Law.E_comm]; refine Law.E_le _ fun y => ?_
    simp only [tl, E_un]
    exact cover_cost _ _ _ _ _ (M.posAt_sub s) (fun _ _ h => M.pos_ne (v'.mp h).1) n
  have b2 : μ.E (fun H => (M.coins n).E (g2 H)) ≤ K + μ.E fun H =>
      (M.coins n).E fun x => (M.prf s H).elim 0 fun π => (cst H (un x.1) (D.tie H π) : ℝ) := by
    have e1 : ∀ H, (M.coins n).E (g2 H) = μ.Ex n fun l => (M.tl n).E fun v => (M.prf s H).elim 0 fun π =>
        ind (D.nm H (un v) π ≠ none) * ind (π.val 0 ∈ lst (M.val s) K ∅ l) * (M.el n s).Ex n (X (π.val 0)) := by
      intro H
      cases hp : M.prf s H with
      | none => simp only [g2, hp, Option.elim_none, Law.E_const, Law.Ex_const]
      | some π =>
        have hat := M.prf_eq.mp hp
        simp only [g2, hp, Option.elim_some, coins, Law.E_prod, Law.E_const, Law.E_mul, Law.E_mul', E_un, Law.Ex]
        exact congrArg (· * _) (Law.pi_indep _ s (fun v => ind (D.nm H (un v) π ≠ none))
          (fun v b => by rw [D.nm_update n hat (hat.id ▸ ap)]) fun b => ind (π.val 0 ∈ lst (M.val s) K ∅ (List.ofFn b)))
    simp only [e1]
    refine (Law.E_comm _ _ _).trans_le (Law.E_le _ fun b => ?_)
    beta_reduce
    generalize hL : lst (M.val s) K ∅ (List.ofFn b) = L
    have cL : (#L : ℝ) ≤ K := by exact_mod_cast hL ▸ lst_card _ _ _
    refine le_trans (b := (M.el n s).E fun e => ∑ u ∈ L, ind (D.named s u e ≠ none) * (M.el n s).Ex n (X u)) ?_ ?_
    · rw [el, Law.E_prod]
      refine Law.E_mono _ fun H => Law.E_mono _ fun v => ?_
      have nn : ∀ u ∈ L, 0 ≤ ind (D.named s u (H, v) ≠ none) * (M.el n s).Ex n (X u) := fun u _ =>
        mul_nonneg (ind_nonneg _) (Law.E_nonneg _ fun _ => Nat.cast_nonneg _)
      cases hp : M.prf s H with
      | none => exact sum_nonneg nn
      | some π =>
        by_cases c : π.val 0 ∈ L
        · refine le_trans (le_of_eq ?_) (single_le_sum nn c); simp [named, hp, ind_pos c, el]
        · simp only [Option.elim_some, ind_neg c, mul_zero, zero_mul]; exact sum_nonneg nn
    · rw [Law.E_sum]
      refine (sum_le_sum fun u _ => (Law.E_mul' _ _ _).trans_le (uncut_mean _ _ (D.ecost s u) n)).trans ?_
      simp only [coins, Law.E_prod, Law.E_const]
      rw [← Law.E_sum, el, Law.E_prod, ← Law.E_const μ (K : ℝ), ← Law.E_add]
      refine Law.E_mono _ fun H => ?_
      rw [← Law.E_const (M.tl n) (K : ℝ), ← Law.E_add]
      refine Law.E_mono _ fun v => ?_
      simp only [ecost, Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      refine add_le_add cL ?_
      cases M.prf s H with
      | none => simp
      | some π => simp only [Option.elim_some, Nat.cast_ite, Nat.cast_zero, sum_ite_eq]; split_ifs <;> simp
  linarith

/-- The factor that replaces ℓ + 1. -/
noncomputable def factor (id : S.Ty) : ℝ := if D.Appr id then (S.iop id).ℓ + 3 else (1 + D.nT) * ((S.iop id).ℓ + 1)
/-- Cost of the extractor. -/
theorem cost (K1 : ∀ id, 1 ≤ S.K id 0) :
    M.Mean3 n (fun H x => D.time H x) ≤ ∑ id, S.K id 0 * D.factor id * M.N id 0 := by
  have nest : M.Mean3 n (fun H x => ∑ π ∈ M.Out H with D.Appr π.id, (M.node H π 0).elim 0 fun _ =>
      (cst H (un x.1) (D.tie H π) : ℝ)) ≤
      D.nT * M.Mean3 n fun H x => ∑ σ ∈ M.Out H with ¬ D.Appr σ.id, (cst H (un x.1) σ : ℝ) := by
    simp only [Mean3, ← Law.E_mul]
    refine Law.E_mono _ fun H => Law.E_mono _ fun x => ?_
    refine (sum_le_sum (g := fun π => ∑ σ ∈ M.Out H with ¬ D.Appr σ.id, ind (D.tie H π = σ) * cst H (un x.1) σ)
      fun π hπ => ?_).trans ?_
    · refine le_trans ?_ (single_le_sum (fun σ _ => mul_nonneg (ind_nonneg _) (Nat.cast_nonneg _))
        (mem_filter.mpr (D.tie_mem H π (mem_filter.mp hπ).1 (mem_filter.mp hπ).2)))
      cases M.node H π 0 <;> simp [ind]
    · rw [sum_comm, mul_sum]
      exact sum_le_sum fun σ _ => (sum_mul _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right (D.tie_few H σ) (Nat.cast_nonneg _))
  have appr := M.first_le D.Appr (D.cost_fork n)
  simp only [mul_add (ind _) (_ + 1), mul_add (M.reach _), sum_add_distrib] at appr
  rw [← M.Mean3_first n D.Appr fun H x π _ => (cst H (un x.1) (D.tie H π) : ℝ), ← M.Mean3_first n D.Appr
    fun H x π s => (((D.nm H (un x.1) π).elim 0 (D.timeA H x π s) : ℕ) : ℝ),
    M.first_N D.Appr fun id => S.K id 0 * ((S.iop id).ℓ + 2) + 1] at appr
  have sp := D.cost_spends n
  have nT0 : (0 : ℝ) ≤ D.nT := Nat.cast_nonneg _
  have e : M.Mean3 n (fun H x => D.time H x) =
      M.Mean3 n (fun H x => ∑ σ ∈ M.Out H with ¬ D.Appr σ.id, (cst H (un x.1) σ : ℝ)) +
      M.Mean3 n fun H x => ∑ π ∈ M.Out H with D.Appr π.id, (M.node H π 0).elim 0 fun s =>
        (((D.nm H (un x.1) π).elim 0 (D.timeA H x π s) : ℕ) : ℝ) := by
    simp only [time, Mean3, Nat.cast_add, Nat.cast_sum, Law.E_add, cast_elim (M.node _ _ _)]
  refine le_trans (b := (1 + D.nT) * ∑ id, ind (¬ D.Appr id) * (S.K id 0 * (S.iop id).ℓ + 1) * M.N id 0 +
    ∑ id, ind (D.Appr id) * (S.K id 0 * ((S.iop id).ℓ + 2) + 1) * M.N id 0) (by nlinarith) ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun id _ => ?_
  have k : (1 : ℝ) ≤ S.K id 0 := by exact_mod_cast K1 id
  rw [← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (M.N_nonneg id 0)
  by_cases c : D.Appr id <;> simp [factor, ind, c] <;> nlinarith

/-- Error of the extractor: that of the main extractor error bound, up to the cut. -/
theorem error (K1 : ∀ id, 1 ≤ S.K id 0) (hn : 0 < n) : M.Mean3 n (fun H x => ind (¬ D.Ok H x)) ≤
    S.sumKinds (fun id i => S.K id i * (S.iop id).ε i * M.N id i) + S.sumKinds (fun id i => M.Pr n (M.FWin id i)) +
    (S.sumKinds (fun id i => S.K id i * M.N id i) + ∑ id, S.K id 0 * D.factor id * M.N id 0) / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (Law.E_mono _ fun H => Law.E_mono _ (g := fun x => ind (M.Bad H (un x.1) (D.src x)) +
    ind (∃ π ∈ M.Out H, ∃ i ≤ π.last, M.Fil i H (un x.1) π ≠ .pass) + D.time H x / n) fun x => ?_).trans ?_
  · refine (ind_mono (q := (_ ∨ _) ∨ n ≤ D.time H x) fun no => ?_).trans ((ind_or _ _).trans
      (add_le_add (ind_or _ _) (ind_le (by positivity) fun h => (one_le_div n0).mpr (by exact_mod_cast h))))
    by_contra hc; push Not at hc
    exact no (D.ok_of hc.1.2 hc.1.1 hc.2)
  simp only [Law.E_add, Law.E_div]
  have b1 : M.law.E (fun H => (M.coins n).E fun x => ind (M.Bad H (un x.1) (D.src x))) ≤ _ :=
    (Law.E_comm _ _ _).trans_le (Law.E_le _ fun x => M.bad_prob _ _)
  have b2 := (M.Mean3_list n fun H tp => ind (∃ π ∈ M.Out H, ∃ i ≤ π.last, M.Fil i H tp π ≠ .pass)).trans_le
    (M.unlisted_prob n hn)
  have b3 := div_le_div_of_nonneg_right (D.cost n K1) n0.le
  unfold Mean3 at b2 b3
  rw [add_div]; linarith
end Hidden
end TapeTheorems

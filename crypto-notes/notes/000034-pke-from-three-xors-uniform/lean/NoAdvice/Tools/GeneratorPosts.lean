import Mathlib
import NoAdvice.Method.Private
import NoAdvice.Tools.GeneratorTables
import NoAdvice.Tools.TwoFamilies

/-! # The posts of the reduction for the quadratic generator

This file has two of the hybrid arguments in the proof of Proposition 18.2. The first changes the factors under all the
posts whose keys are used nowhere else. The second replaces the posts and the masked values, in the order of the gates.
A run is a part of the parameter here, so every hybrid is computed. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Quad hiding Item
reuse Pke.IndependentFactors.Quad.Print in ThreeXors.IndependentFactors.QuadraticGenerator.ViewLooksUniform :
  cellRank debtRank cellRank_lt form_congr cellRank_partner

/-! ## Facts that involve no algorithm -/

/-- A uniform element of a subspace absorbs a fixed one, also beside an independent string. -/
theorem law_add_fst {M Ω β : Type} [AddCommGroup M] [Module F2 M] [Finite M] [Finite Ω] [Nonempty Ω]
    {U : Submodule F2 M} (v : U) (Y : Ω → β) :
    (law fun u : U × Ω => ((u.1 : M), Y u.2)) = ((unifOn U).prod (law Y)).map fun y => (y.1 + v, y.2) := by
  rw [unifOn, ← law_pair, law_map]
  exact (law_comp_fst (fun _ => law_add_right v) fun u : U × Ω => ((u.1 : M), Y u.2)).symm

section Exact
variable {X W Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Cm] [Fintype Jx] {T : Setting X W Cm Jx}

variable (T) in
/-- Uniform values and posts for the cells, and uniform posts for the debts. -/
abbrev MaskedCoins : Type := (∀ o, Bl (T.w.cell o) × ∀ i, Bl (T.opening.win o i)) × ∀ d i, Bl (T.norm.win d i)

/-- The uniform value of a cell absorbs every table on its window. -/
theorem law_cell_add (good : T.Good) {o : Quad.Cell W Cm Jx} {v : Table X} (mem : v ∈ Bl (T.w.cell o)) :
    (law fun u : Bl (T.w.cell o) × ∀ i, Bl (T.opening.win o i) => ((u.1 : Table X), fun i => (u.2 i : Table X))) =
      ((unifOn (Bl (T.opening.D o))).prod (T.opening.unif o)).map fun y => (y.1 + v, y.2) := by
  rw [good.cell]
  exact law_add_fst (⟨v, mem⟩ : Bl (T.w.cell o)) fun (u : ∀ i, Bl (T.opening.win o i)) i => (u i : Table X)

/-- The factors under the posts of a debt depend only on the keys of smaller rank. -/
theorem debt_post_congr (m : Quad.Print T 0 1) (κ : Coef X W Cm Jx) (ct : Quad.Item W Cm → F2 × F2 → Table X) (d)
    (k k' : m.Keys) (cells : ∀ o, cellRank m o < debtRank m d → k.1 o = k'.1 o)
    (debts : ∀ d', debtRank m d' < debtRank m d → k.2 d' = k'.2 d') :
    (m.μ.post d · (m.debtData (form (m.wireTable k.2) κ ct) k.1)) =
      (m.μ.post d · (m.debtData (form (m.wireTable k'.2) κ ct) k'.1)) := by
  have key (live : ¬Idle m.rank d) : k.1 d.1 = k'.1 d.1 := cells _ (cellRank_lt _ live)
  have coefficient (live : ¬Idle m.rank d) :
      known m.v₀ m.j₀ (form (m.wireTable k.2) κ ct) d = known m.v₀ m.j₀ (form (m.wireTable k'.2) κ ct) d := by
    funext j
    obtain ⟨_ | o, x⟩ := d
    · rfl
    · exact congrFun (form_congr _ _ _ fun d' lt =>
        debts d' ((lt.trans_eq (cellRank_partner _ o j)).trans (cellRank_lt _ live))) _
  refine funext fun x => m.μ.post_congr d x ?_ ?_ <;> rintro i rfl <;>
    refine if_ctx_congr .rfl (fun _ => rfl) fun live => ?_
  · exact congrArg₂ (fun f x => f i.2.1 * m.ν.pair _ x _ i.2.2 0) (coefficient live) (key live)
  · exact congrArg (m.ν.pair _ · _ i.2 1) (key live)

end Exact

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X W Cm Jx : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Cm a)]
  [∀ a, Fintype (Cm a)] [∀ a, Coded (Jx a)] [∀ a, Fintype (Jx a)] {T : ∀ a, Setting (X a) (W a) (Cm a) (Jx a)}
  [∀ a, SettingCodes (T a)]

/-! ## The order of the hybrids is computed -/

theorem ptime_max_entry {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] {f : ∀ a, ι a → ℕ} (hf : PTime e f) :
    PTime e fun a => Finset.univ.sup (f a) := by
  have := hf.listed
  obtain ⟨n, hn, eq⟩ := PDec.exists_ptime_nat (e := e) (b := fun a => ∑ i, f a i)
    (p := fun a n => (∀ i, f a i ≤ n) ∧ ∀ k < n, ∃ i, k < f a i) (PTime.pbound (by ptime)) (by ptime)
    fun a => ⟨Finset.univ.sup (f a), Finset.sup_le fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi,
      fun i => Finset.le_sup (Finset.mem_univ i), fun k lt => by
        by_contra none
        exact lt.not_ge (Finset.sup_le fun i _ => not_lt.1 fun h => none ⟨i, h⟩)⟩
  refine hn.congr fun a => le_antisymm (Finset.sup_le fun i _ => (eq a).2.1 i) (not_lt.1 fun lt => ?_)
  obtain ⟨i, h⟩ := (eq a).2.2 _ lt
  exact h.not_ge (Finset.le_sup (Finset.mem_univ i))

theorem UPrint.ranks {m : ∀ a, Quad.Print (T a) 0 1} [∀ a, PrintCodes (m a)] (hm : UPrint e m) :
    (PTime e fun a => cellRank (m a)) ∧ PTime e fun a => debtRank (m a) := by
  unpack_print hm
  have top := ptime_max_entry hm.rank
  refine ⟨?_, by unfold debtRank; ptime⟩
  exact PTime.congr (f := fun a (o : Quad.Cell (W a) (Cm a) (Jx a)) => o.elim 1 fun o => o.elim (fun _ => 1)
    fun g => 2 * (Finset.univ.sup (m a).rank - (m a).rank g.1) + 3) (by ptime)
    fun _ => funext fun | none => rfl | some (.inl _) => rfl | some (.inr _) => rfl

variable [HasInput α] [HasInput α'] {φ : α' → α}

/-! ## Changing the factors under the posts of a copy -/
section Copy
variable {P : ∀ a, Pairs (X a)} [∀ a, (P a).IsCoded] {σ : ∀ a, Copy (P a)} [∀ a o, Coded ((σ a).Post o)]
  {μ : ∀ a, (σ a).Maps 0 1}
omit [∀ a, DecidableEq (X a)]

theorem CopyHides.along (h : CopyHides e μ) (hφ : Extends e' e φ) : CopyHides e' fun a => μ (φ a) :=
  Secure.pull (e' := ext e' fun a => (P (φ a)).O) h (fun o => ⟨φ o.1, o.2⟩) (hφ.code.ext_map fun a => (P a).O)
    fun o => hφ.same o.1

/-- Let Ψ be any string that depends only on the keys of the live origins. Beside Ψ, the factors under the posts may be
changed at all the other origins. -/
theorem CopyHides.change [∀ a, Coded (σ a).Comp] [∀ a o, Coded ((μ a).Key o)] {β : α → Type} [∀ a, Coded (β a)]
    (h : CopyHides e μ) (d d' : ∀ a, (P a).Data) (live : ∀ a, (P a).O → Prop) (Ψ : ∀ a, (∀ o, (μ a).Key o) → β a)
    (valid : ∀ a, (P a).Valid (d a)) (valid' : ∀ a, (P a).Valid (d' a))
    (left : ∀ a i, live a ((P a).orgA i) → (d a).1 i = (d' a).1 i)
    (right : ∀ a j, live a ((P a).orgB j) → (d a).2 j = (d' a).2 j)
    (free : ∀ a k k', (∀ o, live a o → k o = k' o) → Ψ a k = Ψ a k')
    (hμ : UCopy e μ := by ptime) (hσ : UPosts e σ := by ptime) (hZ : Unif.Listed e fun a => X a → F2 := by ptime)
    (hO : Unif.Listed e fun a => (P a).O := by ptime) (hd : PTime e d := by ptime) (hd' : PTime e d' := by ptime)
    (hlive : PDec (ext e fun a => (P a).O) fun o => live o.1 o.2 := by ptime)
    (hΨ : PTime (ext e fun a => ∀ o, (μ a).Key o) fun k => Ψ k.1 k.2 := by ptime) :
    Secure e (fun a => law fun k : ∀ o, (μ a).Key o => (fun o => (μ a).post o (k o) (d a), Ψ a k))
      fun a => law fun k : ∀ o, (μ a).Key o => (fun o => (μ a).post o (k o) (d' a), Ψ a k) := by
  -- The keys that are not live are drawn a second time, after Ψ is fixed.
  have again (a) (d : (P a).Data) : (law fun k : ∀ o, (μ a).Key o => (fun o => (μ a).post o (k o) d, Ψ a k)) =
      law fun p : (∀ o, (μ a).Key o) × ∀ o, (μ a).Key o =>
        (fun o => (μ a).post o (if ¬live a o then p.2 o else p.1 o) d, Ψ a p.1) := by
    rw [← law_comp (law_piecewise fun o => ¬live a o)]
    exact law_congr fun p => Prod.ext rfl (free _ _ _ fun o h => ite_eq_right (not_not.2 h))
  -- Their posts look uniform, whatever the factors are.
  have hides (d : ∀ a, (P a).Data) (valid : ∀ a, (P a).Valid (d a)) (hd : PTime e d) :=
    h.post (e' := ext (ext e fun a => ∀ o, (μ a).Key o) fun k => (P k.1).O) hσ hZ (Extends.fst.trans .fst) (·.2)
      (fun o => d o.1.1) (fun _ => valid _) .var hd.weaken.weaken
  have each : Secure (ext (ext e fun a => ∀ o, (μ a).Key o) fun k => (P k.1).O)
      (fun o => law fun c => (μ o.1.1).post o.2 (if ¬live o.1.1 o.2 then c else o.1.2 o.2) (d o.1.1))
      fun o => law fun c => (μ o.1.1).post o.2 (if ¬live o.1.1 o.2 then c else o.1.2 o.2) (d' o.1.1) :=
    .of_sub (fun o => ¬live o.1.1 o.2) (((hides d valid hd).trans (hides d' valid' hd').symm).restrict.congr
      (fun o => by simp only [ite_eq_left o.2]) fun o => by simp only [ite_eq_left o.2])
      fun o h => law_congr fun _ => (μ _).post_congr _ _ (fun i eq => left _ i (eq ▸ not_not.1 h))
        fun j eq => right _ j (eq ▸ not_not.1 h)
  have all := each.family.map fun k y => (y, Ψ k.1 k.2)
  simp only [again]
  exact Secure.law_prod all

end Copy

/-! ## Replacing the masked values and the posts -/

/-- The four tools hide their tables. -/
structure PrintHides (e : α → Unif.Tree) (m : ∀ a, Quad.Print (T a) 0 1) : Prop where
  ν : OpenHides e fun a => (m a).ν
  μ : CopyHides e fun a => (m a).μ
  σ : ShareHides e fun a => (m a).σ
  χ : CopyHides e fun a => (m a).χ

variable {m : ∀ a, Quad.Print (T a) 0 1}

theorem PrintHides.along (h : PrintHides e m) (hφ : Extends e' e φ) : PrintHides e' fun a => m (φ a) where
  ν := Secure.pull (e' := ext e' fun a => Quad.Cell (W (φ a)) (Cm (φ a)) (Jx (φ a))) h.ν (fun o => ⟨φ o.1, o.2⟩)
    (hφ.code.ext_map fun a => Quad.Cell (W a) (Cm a) (Jx a)) fun o => hφ.same o.1
  μ := h.μ.along hφ
  σ := Secure.pull (e' := sub (ext e' fun a => ((T (φ a)).w.inputs.O → F2) × (T (φ a)).w.inputs.Data)
      fun p => (T (φ p.1)).w.inputs.Valid p.2.2) h.σ (fun p => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
    ((hφ.code.ext_map fun a => ((T a).w.inputs.O → F2) × (T a).w.inputs.Data).pull _ ptree_sub) fun p => hφ.same p.1.1
  χ := h.χ.along hφ

variable [∀ a, PrintCodes (m a)] {κ : ∀ a, Coef (X a) (W a) (Cm a) (Jx a)} {c : ∀ a, W a → F2}
  {val : ∀ a, Wire (W a) (Cm a) (Jx a) → Table (X a)} {out : ∀ a, Quad.Item (W a) (Cm a) → Table (X a)}

/-- For fixed tables ct of the items, the masked values and the posts of the cells and of the debts look uniform. This
is the step from H₃ to H₄ in the proof of Proposition 18.2. -/
theorem PrintHides.masked (h : PrintHides e m) (hm : UPrint e m) (good : ∀ a, (T a).Good)
    (runs : ∀ a, Runs (T a).w.item (m a).rank (κ a) (c a) (val a) (out a))
    (ct : ∀ a, Quad.Item (W a) (Cm a) → F2 × F2 → Table (X a)) (mem : ∀ a i b, ct a i b ∈ Bl ((T a).w.item i))
    (hκ : PTime e κ) (hval : PTime e val) (hct : PTime e ct) :
    Secure e (fun a => law fun k : (m a).Keys => (m a).masked (val a) (form ((m a).wireTable k.2) (κ a) (ct a)) k)
      fun a => law fun u : MaskedCoins (T a) =>
        (fun o => (((u.1 o).1 : Table (X a)), fun i => ((u.1 o).2 i : Table (X a))),
          fun d i => (u.2 d i : Table (X a))) := by
  unpack_print hm
  have cellWindows := hm.setting.opening.win
  have debtWindows := hm.setting.norm.win
  have := cellWindows.listed
  have := debtWindows.listed
  obtain ⟨F, hF, eq⟩ := exists_name (show PTime (ext e fun a => (m a).Keys)
    fun k => form ((m k.1).wireTable k.2.2) (κ k.1) (ct k.1) by ptime)
  -- Given the other keys, the opening hides the value of a cell, and the copy hides the factors of a debt.
  have cell := (Secure.pull (e' := ext (ext e fun a => (m a).Keys) fun k => Quad.Cell (W k.1) (Cm k.1) (Jx k.1)) h.ν
    fun o => ⟨o.1.1, o.2⟩).map (fun o y => (y.1 + Form.eval (val o.1.1) (F o.1 o.2), y.2))
    (by simp only [Form.eval_apply]; ptime)
  have debt := h.μ.post (e' := ext (ext e fun a => (m a).Keys) fun k => ((T k.1).w.debts.pairs (T k.1).opening).O)
    hm.setting.normPosts hm.setting.points (Extends.fst.trans .fst) (·.2) (fun d => (m d.1.1).debtData (F d.1) d.1.2.1)
    (fun d => eq ▸ Debts.valid_data _ _ ((runs _).known_mem ((m _).wireTable_mem (good _) _) (mem _) _ _) _) .var
    (by ptime)
  subst eq
  exact secure_two_families (fun a => cellRank (m a)) (fun a => debtRank (m a))
    (fun a k o x =>
      ((m a).ν.value o x + Form.eval (val a) (form ((m a).wireTable k.2) (κ a) (ct a) o), (m a).ν.post o x))
    (fun a k d x => (m a).μ.post d x ((m a).debtData (form ((m a).wireTable k.2) (κ a) (ct a)) k.1))
    (fun a o (u : Bl ((T a).w.cell o) × ∀ i, Bl ((T a).opening.win o i)) =>
      ((u.1 : Table (X a)), fun i => (u.2 i : Table (X a))))
    (fun a d (u : ∀ i, Bl ((T a).norm.win d i)) i => (u i : Table (X a)))
    (cell.congr (fun _ => rfl) fun ⟨⟨a, k⟩, o⟩ =>
      law_cell_add (good a) ((runs a).eval_form_mem ((m a).wireTable_mem (good a) k.2) (mem a) o))
    debt (fun a o k k' _ h => by rw [form_congr _ _ o h]) (fun a => debt_post_congr (m a) (κ a) (ct a))
    hm.ranks.1 hm.ranks.2 (by ptime) (by ptime) (by ptime) ((hm.pull _ ptree_ext).masked hval.weaken hF .var) (by ptime)

end NoAdvice

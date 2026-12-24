import NoAdvice.Tools.Masks

/-! # The tables of an opening

As for copies, the tables that Three XORs constructs inside its proofs are written as definitions. A cell starts as one
pad, which is a product up to a remainder, and this product is copied along every edge of a binary tree. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Classical

variable {X Cell Name Comp Kd Ta Nm : Type} [Fintype X] [DecidableEq X] [Fintype Comp] [Fintype Cell] [DecidableEq Cell]
  {m : ℕ} {T : PadTree X}

/-- The pad of a cell, as the product at the root of the tree. -/
def rootFactored (ρ : Renaming T Cell m Kd Ta Nm) (κ : Cell) (u : (ρ.root κ).Maps 0 1) :
    Factored (ρ.D κ) (ρ.win κ ⟨[], m.zero_le⟩) (ρ.root κ).free 0 1 := by
  refine {
    Key := u.Key
    pair k c := if c.1 = c.2 then ![u.p k c.1, u.q k c.1] else 0
    value k := u.z k ()
    rest := u.free
    value_mem k := u.z_mem k ()
    pair_mem k := fun (y, y') a => ?_
    rest_mem := u.free_mem
    identity k := ?_
    hides := indist_one }
  · dsimp only
    split_ifs with e
    · subst e
      fin_cases a
      · refine Bl.mono (u.p_mem k y) (Finset.union_subset_union_right (Finset.subset_sdiff.2
          ⟨Finset.inter_subset_left.trans Finset.inter_subset_left, Disjoint.mono_left Finset.inter_subset_right ?_⟩))
        exact Finset.disjoint_union_right.2
          ⟨((ρ.code false).disjoint_plus_minus _).symm, (ρ.code false).disjoint_minus_E ..⟩
      · exact Bl.mono (u.q_mem k y)
          (Finset.union_subset_union_right (Finset.inter_subset_inter_right Finset.inter_subset_left))
    · exact zero_mem _
  · simpa [Fintype.sum_prod_type, ite_apply, add_comm] using u.sum_z k

/-- A product v is copied along all the edges. -/
def renameOver {w : Cell → IndependentFactors.Word m → Comp → Fin 2 → Finset X} {σ : Copy (rounds w)} (μ : σ.Maps 0 1)
    (e : Comp ≃ σ.Comp) (hw : ∀ κ (st : Step m) c a, w κ st.child c a ⊆ σ.out (κ, st) (e c) a) (D : Cell → Finset X)
    {free : Cell → Keys.Sub X} (nm : Name → IndependentFactors.Word m) {B : Cell → Type}
    {value rest : ∀ κ, B κ → Table X} {v : ∀ κ, B κ → Comp → Fin 2 → Table X}
    (hv : ∀ κ b c a, v κ b c a ∈ Bl (w κ ⟨[], m.zero_le⟩ c a)) (hrest : ∀ κ b, rest κ b ∈ free κ)
    (eq : ∀ κ b, value κ b = (∑ c, v κ b c 0) * (∑ c, v κ b c 1) + rest κ b) :
    (σ.rename D free nm).Over value 0 1 := by
  let Key (κ) := ∀ st : Step m, μ.Key (κ, st)
  let pair (κ) (b : B κ) (k : Key κ) := μ.chain e κ (v κ b) k
  have pair_mem (κ b k) : ∀ x c a, pair κ b k x c a ∈ Bl (w κ x c a)
    | ⟨[], _⟩, c, a => hv κ b c a
    | ⟨β :: x, h⟩, c, a => Bl.mono (μ.out_mem _ _ _ a) (hw κ (⟨x, h⟩, β) c a)
  let data (κ b) (k : Key κ) : (rounds w).Data := Pairs.dataOn _ (·.1 = κ) fun o => pair κ b k o.2.parent
  have valid (κ b k) : (rounds w).Valid (data κ b k) := Pairs.valid_dataOn (by rintro o rfl; exact pair_mem _ _ _ _)
  let right (κ b) (k : Key κ) (st : Step m) := ∑ c, pair κ b k st.parent c 1
  have right_mem (κ b k st) : right κ b k st ∈ (rounds w).rightSpace (κ, st) :=
    Pairs.sum_mem_rightSpace fun c => pair_mem κ b k _ c 1
  let flat (po : (σ.rename D free nm).Posts) : σ.Posts := fun o i => po o.1 ⟨o.2, i⟩
  have hflat : TableAffine X flat :=
    ⟨.pi fun o => .pi fun i => .proj (Sigma.mk o.2 i) ∘ₗ .proj o.1, fun _ => (add_zero _).symm⟩
  refine {
    Key := Key
    post κ b k i := μ.post (κ, i.1) (k i.1) (data κ b k) i.2
    pair κ b k x := pair κ b k (nm x)
    rest κ b k x po := rest κ b + ∑ st ∈ line m (nm x), μ.rest (κ, st) (k st) (right κ b k st) (flat po)
    cof κ b k x l := ∑ st ∈ line m (nm x), μ.cof (κ, st) (k st) (right κ b k st) l
    post_mem κ b k i := μ.post_mem _ _ (valid κ b k) _
    pair_mem κ b k x := pair_mem κ b k _
    rest_mem κ b k x po hpo := Submodule.add_mem_sup (hrest κ b) (sum_mem fun st _ =>
      Submodule.mem_iSup_of_mem st (μ.rest_mem _ _ _ (right_mem κ b k st) _ fun o i => hpo o.1 ⟨o.2, i⟩))
    cof_mem κ b k x l := sum_mem fun st _ => Submodule.mem_iSup_of_mem st (μ.cof_mem _ _ _ (right_mem κ b k st) l)
    rest_posts κ b k x := (TableAffine.const _).add (.sum _ fun st _ => (μ.rest_posts ..).comp hflat)
    identity κ b k x po h := ?_
    hides _ _ := indist_one }
  · have total (l) : (σ.rename D free nm).total po l = σ.total (flat po) l := by
      refine .trans (Finset.sum_congr rfl fun κ _ => ?_) (Fintype.sum_prod_type _).symm
      simp only [Finset.sum_filter]
      exact Fintype.sum_sigma _
    have along (x : List Bool) (hx : x.length ≤ m) : value κ b =
        (∑ c, pair κ b k ⟨x, hx⟩ c 0) * (∑ c, pair κ b k ⟨x, hx⟩ c 1) + (rest κ b +
          ∑ st ∈ line m x, μ.rest (κ, st) (k st) (right κ b k st) (flat po)) +
          ∑ l, σ.total (flat po) l * ∑ st ∈ line m x, μ.cof (κ, st) (k st) (right κ b k st) l := by
      induction x with
      | nil => simpa [line_nil, pair, Copy.Maps.chain] using eq κ b
      | cons β x ih =>
        have step := μ.identity (κ, ⟨x, hx⟩, β) (k _) (data κ b k) (flat po) fun i => congrFun h ⟨_, i⟩
        rw [show (rounds w).left (data κ b k) (κ, ⟨x, hx⟩, β) = _ from Pairs.left_dataOn rfl,
          show (rounds w).right (data κ b k) (κ, ⟨x, hx⟩, β) = right κ b k (⟨x, hx⟩, β) from Pairs.right_dataOn rfl,
          ← e.sum_comp, ← e.sum_comp] at step
        simp only [sum_line_cons _ β x hx, mul_add, Finset.sum_add_distrib]
        rw [ih (Nat.le_of_lt hx), show (∑ c, pair κ b k ⟨x, _⟩ c 0) * (∑ c, pair κ b k ⟨x, _⟩ c 1) = _ from step]
        simp only [pair, Copy.Maps.chain]
        abel
    simp only [total]
    exact along (nm x).1 (nm x).2

/-- The key of a cell is the key of its pad, together with a key of the copy for every edge. -/
def openMaps [Fintype Kd] (ρ : Renaming T Cell m Kd Ta Nm) (nm : Name → IndependentFactors.Word m)
    (u : ∀ κ, (ρ.root κ).Maps 0 1) (μ : ρ.plan.copy.Maps 0 1) : (ρ.opening nm).Maps 0 1 :=
  let root (κ) := rootFactored ρ κ (u κ)
  let ν := renameOver μ (.refl _) (fun _ _ => pairWin_mono subset_rfl (Target.side_subset_marked _ _ _)) ρ.D nm
    (fun κ => (root κ).pair_mem) (fun κ => (root κ).rest_mem) fun κ => (root κ).identity
  { Key κ := (root κ).Key × ν.Key κ
    value κ k := (root κ).value k.1
    post κ k := ν.post κ k.1 k.2
    pair κ k := ν.pair κ k.1 k.2
    rest κ k := ν.rest κ k.1 k.2
    cof κ k := ν.cof κ k.1 k.2
    value_mem κ _ := (root κ).value_mem _
    post_mem κ _ := ν.post_mem κ _ _
    pair_mem κ _ := ν.pair_mem κ _ _
    rest_mem κ _ := ν.rest_mem κ _ _
    cof_mem κ _ := ν.cof_mem κ _ _
    rest_posts κ _ := ν.rest_posts κ _ _
    identity κ _ := ν.identity κ _ _
    hides _ := indist_one }

end NoAdvice

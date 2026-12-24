import Vrf.Vole.Proof.Quantum.LeanPathsTree
import Vrf.Vole.Proof.Hide.TreeLean
/-! # The hidden paths of correlated trees

The shown part y is the opening for the offset zero. The offset moves the first sibling of each tree, so the hidden seeds are
sums of entries of y. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Fintype Function Late
open Finset hiding pi
namespace LeanForm
variable (F : LeanForm)
abbrev Sibs := F.G.Pos → Bits F.Head
abbrev Pts := Pt (S := F.S) F.R F.X
variable {F}
def moved (δ : Bits F.Head) (y : F.Sibs) : F.Sibs := fun p => y p + if p.2 = 0 then δ else 0
/-- The hidden inner node p. -/
def spotAt (σ : F.z.Salt) (c : F.G.Chal) (y : F.Sibs) (p : F.G.Inner) : F.Pts :=
  .node σ ⟨p.1, p.2, F.G.path c p⟩ (above F.G y p.1 (p.2 + 1))
def nodesAt (σ : F.z.Salt) (c : F.G.Chal) (y : F.Sibs) : Ov (S := F.S) F.X F.R
  | .node σ' ⟨i, t, p⟩ s => if σ' = σ ∧ p = F.G.path c ⟨i, t⟩ ∧ s = above F.G y i (t + 1) then
      some ((leanHidden F.G 0 c y).2 ⟨i, t⟩) else none
  | _ => none
variable (F) in
def paths : Paths F.trees where
  Y := F.Sibs
  U := Unit
  shown _ := unif _
  rest := .pure ()
  short _ := True
  opening _ := unif F.Sibs
  base _ y _ i := y ⟨i, 0⟩
  shift δ c := Equiv.addRight (G := Fin F.G.τ → Bits F.Head) fun i => part c i 0 • δ
  opens δ _ := moved δ
  nodes σ c y _ := nodesAt σ c y
  seed _ y _ i := above F.G y i (F.G.n i + 1)

theorem above_moved (δ : Bits F.Head) (y : F.Sibs) (i) (k : ℕ) : δ + above F.G (moved δ y) i (k + 1) = above F.G y i (k + 1) := by
  simp only [above, moved, sum_add_distrib]
  rw [sum_eq_single_of_mem (f := fun x => if x = 0 then δ else 0) 0 (by simp) fun _ _ h => if_neg h, if_pos rfl,
    add_comm, add_assoc, bits_add_self, add_zero]
theorem hidden_moved (δ : Bits F.Head) (c) (y : F.Sibs) (p) : (leanHidden F.G δ c (moved δ y)).2 p = (leanHidden F.G 0 c y).2 p := by
  simp only [leanHidden, above_moved, zero_add]; simp [moved]
theorem top_moved (δ : Bits F.Head) (c) (y : F.Sibs) :
    (leanHidden F.G δ c (moved δ y)).1 = F.paths.shift δ c (F.paths.base c y ()) := funext fun i => by
  show y ⟨i, 0⟩ + (if (0 : Fin _) = 0 then δ else 0) + _ = y ⟨i, 0⟩ + _
  rw [if_pos rfl, add_smul, one_smul, add_assoc, add_comm δ, add_assoc, bits_add_self, add_zero]; rfl
theorem mean_above (i) (k : ℕ) (s) :
    mean (unif F.Sibs) (fun y => ind (s = above F.G y i (k + 1))) ≤ .ofReal (1 / 2 ^ card F.Head) := by
  refine (mean_hit ⟨i, 0⟩ fun y y' h e e' => ?_).trans_eq (by simp)
  have m : (0 : Fin (F.G.n i + 1)) ∈ univ.filter (·.val < k + 1) := by simp
  rw [e', above, above, ← add_sum_erase _ _ m, ← add_sum_erase _ _ m,
    sum_congr rfl fun t ht => (h ⟨i, t⟩ fun n => ne_of_mem_erase ht (eq_of_heq (Sigma.mk.inj n).2)).symm] at e
  exact (add_right_cancel e).symm
theorem nodesAt_spot (σ c) (y : F.Sibs) (p) : nodesAt σ c y (spotAt σ c y p) = some ((leanHidden F.G 0 c y).2 p) :=
  if_pos ⟨rfl, rfl, rfl⟩
theorem nodesAt_ne {σ c} {y : F.Sibs} {z} (h : nodesAt σ c y z ≠ none) : ∃ p, z = spotAt σ c y p := by
  cases z with
  | node σ' p s =>
    obtain ⟨i, t, p⟩ := p
    obtain ⟨rfl, rfl, rfl⟩ : σ' = σ ∧ p = F.G.path c ⟨i, t⟩ ∧ s = above F.G y i (t + 1) := by
      by_contra n; exact h (if_neg n)
    exact ⟨⟨i, t⟩, rfl⟩
  | _ => exact (h rfl).elim

theorem moved_law (δ : Bits F.Head) : (unif F.Sibs).map (moved δ) = unif F.Sibs :=
  unif_map_equiv (Equiv.addRight (G := F.Sibs) fun p => if p.2 = 0 then δ else 0)
theorem nodesAt_law (h : LeanOpens) [Fintype F.Pts] (σ c) :
    ((unif F.Sibs).bind fun y => (pi Pt.law).map fun g => ((fun i => y ⟨i, 0⟩ : Fin F.G.τ → Bits F.Head), fill (nodesAt σ c y) g)) =
      (unif (Fin F.G.τ → Bits F.Head)).bind fun a => (pi Pt.law).map (a, ·) := by
  refine law_swapPaths (S := F.S) (B := F.G.Inner → Bits F.Head) _ (fun y g p => g (spotAt σ c y p)) ?_ fun y g y' g' e o => ?_
  · rw [← card_prod]
    exact card_of_bijective (h F.G F.Head Unit Unit Unit Unit Unit (fun _ => Unit) 0 0 (fun _ _ _ _ _ => pure 0) 0 c).1
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have all : ∀ i (k : ℕ) (t : Fin (F.G.n i + 1)), t.val < k → y ⟨i, t⟩ = y' ⟨i, t⟩ := fun i k => by
    induction k with
    | zero => exact fun _ l => absurd l (Nat.not_lt_zero _)
    | succ k ih =>
      intro t l
      cases t using Fin.cases with
      | zero => exact congrFun e₁ i
      | succ t =>
        have a : above F.G y i (t + 1) = above F.G y' i (t + 1) :=
          sum_congr rfl fun r hr => ih r (by have := (mem_filter.1 hr).2; simp at l; omega)
        have s : spotAt σ c y ⟨i, t⟩ = spotAt σ c y' ⟨i, t⟩ := congrArg (Pt.node _ _) a
        have n : nodesAt σ c y' (spotAt σ c y ⟨i, t⟩) = some ((leanHidden F.G 0 c y').2 ⟨i, t⟩) := if_pos ⟨rfl, rfl, a⟩
        have := congrFun e₂ (spotAt σ c y ⟨i, t⟩)
        simp only [fill, nodesAt_spot, n, leanHidden, a] at this
        exact add_right_cancel this
  obtain rfl : y = y' := funext fun p => all p.1 _ p.2 (Nat.lt_succ_self _)
  refine ⟨rfl, funext fun z => ?_⟩
  by_cases n : nodesAt σ c y z = none
  · simpa [fill, n] using congrFun e₂ z
  · obtain ⟨p, rfl⟩ := nodesAt_ne n
    exact congrFun o p

/-- The hash of the inner nodes. -/
def hashT (σ : F.z.Salt) (i : Fin F.G.τ) (n : ℕ) (p : Idx n) (s : Bits F.Head) : Run (S := F.S) F.X F.R (Bits F.Head) :=
  if h : n < F.G.n i then at' (S := F.S) (X := F.X) (.node σ ⟨i, ⟨n, h⟩, p⟩ s) else pure 0
theorem within_hashT {I : F.Pts → Prop} {σ i n p s} (h : ∀ l, I (.node σ ⟨i, ⟨n, l⟩, p⟩ s)) : Within I (hashT σ i n p s) := by
  unfold hashT; split
  · exact within_call (h _)
  · exact within_pure _
theorem regrow_off (σ c) (o y : F.Sibs) : Within (fun z => z.isNode σ ∧ nodesAt σ c y z = none) (F.trees.regrow σ c o) :=
  .map _ (within_allD fun i => within_regrowTree (T := hashT σ i) _ _ _ fun _ _ _ _ e =>
    within_hashT fun _ => ⟨rfl, if_neg fun h => e h.2.1⟩)
theorem paths_opened (h : LeanOpens) (σ : F.z.Salt) (δ : Bits F.Head) (c : F.G.Chal) (y : F.Sibs) (g : Tab (S := F.S) F.X F.R)
    (e : ∀ z v, nodesAt σ c y z = some v → g z = v) :
    let a := F.paths.shift δ c (F.paths.base c y ()); let s' := val g (F.trees.grow σ a δ)
    val g (F.trees.reveal σ a δ c) = some (moved δ y) ∧
    (∃ s ∈ val g (F.trees.regrow σ c (moved δ y)), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
    ∀ i, s' i (part c i) = above F.G y i (F.G.n i + 1) ∧ ∑ j, s' i j = δ := by
  have := (h F.G F.Head F.Tail F.Pad F.Com _ _ _ F.dm F.ln hashT δ c).2 g σ (moved δ y) fun p => by
    rw [above_moved, hidden_moved, hashT, dif_pos p.2.2]; exact e _ _ (nodesAt_spot σ c y p)
  simp only [above_moved] at this
  rw [top_moved] at this
  exact this

theorem paths_ok (h : LeanOpens) [Fintype F.Pts] : F.paths.Ok (1 / 2 ^ card F.Head) where
  grow σ a δ := within_allD fun i => within_growTree (T := hashT σ i) _ _ (fun _ _ _ => within_hashT fun _ => rfl) _
  reveal σ a δ c := .map _ (within_allD fun i => within_revealTree (T := hashT σ i) _ _ (fun _ _ _ => within_hashT fun _ => rfl) _ _)
  regrow σ c o := (regrow_off σ c o o).mono fun _ => And.left
  own σ c y u z n := by
    by_contra e
    obtain ⟨p, rfl⟩ := nodesAt_ne e
    exact n rfl
  long _ n := (n trivial).elim
  opening δ _ := moved_law δ
  law σ c _ := (congrArg (unif F.Sibs).bind (funext fun _ => PMF.pure_bind ..)).trans (nodesAt_law h σ c)
  unread σ δ c y _ u g _ := (regrow_off σ c _ y).2 _ _ fun z hz => by simp only [fill, paths, hz.2, Option.getD_none]
  opened σ δ c y _ u g _ e := have := paths_opened h σ δ c y g e; ⟨this.1, this.2.1, fun i => (this.2.2 i).1, fun i _ => (this.2.2 i).2⟩
  before σ c z _ := by
    simp only [paths, mean_pure]
    cases z with
    | node σ' p s =>
      refine le_trans (mean_ind_mono _ fun y _ ⟨t, e⟩ => ?_) (mean_above p.1 p.2.1 s)
      by_contra n
      exact e (congrArg (Option.or · none) (if_neg fun h => n h.2.2))
    | leaf σ' i j s =>
      refine le_trans (mean_ind_mono _ fun y _ ⟨t, e⟩ => ?_) (mean_above i (F.G.n i) s)
      by_contra n
      exact e (if_neg fun h => n h.2.2)
    | _ => exact mean_le _ fun _ _ => (ind_neg fun ⟨_, e⟩ => e rfl).trans_le zero_le

theorem label_rows (σ c) (g : Tab (S := F.S) F.X F.R) (o : F.Sibs) (t fix k) (s) (hs : s ∈ val g (F.trees.regrow σ c o)) :
    label (S := F.S) (corrected (rows s t c) fix c) k =
      ∑ p, F.G.g k p • rowSum (hashT σ p.1.1) g _ (part c p.1.1) (fun r => o ⟨p.1.1, r⟩) p.1.2 := by
  obtain rfl : (fun i => val g (regrowTree (hashT σ i) _ (part c i) fun r => o ⟨i, r⟩)) = s := by
    have : val g (F.trees.regrow σ c o) = some fun i => val g (regrowTree (hashT σ i) _ (part c i) fun r => o ⟨i, r⟩) :=
      (val_map ..).trans (congrArg some (val_allD ..))
    exact Option.some.inj (this.symm.trans hs)
  funext a
  simp only [label, LinearMap.funLeft_apply, Finset.sum_apply, Pi.smul_apply]
  refine sum_congr rfl fun p _ => congrArg _ ?_
  simp only [corrected, dif_pos p.2, Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Pi.zero_apply, smul_zero, add_zero, rows,
    Prod.fst_sum, Finset.sum_apply, share, rowSum, id]
  rfl
theorem paths_labels (x : F.G.Exact) : F.paths.Labels (1 / 2 ^ card F.Head) := .inr fun σ δ c g k l _ => by
  have := mean_map (unif F.Sibs) (moved δ) fun o => ind (∃ s ∈ val g (F.trees.regrow σ c o), ∃ t fix,
    label (S := F.S) (corrected (rows s t c) fix c) k = l)
  refine this.ge.trans ?_
  rw [moved_law]
  obtain ⟨p, hp, top⟩ := exists_max_image (univ.filter (F.G.g k · ≠ 0)) (·.1.2.val) (by
    by_contra n; exact x.used k (funext fun p => by by_contra e; exact n ⟨p, by simpa using e⟩))
  have one : F.G.g k p = 1 := (two_cases _).resolve_left (mem_filter.1 hp).2
  refine (mean_hit p.1 fun y y' h ⟨s, hs, t, fix, e⟩ ⟨s', hs', t', fix', e'⟩ => ?_).trans_eq (by simp)
  let r (y : F.Sibs) (q : {p : F.G.Pos // F.G.lead p.1}) := rowSum (hashT σ q.1.1) g _ (part c q.1.1) (fun r => y ⟨q.1.1, r⟩) q.1.2
  have e : ∑ q, F.G.g k q • r y q = ∑ q, F.G.g k q • r y' q :=
    ((label_rows σ c g _ _ _ _ _ hs).symm.trans e).trans (e'.symm.trans (label_rows σ c g _ _ _ _ _ hs'))
  have step (q) (z : F.G.g k q ≠ 0) : r y q + y q.1 = r y' q + y' q.1 :=
    rowSum_eq (hashT σ q.1.1) g _ (part c q.1.1) _ _ q.1.2 fun t l => h _ fun e => by
      have h₁ := top q (by simpa using z)
      have h₂ : t.val = p.1.2.val := congrArg (fun x : F.G.Pos => x.2.val) e
      have h₃ : t.val < q.1.2.val := l
      omega
  have tail : ∑ q ∈ univ.erase p, F.G.g k q • r y q = ∑ q ∈ univ.erase p, F.G.g k q • r y' q := sum_congr rfl fun q hq => by
    by_cases z : F.G.g k q = 0
    · rw [z, zero_smul, zero_smul]
    · have := step q z
      rw [h _ fun e => ne_of_mem_erase hq (Subtype.ext e)] at this
      rw [add_right_cancel this]
  rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ _ (mem_univ p), one, one_smul, one_smul, tail] at e
  have := step p (mem_filter.1 hp).2
  rw [add_right_cancel e] at this
  exact add_left_cancel this

theorem told_ite {A B C : Prop} {α β : Type} {w x : α} {v : β} {_ : Decidable (A ∧ B ∧ C)} {_ : Decidable (A ∧ B)}
    {_ : ∀ a, Decidable (w = a)} (h : w = x ↔ C) : (if A ∧ B ∧ C then some v else none) =
      (if A ∧ B then some x else none).bind fun a => if w = a then some v else none := by
  by_cases A <;> by_cases B <;> simp [*]
theorem paths_after (u : F.co.Underived) (C K) (ε : ℝ) : F.paths.After K (F.tells C K) ε := by
  have own : ∀ m z, ¬ z.isTree m.σ → (F.tells C K).guess m z = none := fun m z h => by
    cases z with
    | node σ p s => exact if_neg fun e => h e.1
    | leaf σ i j s => exact if_neg fun e => h e.1
    | coins s σ δ => exact if_neg fun e => by have := e.2.2; revert u this; cases F.co <;> simp [Coins.Underived]
    | _ => rfl
  refine ⟨own, fun m w y _ o _ g z => mean_le _ fun _ _ => (ind_neg (not_not.2 (congrArg (Option.getD · _) ?_))).trans_le zero_le⟩
  have o : m.o = moved (w ∘ .inl) y := o
  have flip (s i k) : F.S.cut w = s + above F.G m.o i (k + 1) ↔ s = above F.G y i (k + 1) := by
    have (δ s a : Bits F.Head) : δ = s + a ↔ s = δ + a := by
      constructor <;> rintro rfl <;> rw [add_assoc, bits_add_self, add_zero]
    rw [o, ← above_moved (w ∘ .inl) y]; exact this ..
  have hm : (leanHidden F.G (w ∘ .inl) m.c m.o).2 = (leanHidden F.G 0 m.c y).2 := by rw [o]; exact funext (hidden_moved _ _ _)
  cases z with
  | node σ p s =>
    obtain ⟨i, t, p⟩ := p
    simp only [Paths.hid, Ov.or, paths, nodesAt, leafOv, told, tells, Option.or_none]
    rw [hm]; exact told_ite (flip ..)
  | leaf σ i j s =>
    simp only [Paths.hid, Ov.or, paths, nodesAt, leafOv, told, tells, Option.none_or]
    exact told_ite (flip ..)
  | _ => exact (congrArg (Option.bind · _) (own m _ id)).symm
end LeanForm
theorem leanPaths : LeanPaths := fun F _ x u =>
  ⟨F.paths, rfl, rfl, LeanForm.paths_ok leanOpens, LeanForm.paths_labels x, fun C K => LeanForm.paths_after u C K _⟩
end Vrf.Vole

import Vrf.Vole.Proof.Hide.TreeLean
import Vrf.Nizk.Proof.Basic
/-! # The veil of the correlated trees -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Function Gadget Vrf.Ahead
open scoped ENNReal
theorem law_of_U {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (z : Pt R X) : Pt.law z = U z.Ans := (U_eq _).symm
theorem U_map_eval {P Y : Type} [Finite P] [Finite Y] [Nonempty Y] (p : P) : (U (P → Y)).map (· p) = U Y :=
  ext_mean fun φ => by rw [mean_map]; exact U_eval p φ
namespace LeanForm
variable (F : LeanForm)
abbrev Z := Pt (S := F.S) F.R F.X
abbrev V : F.Z → Type := Pt.Ans
def node (σ : F.z.Salt) (i : Fin F.G.τ) (n : ℕ) (p : Idx n) (s : Bits F.Head) : Prog F.Z F.V (Bits F.Head) :=
  if h : n < F.G.n i then at' (X := F.X) (.node σ ⟨i, ⟨n, h⟩, p⟩ s) else pure 0
abbrev T : Trees F.S F.V F.z.Salt := leanTrees F.G F.node
theorem node_eq (σ i) (t : Fin (F.G.n i)) (p s) : F.node σ i t p s = call (R := F.V) (.node σ ⟨i, t, p⟩ s) := dif_pos t.2
def nodes (σ : F.z.Salt) (δ : Bits F.Head) (c : F.G.Chal) (o : F.G.Pos → Bits F.Head) : Tab F.V
  | .node σ' ⟨i, t, p⟩ s => if σ' = σ ∧ p = F.G.path c ⟨i, t⟩ ∧ s = δ + above F.G o i (t + 1) then
      some ((leanHidden F.G δ c o).2 ⟨i, t⟩) else none
  | _ => none
theorem nodes_ne_none {σ δ c o z} : F.nodes σ δ c o z ≠ none ↔
    ∃ p : F.G.Inner, z = .node σ ⟨p.1, p.2, F.G.path c p⟩ (δ + above F.G o p.1 (p.2 + 1)) := by
  refine ⟨fun h => ?_, by rintro ⟨p, rfl⟩; simp [nodes]⟩
  cases z with
  | node σ' p s =>
    obtain ⟨i, t, p⟩ := p
    simp only [nodes, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨i, t⟩, rfl⟩
  | _ => exact (h rfl).elim
/-- One answer for each level of each tree. -/
def levels (y : F.G.Inner → Bits F.Head) : (z : F.Z) → F.V z
  | .node _ ⟨i, t, _⟩ _ => y ⟨i, t⟩
  | _ => Classical.arbitrary _
def level : F.Z → Set F.G.Inner | .node _ ⟨i, t, _⟩ _ => {⟨i, t⟩} | _ => ∅
def isNode (z : F.Z) : Prop := ∃ σ p s, z = .node σ p s
theorem holds {σ δ c o} {g : (z : F.Z) → F.V z} (h : Extends g (F.nodes σ δ c o)) (p : F.G.Inner) :
    val g (F.node σ p.1 p.2 (F.G.path c p) (δ + above F.G o p.1 (p.2 + 1))) = (leanHidden F.G δ c o).2 p := by
  rw [node_eq]; exact h _ _ (by simp [nodes])
def reveal (σ : F.z.Salt) (a : Fin F.G.τ → Bits F.Head) (δ : Bits F.Head) (c : F.G.Chal) :
    Prog F.Z F.V (Option (F.G.Pos → Bits F.Head)) :=
  (fun o => some fun p => (o p.1).1 p.2) <$> allD fun i => revealTree (F.node σ i) (a i) δ (F.G.n i) (part c i)
theorem spots_reveal (σ a δ c) : Spots F.isNode F.level (F.reveal σ a δ c) Set.univ :=
  spots_map _ <| (spots_allD (fun i => spots_revealTree δ (a i) _ _
    (fun t : ℕ => {p : F.G.Inner | p.1 = i ∧ p.2.val = t}) (fun t s => by
      rw [node_eq]; exact spots_call ⟨_, _, _, rfl⟩ ⟨_, rfl⟩ (by rintro _ rfl; exact ⟨rfl, rfl⟩))
    fun t t' e => Set.disjoint_left.2 fun p h h' => e (h.2.symm.trans h'.2)) fun i j e => by
      simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun _ _ _ _ => Set.disjoint_left.2 fun p h h' => e (h.1.symm.trans h'.1)).mono (Set.subset_univ _)
theorem reveal_levels (σ δ c o) : let y := leanHidden F.G δ c o
    val (F.levels y.2) (F.reveal σ y.1 δ c) = some o ∧ noted (F.levels y.2) (F.reveal σ y.1 δ c) (fun _ => none) = F.nodes σ δ c o := by
  intro y
  have h (p : F.G.Inner) : val (F.levels y.2) (F.node σ p.1 p.2 (F.G.path c p) (δ + above F.G o p.1 (p.2 + 1))) = y.2 p := by
    rw [node_eq]; rfl
  refine ⟨((leanOpens _ _ F.Tail F.Pad F.Com _ _ _ F.dm F.ln F.node δ c).2 _ σ o h).1, funext fun z => ?_⟩
  have c' : called (F.levels y.2) (F.reveal σ y.1 δ c) z ↔ F.nodes σ δ c o z ≠ none := by
    simp only [reveal, called_map, called_allD, nodes_ne_none]
    refine (exists_congr fun i => (reveal_explained _ (F.node σ i) δ _ (part c i) (fun t => o ⟨i, t⟩) fun t => h ⟨i, t⟩).2 z).trans ?_
    simp only [node_eq, called_call]
    exact ⟨fun ⟨i, t, e⟩ => ⟨⟨i, t⟩, e⟩, fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩⟩
  rw [noted, c']
  split
  · next e => obtain ⟨p, rfl⟩ := F.nodes_ne_none.1 e; simp [nodes, levels, y]
  · next e => exact (not_not.1 e).symm
theorem law (σ δ c) : ((unif (Fin F.G.τ → Bits F.Head)).bind fun a =>
      (lawWith (ro Pt.law) (F.reveal σ a δ c) fun _ => none).map (a, ·)) =
    (unif (F.G.Pos → Bits F.Head)).bind fun o => (unif Unit).map fun _ => ((leanHidden F.G δ c o).1, some o, F.nodes σ δ c o) := by
  refine ext_mean fun φ => ?_
  have := fun a => (F.spots_reveal σ a δ c).law Pt.law F.levels (by rintro _ x y ⟨σ, ⟨i, t, p⟩, s, rfl⟩ h; exact h _ rfl)
    (by rintro _ ⟨σ, ⟨i, t, p⟩, s, rfl⟩; rw [law_of_U]; exact U_map_eval _) (T := fun _ => none) (fun _ _ _ _ => rfl) fun r => φ (a, r)
  simp only [mean_bind, mean_map, mean_const, this]
  rw [← U_eq, ← U_eq]
  refine Eq.trans (U_prod fun u : (Fin F.G.τ → Bits F.Head) × (F.G.Inner → Bits F.Head) => φ (u.1,
    val (F.levels u.2) (F.reveal σ u.1 δ c), noted (F.levels u.2) (F.reveal σ u.1 δ c) fun _ => none)).symm ?_
  rw [← U_equiv (Equiv.ofBijective _ (leanHidden_bijective F.G δ c))]
  refine congrArg _ (funext fun o => ?_)
  rw [Equiv.ofBijective_apply, (F.reveal_levels σ δ c o).1, (F.reveal_levels σ δ c o).2]
theorem only_node {A : F.Z → Prop} {σ i n p s} (h : ∀ e, A (.node σ ⟨i, ⟨n, e⟩, p⟩ s)) : Only A (F.node σ i n p s) :=
  only_dite (fun e => only_call (h e)) fun _ => trivial
theorem correct : F.T.Correct fun _ => True :=
  leanCorrect F.G F.Head F.Tail F.Pad F.Com F.dm F.ln _ _ _ F.node fun _ _ _ _ _ => by unfold node; split <;> [exact noDraw_call _; trivial]
def veil : Veil F.T (fun _ => True) fun _ => unif (F.G.Pos → Bits F.Head) where
  Rest := Unit
  top δ c o _ := (leanHidden F.G δ c o).1
  nodes σ δ c o _ := F.nodes σ δ c o
  seed δ _ o _ i := δ + above F.G o i (F.G.n i + 1)
  onPath c p := p.2.2 = F.G.path c ⟨p.1, p.2.1⟩
  nodes_at σ δ c o _ z h := by obtain ⟨p, rfl⟩ := F.nodes_ne_none.1 h; exact ⟨_, _, rfl, rfl⟩
  few σ δ c o _ := by
    refine (Set.encard_le_encard (t := Set.range fun p : F.G.Inner => (.node σ ⟨p.1, p.2, F.G.path c p⟩ (δ + above F.G o p.1 (p.2 + 1)) : F.Z))
      fun z h => (F.nodes_ne_none.1 h).imp fun _ => Eq.symm).trans ?_
    rw [← Set.image_univ]
    refine (Set.encard_image_le ..).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_le, Fintype.card_sigma]
    exact sum_le_sum fun i _ => by simpa using (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_succ one_lt_two)).le
  law σ δ c _ := F.law σ δ c
  long _ _ _ _ _ h := (h trivial).elim
  opens σ δ c _ g _ o _ h := (leanOpens _ _ F.Tail F.Pad F.Com _ _ _ F.dm F.ln F.node δ c).2 g σ o (F.holds h)
  regrows _ _ _ _ _ := Nizk.leaves_map_iff.2 (Nizk.leaves_mono (Hop.leaves_true _) fun _ _ => rfl)
  regrow_only σ c o := only_map _ <| only_allD fun i => only_regrowTree _ _ _ fun t p s e => F.only_node fun _ => ⟨_, _, rfl, e⟩
  grow_only σ a δ := only_allD fun i => only_growTree δ (fun _ _ _ => F.only_node fun _ => ⟨_, _, rfl⟩) _ _
  plain _ _ _ _ _ := ⟨F.correct.grow .., F.correct.reveal .., F.correct.regrow ..⟩
def path (σ : F.z.Salt) (o : F.G.Pos → Bits F.Head) (c : F.G.Chal) : F.Z → List (Bits F.Head)
  | .node σ' ⟨i, t, p⟩ s => if σ' = σ ∧ ∀ k, p k = part c i (k.castLE (Nat.succ_le_succ t.2.le)) then [s + above F.G o i (t + 1)] else []
  | .leaf σ' i j s => if σ' = σ ∧ j = part c i then [s + above F.G o i (F.G.n i + 1)] else []
  | _ => []
variable {St W K : Type} (U : Outer (S := F.S) F.R St W K) (x : St → W → Bits F.S.Wit) (a : St → F.R.Say)
def setup : Setup (S := F.S) F.R F.X :=
  ⟨F.T, .refl _, F.sa, F.co, fun _ => True, fun _ => unif (F.G.Pos → Bits F.Head), F.path, F.veil, St, W, K, U, x, a, F.t⟩
theorem setup_F : (F.setup U x a).F = F.faker := by
  refine congrArg (hashedFaker _ _ _ _) (funext fun σ => funext fun o => funext fun c => funext fun z => ?_)
  cases z <;> rfl
theorem setup_Γ : (F.setup U x a).Γ = F.system U := congrArg (F.ops.system · U F.co.once F.t) (F.setup_F U x a)
def setupAt (μ : Ending F.X) : Setup (S := F.S) F.R F.X μ :=
  ⟨F.T, .refl _, F.sa, F.co, fun _ => True, fun _ => unif (F.G.Pos → Bits F.Head), F.path, F.veil, St, W, K, U, x, a, F.t⟩
theorem setupAt_F (μ) : (F.setupAt U x a μ).F = F.fakerAt μ := by
  refine congrArg (μ.faker _ _) (funext fun σ => funext fun o => funext fun c => funext fun z => ?_)
  cases z <;> rfl
theorem setupAt_Γ (μ) : (F.setupAt U x a μ).Γ = F.systemAt μ U :=
  congrArg (μ.system (F.opsAt μ) · U F.co.once F.t) (F.setupAt_F U x a μ)
theorem guards : F.veil.Guards F.path 0 := fun σ w c o z => by
  refine ⟨?_, ?_, ?_⟩
  · unfold path; split <;> (try split) <;> simp
  · unfold path; split
    · split <;> simp_all
    · split <;> simp_all
    · simp
  · refine mean_le _ fun u _ => (ind_neg fun ⟨h, h'⟩ => h' ?_).le
    rcases h with h | ⟨i, rfl⟩
    · obtain ⟨p, rfl⟩ := (F.nodes_ne_none (σ := σ) (δ := w ∘ .inl) (c := c) (o := o) (z := z)).1 (show F.nodes σ (w ∘ .inl) c o z ≠ none from h)
      simp [path, Gadget.path, add_assoc, add_self2]; rfl
    · simp [path, veil, add_assoc, add_self2]; rfl
end LeanForm
end Vrf.Vole

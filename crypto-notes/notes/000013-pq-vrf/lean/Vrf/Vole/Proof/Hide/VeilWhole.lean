import Vrf.Vole.Proof.Hide.WholeLaw
/-! # The veil of the single tree -/
noncomputable section
namespace Vrf.Vole.Whole
open Classical Common Function Gadget Vrf.Ahead Tr
open scoped ENNReal
variable {F : Whole} (c : F.G.Chal)
theorem only_node {A : F.Z → Prop} {σ p s} (h : A (.node σ p s)) : Only A (F.node σ p s) := only_call h
theorem mem_opening {o} (h : o ∈ ((unif (Fin (size c) → F.Seed)).map List.ofFn).support) : o.length = size c := by
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; simp
theorem lit_off {p} (h : p ∈ F.tree.1.lit (hid c) ++ F.tree.2.lit (hid c)) : p ∉ (way c).map Prod.fst := fun m => by
  have : ((way c).map Prod.fst ++ (F.tree.1.lit (hid c) ++ F.tree.2.lit (hid c))).Nodup :=
    (List.Perm.nodup_iff (Multiset.coe_eq_coe.1 (by simp only [way, List.map_append, ← Multiset.coe_add]; ac_rfl))).1
      (((way_lit (hid c) _).append (way_lit (hid c) _)).nodup_iff.2 F.formed.2.2)
  exact (List.nodup_append.1 this).2.2 p m p h rfl
theorem hidden_at {σ o} {u : F.Rest} {z : F.Z} (h : (hidden σ c o u).2 z ≠ none) :
    ∃ p ∈ (way c).map Prod.fst, z = .node σ p (u.at (.inl p)) := by
  cases z with
  | node σ' p s =>
    simp only [hidden, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 h
    refine ⟨_, ?_, rfl⟩
    rw [way, List.map_append, ← explain_keys _ u.at _ o, ← explain_keys _ u.at F.tree.2, ← List.map_append]
    exact List.mem_map.2 ⟨_, by obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; rw [e]; simp, show (p, y).1 = p from rfl⟩
  | _ => exact (h rfl).elim
variable (F)
def veil : Veil F.T (size · ≤ F.cap) fun c => (unif (Fin (size c) → F.Seed)).map List.ofFn where
  Rest := F.Rest
  top _ c o u := (hidden (Classical.arbitrary _) c o u).1
  nodes σ _ c o u := (hidden σ c o u).2
  seed _ c _ u i := u (.inr ⟨i, part c i⟩)
  onPath c p := p ∈ (way c).map Prod.fst
  nodes_at σ δ c o u z h := by obtain ⟨p, m, rfl⟩ := hidden_at c h; exact ⟨_, _, rfl, m⟩
  few σ δ c o u := by
    refine (Set.encard_le_encard (t := (fun p => (.node σ p (u.at (.inl p)) : F.Z)) '' ((way c).map Prod.fst).toFinset)
      fun z h => by obtain ⟨p, m, rfl⟩ := hidden_at c h; exact ⟨p, by simpa using m, rfl⟩).trans ((Set.encard_image_le ..).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    have a := ((way_sub c).map Prod.fst).length_le
    have b := nodes_lt F.tree.1; have d := nodes_lt F.tree.2
    have e := F.formed.1.length_le_card
    simp only [kids, List.map_append, kids_keys, List.length_append, Fintype.card_sigma, Fintype.card_fun, ZMod.card,
      Fintype.card_fin] at a e
    exact (List.toFinset_card_le _).trans (show _ ≤ ∑ i, 2 ^ (F.G.n i + 1) by omega)
  law σ δ c h := by
    refine Eq.trans ?_ ((law c σ).trans (PMF.bind_map (unif (Fin (size c) → F.Seed)) List.ofFn fun o =>
      (unif F.Rest).map fun u => ((hidden σ c o u).1, some o, (hidden σ c o u).2)).symm)
    simp only [reveal_short c h]; rfl
  long σ δ c a g h := congrArg (val g) (if_pos (not_le.1 h))
  opens σ δ c u g h o m x := by
    obtain ⟨a, b, d⟩ := opens c h σ δ o u g (mem_opening c m) x
    exact ⟨a, b, fun i => ⟨d i, Subsingleton.elim _ _⟩⟩
  regrows σ c h (o : List F.Seed) m := by
    have e := mem_opening c m
    simp only [T, wholeTree]
    rw [if_neg (not_lt.2 (e.trans_le h))]
    refine leaves_bind' (regrows (hid c) F.tree.1 o (e ▸ Nat.le_add_right ..)) ?_
    rintro _ ⟨a, rfl⟩
    refine leaves_bind' (regrows (hid c) F.tree.2 _ (by simp [e, size])) ?_
    rintro _ ⟨b, rfl⟩
    exact congrArg Option.isSome (if_pos (by simp [e, size]))
  regrow_only σ c o := only_ite (fun _ => trivial) fun _ => only_bind (only_regrow _ _
    (fun p m s => only_node ⟨_, _, rfl, lit_off c (List.mem_append_left _ m)⟩) _) fun y => by
      split
      · refine only_bind (only_regrow _ _ (fun p m s => only_node ⟨_, _, rfl, lit_off c (List.mem_append_right _ m)⟩) _) fun y => ?_
        split <;> trivial
      · trivial
  grow_only σ a δ := only_bind (only_grow _ (fun _ _ _ => only_node ⟨_, _, rfl⟩) _) fun _ =>
    only_bind (only_grow _ (fun _ _ _ => only_node ⟨_, _, rfl⟩) _) fun _ => trivial
  plain _ _ _ _ _ := ⟨correct.grow .., correct.reveal .., correct.regrow ..⟩
variable {St W K : Type} (U : Outer (S := F.S) F.R St W K) (x : St → W → Bits F.S.Wit) (a : St → F.R.Say)
def setup : Setup (S := F.S) F.R F.X := ⟨F.T, .refl _, F.sa, F.co, (size · ≤ F.cap),
  fun c => (unif (Fin (size c) → F.Seed)).map List.ofFn, fun _ _ _ _ => [], F.veil, St, W, K, U, x, a, F.t⟩
theorem setup_F : (F.setup U x a).F = F.faker := rfl
theorem setup_Γ : (F.setup U x a).Γ = F.system U := rfl
def setupAt (μ : Ending F.X) : Setup (S := F.S) F.R F.X μ := ⟨F.T, .refl _, F.sa, F.co, (size · ≤ F.cap),
  fun c => (unif (Fin (size c) → F.Seed)).map List.ofFn, fun _ _ _ _ => [], F.veil, St, W, K, U, x, a, F.t⟩
theorem inTree_seed {σ w c o u z} (h : F.veil.inTree σ w c o u z) :
    (∃ p, p ∈ F.tree.1.nodes ++ F.tree.2.nodes ∧ z = .node σ p (Rest.at u (.inl p))) ∨ ∃ i j, z = .leaf σ i j (Rest.at u (.inr ⟨i, j⟩)) := by
  rcases h with h | ⟨i, rfl⟩
  · obtain ⟨p, s, rfl, m⟩ := F.veil.nodes_at _ _ _ _ _ _ h
    refine .inl ⟨p, by simpa [kids, kids_keys] using ((way_sub c).map Prod.fst).subset m, ?_⟩
    by_contra e
    exact h (if_neg fun e' => e (by rw [e'.2]))
  · exact .inr ⟨_, _, rfl⟩
/-- Each point names one address, and one seed there. -/
theorem seed_share (σ z) : mean (Ahead.U F.Rest) (fun u => ind ((∃ p, p ∈ F.tree.1.nodes ++ F.tree.2.nodes ∧
    z = (.node σ p (u.at (.inl p)) : F.Z)) ∨ ∃ i j, z = .leaf σ i j (u.at (.inr ⟨i, j⟩)))) ≤ (Fintype.card F.Seed : ℝ≥0∞)⁻¹ := by
  have one (i : F.I) (s) : mean (Ahead.U F.Rest) (fun u => ind (u i = s)) = (Fintype.card F.Seed : ℝ≥0∞)⁻¹ := by
    rw [U_eval i fun y => ind (y = s), mean_ind_eq, U_apply, Nat.card_eq_fintype_card]
  cases z with
  | node σ' p s =>
    by_cases m : p ∈ F.tree.1.nodes ++ F.tree.2.nodes
    · refine (mean_ind_mono _ fun u _ h => ?_).trans (one (.inl ⟨p, m⟩) s).le
      obtain ⟨q, -, h⟩ | ⟨_, _, h⟩ := h <;> cases h
      exact (at_emb u (.inl ⟨_, m⟩)).symm
    · refine (mean_le _ fun u _ => (ind_neg ?_).le).trans zero_le
      rintro (⟨q, m', h⟩ | ⟨_, _, h⟩) <;> cases h
      exact m m'
  | leaf σ' i j s =>
    refine (mean_ind_mono _ fun u _ h => ?_).trans (one (.inr ⟨i, j⟩) s).le
    obtain ⟨q, -, h⟩ | ⟨_, _, h⟩ := h <;> cases h
    rfl
  | _ => exact (mean_le _ fun u _ => (ind_neg (by rintro (⟨q, m', h⟩ | ⟨_, _, h⟩) <;> cases h)).le).trans zero_le
theorem guards : F.veil.Guards (fun _ _ _ _ => []) (Fintype.card F.Seed : ℝ≥0∞)⁻¹ := fun σ w c o z =>
  ⟨by simp, by simp, by
    rw [← U_eq]; exact (mean_ind_mono _ fun u _ h => F.inTree_seed (And.left h)).trans (F.seed_share σ z)⟩
end Vrf.Vole.Whole
theorem Vrf.Vole.wholeOpens : Vrf.Vole.WholeOpens := fun F σ c δ =>
  ⟨fun h a g => F.veil.long σ δ c a g (not_le.2 h), fun h => ⟨(F.veil.law σ δ c h).trans (PMF.bind_map ..),
    fun o u g e x => Whole.opens c h σ δ o u g e x⟩⟩

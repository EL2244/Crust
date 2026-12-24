import Vrf.Vole.Count.Statement
import Vrf.Vole.Count.Proof.Tree
/-! # From openings to points -/
noncomputable section
namespace Vrf.Vole.Count
open Classical Common Gadget Shape Qrom Finset
variable {Z : Type} {V : Z → Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} (O : Ops R Z V) (g : Table V) (σ : O.Salt)

/-- The rows read the leaves that are not hidden alone. -/
theorem rows_congr {s s' : S.Leaves S.Seed} {t t' : S.Tapes} {c : S.Chal}
    (h : ∀ i j, j ≠ part c i → s i j = s' i j ∧ t i j = t' i j) : rows s t c = rows s' t' c := by
  funext p
  refine sum_congr rfl fun j hj => ?_
  have := h p.1 j fun e => (mem_filter.1 hj).2 (by rw [e]; rfl)
  simp only [share, this.1, this.2]
theorem tagsOf_congr (F) {c : S.Chal} {s s' : S.Leaves S.Seed} (h : ∀ i j, j ≠ part c i → s i j = s' i j) :
    tagsOf O g σ F c s = tagsOf O g σ F c s' := by
  unfold tagsOf
  rw [rows_congr fun i j k => ⟨h i j k, by rw [h i j k]⟩]
/-- What the verifier recovers: the opened seeds give the commitments of F, and the tags follow from them. -/
theorem recover_some {π : Proof O} {F q} (h : val g (O.recover σ π) = some (F, q)) :
    ∃ s, val g (O.T.regrow σ π.later.c π.opening) = some s ∧
      (∀ i j, j ≠ part π.later.c i → com O g σ i j (s i j) = F.1 i j) ∧ q = tagsOf O g σ F π.later.c s := by
  simp only [Ops.recover, val_bind] at h
  rcases e : val g (O.T.regrow σ π.later.c π.opening) with _ | s
  · simp [e] at h
  · simp only [e, val_bind, val_allD, val_all, val_pure, val_ite, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨s, rfl, fun i j k => by simp [com, k], ?_⟩
    unfold tagsOf
    rw [rows_congr (s' := s) (t' := fun i j => val g (O.leaf σ i j (s i j))) fun i j k => ⟨rfl, by simp [k]⟩]
theorem recover_eq {π : Proof O} {s c} (e : val g (O.T.regrow σ π.later.c π.opening) = some s)
    (h : ∀ i, π.hidden i = c i (part π.later.c i)) (h' : ∀ i j, j ≠ part π.later.c i → com O g σ i j (s i j) = c i j) :
    val g (O.recover σ π) = some ((c, π.fix, π.garbled), tagsOf O g σ (c, π.fix, π.garbled) π.later.c s) := by
  obtain ⟨⟨F, q⟩, k⟩ : ∃ y, val g (O.recover σ π) = some y := by simp [Ops.recover, e]
  obtain ⟨s', e', -, rfl⟩ := recover_some O g σ k
  obtain rfl : s = s' := Option.some.inj (e.symm.trans e')
  have : F = (c, π.fix, π.garbled) := by
    simp only [Ops.recover, e, val_bind, val_map, val_allD, val_all, val_pure, val_ite, Option.some.injEq, Prod.mk.injEq] at k
    rw [← k.1]; congr 1; funext i j
    split_ifs with u
    exacts [u ▸ h i, h' i j u]
  rw [k, this]
theorem onePoint : OnePoint := by
  intro Z V S R O g σ π F q h
  obtain ⟨s, e, hc, rfl⟩ := recover_some O g σ h
  refine or_iff_not_imp_left.2 fun amb => tagsOf_congr O g σ F fun i j k => ?_
  have ex : ∃ s, com O g σ i j s = F.1 i j := ⟨_, hc i j k⟩
  rw [chosen, dif_pos ex]
  exact by_contra fun ne => amb ⟨s, e, i, j, k, _, Ne.symm ne, ex.choose_spec.trans (hc i j k).symm⟩
section LeanForm
variable {G : Gadget} {Head Tail Pad Com : Type} [Fintype Head] [Fintype Tail] [Fintype Pad] [Fintype Com] [Inhabited Com] {dm ln : ℕ}
theorem regrow_lean {Salt : Type} {t : Trees (G.lean Head Tail Pad Com dm ln) V Salt} {T} (e : t = leanTrees G T) {σ c o s}
    (h : val g (t.regrow σ c o) = some s) : ∃ sib : (i : Fin G.τ) → Fin (G.n i + 1) → Bits Head,
      s = fun i => regrown (fun n p s => val g (T σ i n p s)) (part c i) (sib i) := by
  subst e
  simp only [leanTrees, val_map, val_allD, val_regrowTree, Option.some.injEq] at h
  exact ⟨_, h.symm⟩
/-- Each point comes from one valid opening of each tree. -/
theorem pointSet_le {R} (O : Ops (S := G.lean Head Tail Pad Com dm ln) R Z V) {T} (hT : O.T = leanTrees G T) (σ F) :
    (pointSet O g σ F).ncard ≤ ∏ i, (openings (fun n p s => val g (T σ i n p s)) (com O g σ i) (F.1 i)).ncard := by
  let f (o : (i : Fin G.τ) → Idx (G.n i) × (Fin (G.n i + 1) → Bits Head)) :=
    let c : G.Chal := fun p => (o p.1.1).1 p.1.2
    (c, tagsOf O g σ F c fun i => regrown (fun n p s => val g (T σ i n p s)) (o i).1 (o i).2)
  have sub : pointSet O g σ F ⊆ f '' Set.pi Set.univ fun i =>
      openings (fun n p s => val g (T σ i n p s)) (com O g σ i) (F.1 i) := by
    rintro ⟨c, q⟩ ⟨π, rfl, h⟩
    obtain ⟨s, e, hc, rfl⟩ := recover_some O g σ h
    obtain ⟨sib, rfl⟩ := regrow_lean g hT e
    have e : (fun p => part π.later.c p.1.1 p.1.2 : G.Chal) = π.later.c := funext fun p => dif_pos p.2
    exact ⟨fun i => (part π.later.c i, sib i), fun i _ => hc i, by simp only [f, e]⟩
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (Set.toFinite _)).trans (le_of_eq ?_))
  rw [Set.ncard, Set.encard_pi_eq_prod_encard, ← prod_congr rfl fun i _ => (Set.toFinite _).cast_ncard_eq, ← Nat.cast_prod,
    ENat.toNat_natCast]
end LeanForm
theorem points_le : Points := by
  intro Z V G Head Tail Pad Com _ _ _ _ _ dm ln R O T hT g σ F x N light amb
  refine (Nat.cast_le.2 (pointSet_le g O hT σ F)).trans ?_
  rw [Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => openings_le _ _ _ _ _ _ _ (light i) (amb i)
theorem fewPoints : FewPoints := by
  intro G Head Tail Pad Com _ _ _ _ _ dm ln z R C sa co g σ F x k t h
  have e (i) : (fun n p s => val g (if h : n < G.n i then at' (X := leanSpace G Head Tail Pad Com dm ln z)
      (.node σ ⟨i, ⟨n, h⟩, p⟩ s) else pure 0)) = nodes g σ i := by
    funext n p s; unfold nodes; split_ifs <;> rfl
  refine points_le _ _ G Head Tail Pad Com dm ln R (leanOps G z C sa co) _ rfl g σ F x (fun i k => ?_) fun i k => ?_
  · exact h (.inl ⟨i, .inl (e i ▸ k)⟩)
  · exact h (.inr ⟨i, e i ▸ k⟩)
end Vrf.Vole.Count

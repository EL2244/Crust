import Vrf.Ring.Quantum.Proof.Hide.Points
/-! # The prover and the simulator read a chain of fresh prefixes -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Gadget Shape Setup
open scoped ENNReal
variable {S : Setup} {ℓ : S.Lanes} {X M : Type} {g g' : Pts S X M} {σ : S.z.Salt} {s : Req S X M}
attribute [local implicit_reducible] Vole.hashed hashedFaker wholeOps wholeFaker wholeTree Vole.digests Vole.plain Setup.digests kinds
theorem grow_in (σ a δ) : Within (Pt.isNode σ) ((O S X M).T.grow σ a δ) :=
  (Tr.within_grow _ _ fun _ _ _ => by exact within_call rfl).bind fun _ =>
    (Tr.within_grow _ _ fun _ _ _ => by exact within_call rfl).bind fun _ => within_pure _
theorem reveal_in (σ a δ c) : Within (Pt.isNode σ) ((O S X M).T.reveal σ a δ c) :=
  within_ite (fun _ => within_pure _) fun _ => (Tr.within_reveal _ (fun _ _ => by exact within_call rfl) ..).bind fun _ =>
    (Tr.within_reveal _ (fun _ _ => by exact within_call rfl) ..).bind fun _ => within_pure _
theorem regrow_in (σ c o) : Within (Pt.isNode σ) ((O S X M).T.regrow σ c o) :=
  (Whole.regrow_off (F := S.whole X M) σ c o o fun _ => default).mono fun _ => And.left
theorem commit_congr (hm : ∀ z, z.isTree σ ∨ z.isLabel σ → g z = g' z) (w k) :
    val g ((O S X M).commit w σ k) = val g' ((O S X M).commit w σ k) := by
  have e1 := (grow_in σ k.1 (w ∘ .inl)).2 g' g fun z h => (hm z (.inl (Kit.node_tree h))).symm
  have e2 : ∀ i j s, val g ((O S X M).leaf σ i j s) = val g' ((O S X M).leaf σ i j s) := fun i j s => hm (.leaf σ i j s) (.inl rfl)
  have e3 : ∀ t k l, val g ((O S X M).hash σ t k l) = val g' ((O S X M).hash σ t k l) := fun t k l => hm (.label σ _ k l) (.inr rfl)
  simp only [Ops.commit, val_bind, val_pure, val_allD, val_all, e1, ← e2, ← e3]
theorem prover_own : (prover (S := S) (X := X) (M := M)).Own := fun s x σ g g' h => by
  simp only [prover, commit_congr h, and_self]
theorem seeds_congr (h : ∀ z, z.isNode σ → g z = g' z) (c o) : seeds g σ c o = seeds g' σ c o := by
  rw [seeds, seeds, (regrow_in ..).2 g g' h]
/-- What the simulator sees before its first digest. -/
theorem seen_congr {x} (hn : ∀ z, z.isNode σ → g z = g' z) (hl : ∀ i j, j ≠ part (chal X M x.2.1) i →
      let a := seeds g σ (chal X M x.2.1) x.2.2.1 i j; g (.leaf σ i j a) = g' (.leaf σ i j a))
    (hz : let v := seen s x σ g; ∀ k, let z := Pt.label σ ((S.whole X M).X.tag fun i j => (v.t i j).1) k (v.lab k); g z = g' z) :
    let v := seen s x σ g; let v' := seen s x σ g'; v.t = v'.t ∧ v.lab = v'.lab ∧ v.z = v'.z ∧ v.q = v'.q := by
  obtain ⟨_, _, _, a⟩ := Ops.looks (O := O S X M) g s.msg σ (chal X M x.2.1) (seeds g σ (chal X M x.2.1) x.2.2.1) x.2.2.2.1
  obtain ⟨_, _, _, b⟩ := Ops.looks (O := O S X M) g' s.msg σ (chal X M x.2.1) (seeds g σ (chal X M x.2.1) x.2.2.1) x.2.2.2.1
  unfold seen at *
  rw [← seeds_congr hn]
  generalize val g ((O S X M).look ..) = v at *
  generalize val g' ((O S X M).look ..) = v' at *
  have et : v.t = v'.t := by
    rw [a.t, b.t]; funext i j
    split
    · rfl
    · exact hl i j ‹_›
  have el : v.lab = v'.lab := by rw [a.lab, b.lab, et]
  have ez : v.z = v'.z := by rw [a.z, b.z, ← et, ← el]; exact funext hz
  exact ⟨et, el, ez, by rw [a.q, b.q, et, ez]⟩
theorem seen_tree {x} (h : ∀ z, z.isTree σ ∨ z.isLabel σ → g z = g' z) :
    let v := seen s x σ g; let v' := seen s x σ g'; v.t = v'.t ∧ v.lab = v'.lab ∧ v.z = v'.z ∧ v.q = v'.q :=
  seen_congr (fun z n => h z (.inl (Kit.node_tree n))) (fun _ _ _ => h _ (.inl rfl)) fun _ => h _ (.inr rfl)
theorem faker_own : (faker (S := S) (X := X) (M := M)).Own := fun s x σ g g' h => by
  simp only [faker, (seen_tree h).1, (seen_tree h).2.2.2, and_self]
theorem seen_ext {v v' : (O S X M).Seen} (a : v.t = v'.t) (b : v.lab = v'.lab) (c : v.z = v'.z) (d : v.q = v'.q) (e : v.M = v'.M)
    (f : v.l = v'.l) (i : v.χ = v'.χ) (j : v.h = v'.h) (k : v.later = v'.later) : v = v' := by
  cases v; cases v'; cases a; cases b; cases c; cases d; cases e; cases f; cases i; cases j; cases k; rfl
section
variable (hb : S.z.binds = false)
include hb
theorem val_first (g : Pts S X M) (s σ f) : val g ((O S X M).C.first s σ f ()) = g (.first none σ f ()) :=
  congrArg (fun a => g (.first a σ f ())) (if_neg (by simp [hb]))
theorem looks (s : Req S X M) (x g) : let σ := faker.σ s x g; let c := chal X M x.2.1
    Ops.Looks (O := O S X M) g s.msg σ c (seeds g σ c x.2.2.1) x.2.2.2.1 (seen s x σ g) (faker.h₁ s x g) () (faker.h₂ s x g) := by
  intro σ c
  obtain ⟨h₁, _, h₂, a⟩ := Ops.looks (O := O S X M) g s.msg σ c (seeds g σ c x.2.2.1) x.2.2.2.1
  obtain rfl : h₁ = faker.h₁ s x g := a.first.trans (val_first hb ..)
  obtain rfl : h₂ = faker.h₂ s x g := (congrArg Prod.fst a.rounds).trans
    (congrArg (fun A => g (.second _ _ (Rel.beta (S := Sh S X M) _ _ _ A _ _ _) ())) (congrArg Prod.fst a.one))
  exact a
theorem seen_l (s : Req S X M) (x g) : (seen s x (faker.σ s x g) g).l = [((), ())] := congrArg Prod.snd (looks hb s x g).rounds
theorem seen_h (s : Req S X M) (x g) : (seen s x (faker.σ s x g) g).h = faker.h₃ s x g := by
  have a := looks hb s x g
  refine a.h.trans ?_
  rw [seen_l hb, a.chi]; rfl
/-- All that it sees, from the digests and the challenges. -/
theorem seen_eq {x} (e : faker.ys s x g = faker.ys s x g') (h : let σ := faker.σ s x g; let v := seen s x σ g; let v' := seen s x σ g'
      v.t = v'.t ∧ v.lab = v'.lab ∧ v.z = v'.z ∧ v.q = v'.q) (h1 : g (.one (faker.h₁ s x g)) = g' (.one (faker.h₁ s x g)))
    (h2 : g (.chi (faker.h₂ s x g)) = g' (.chi (faker.h₂ s x g))) : seen s x (faker.σ s x g) g = seen s x (faker.σ s x g') g' := by
  have a := looks hb s x g
  have b := looks hb s x g'
  have el := (seen_l hb s x g).trans (seen_l hb s x g').symm
  have eh := (seen_h hb s x g).trans ((congrFun e 4).trans (seen_h hb s x g').symm)
  have e1 : faker.σ s x g = faker.σ s x g' := congrFun e 1
  have e2 : faker.h₁ s x g = faker.h₁ s x g' := congrFun e 2
  have e3 : faker.h₂ s x g = faker.h₂ s x g' := congrFun e 3
  have h1 : val g ((O S X M).C.one (faker.h₁ s x g)) = val g' ((O S X M).C.one (faker.h₁ s x g')) := e2 ▸ h1
  have h2 : val g ((O S X M).C.chi (faker.h₂ s x g)) = val g' ((O S X M).C.chi (faker.h₂ s x g')) := e3 ▸ h2
  have eM := congrArg Prod.fst (a.one.trans (h1.trans b.one.symm))
  have ec := a.chi.trans (h2.trans b.chi.symm)
  have el' := a.later.trans b.later.symm
  dsimp only at h
  rw [show seen s x (faker.σ s x g) g' = seen s x (faker.σ s x g') g' by rw [e1]] at h
  exact seen_ext h.1 h.2.1 h.2.2.1 h.2.2.2 eM el ec eh el'
theorem page_congr {x} (h : faker.Same s x g 7 g') : page s x g = page s x g' := by
  have := seen_eq hb (h.ys faker_own le_rfl) (seen_tree (h.tree (by omega))) (h (.one _) ⟨rfl, by omega⟩) (h (.chi _) ⟨rfl, by omega⟩)
  simp only [page, pageAt, ← this]
  simp only [← h.σ (by omega)]
theorem draft_val (s : Req S X M) (x : Coins S X M) (g) : let σ := prover.σ s x g; let a := val g ((O S X M).commit s.str σ x.2)
    val g ((O S X M).draft s.msg s.str x.1 σ x.2) = (prover.h₃ s x g, fun y => ⟨x.1, a.1.2.1, a.1.2.2, y.2.2, fun i => a.1.1 i (part y.2.1 i),
      (), (prover.snd s x σ g (g (.one (prover.h₁ s x g))).1).1, (), fun _ => (), (prover.thd s x σ g (g (.chi (prover.h₂ s x g)))).1,
      y.2.1, y.1⟩) := by
  simp only [Ops.draft, Chain.talk, val_bind, val_pure, Req.msg, val_first hb]; rfl
omit hb in
theorem val_last (g : Pts S X M) (h i) : val g ((O S X M).C.last h i) =
    if (g (.grind h i)).val < S.z.num then some (g (.delta h i)) else none := by
  show val g (lastCall h i) = _
  simp only [lastCall, at', val_bind, val_call]
  exact (val_ite ..).trans rfl
omit hb in
theorem search_same {T : Shape} {R : Rel T.K T.Wit T.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) {g g' : (z : Z) → V z} {h reveal}
    (h1 : ∀ i, val g (O.C.last h i) = val g' (O.C.last h i)) (h2 : ∀ c, val g (reveal c) = val g' (reveal c)) (l) :
    val g (O.search h reveal l) = val g' (O.search h reveal l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Ops.search, val_bind, ← h1]
    split
    · next c _ =>
      by_cases e : c = 0
      · simp only [if_pos e, ih]
      · simp only [if_neg e, val_bind, ← h2]
        split
        exacts [rfl, ih]
    · exact ih
theorem proved_congr {x} (h : prover.Same s x g 8 g') : proved s x g = proved s x g' := by
  have e3 := h.h₃ prover_own (by omega)
  have a (i) : g (.grind (prover.h₃ s x g) i) = g' (.grind (prover.h₃ s x g) i) := h _ ⟨rfl, le_rfl⟩
  have b (i) : g (.delta (prover.h₃ s x g) i) = g' (.delta (prover.h₃ s x g) i) := h _ ⟨rfl, le_rfl⟩
  have d : val g ((O S X M).draft s.msg s.str x.1 (prover.σ s x g) x.2) = val g' ((O S X M).draft s.msg s.str x.1 (prover.σ s x g') x.2) := by
    simp only [draft_val hb, ← h.snd prover_own (by omega), ← h.thd prover_own (by omega), ← e3]
    simp only [← h.σ (by omega), ← commit_congr (h.tree (by omega))]
  have l : (val g ((O S X M).draft s.msg s.str x.1 (prover.σ s x g) x.2)).1 = prover.h₃ s x g := congrArg Prod.fst (draft_val hb ..)
  unfold proved
  dsimp only
  generalize val g' ((O S X M).draft ..) = v' at *
  generalize val g ((O S X M).draft ..) = v at *
  subst d
  obtain ⟨v, f⟩ := v
  subst l
  rw [← h.σ (by omega), search_same (O S X M) (g := g) (g' := g') (fun i => by rw [val_last, val_last, a, b])
    fun c => (reveal_in ..).2 g g' fun z n => h.tree (by omega) z (.inl (Kit.node_tree n))]
  simp only [a]
omit hb
theorem sets_ne {m : S.Page X M} {b : S.Hash ℓ X M} (h : m.sets b ≠ none) : kind b = some ⟨4, m.v.h⟩ := by
  unfold Page.sets at h
  split at h
  · exact congrArg (fun y => (some ⟨4, y⟩ : Option (Σ i, Pre S i))) (by_contra fun n => h (if_neg n))
  · exact (h rfl).elim
theorem guess_ne {m : S.Page X M} {b : S.Hash ℓ X M} (h : m.guess b ≠ none) : kind b = some ⟨1, m.σ⟩ := by
  unfold Page.guess at h
  split at h
  · exact congrArg (fun y => (some ⟨1, y⟩ : Option (Σ i, Pre S i))) (by_contra fun n => h (if_neg fun c => n c.1))
  · exact (h rfl).elim
variable [Fintype (Spot ℓ X M)] (μ : Model ℓ X M)
include hb
theorem real_ok : (realRun μ).Ok Spot.law 5 where
  reads i _ _ _ _ h := Talk.reads μ prover_own i h
  even
    | 0, _, g, s => ext_mean fun φ => by simp only [realRun, Talk.ys, prover, mean_bind, mean_map, mean_const, mean_unif_prod]; rfl
    | i + 1, _, g, s => by simp only [realRun, Talk.even μ prover_own, PMF.bind_const]
  near s x T T' h := by simp only [realRun, proved_congr hb (Talk.same_agree μ h (by omega))]
  own _ _ _ _ h := (h rfl).elim
omit [Fintype (Spot ℓ X M)] in
theorem shadow_under {x T i w T'} {b : Spot ℓ X M} (h : shadow (pageAt s x (μ.pts T) i) w T' b ≠ none) :
    (kinds ℓ X M).Under 5 (faker.ys s x (μ.pts T)) b := by
  refine under_iff.2 ?_
  by_cases a : (pageAt s x (μ.pts T) i).sets b.1 = none
  · refine ⟨1, by omega, guess_ne (m := pageAt s x (μ.pts T) i) fun c => h ?_⟩
    rw [shadow, a, c]; rfl
  · exact ⟨4, by omega, (sets_ne a).trans (congrArg (fun y => (some ⟨4, y⟩ : Option (Σ i, Pre S i))) (seen_h hb ..))⟩
theorem sim_ok : (simRun μ).Ok Spot.law 5 where
  reads i _ _ _ _ h := Talk.reads μ faker_own i h
  even
    | 0, _, g, s => ext_mean fun φ => by simp only [simRun, drawn, Talk.ys, faker, mean_bind, mean_map, mean_const]; rfl
    | i + 1, _, g, s => by simp only [simRun, Talk.even μ faker_own, PMF.bind_const]
  near s x T T' h := by
    simp only [simRun, ← page_congr hb (Talk.same_agree μ h (by omega))]
    congr 1
    unfold page
    cases found X M x.2.1 with
    | none => rfl
    | some y =>
      funext b
      simp only [Option.map_some, Option.elim_some, shadow]
      cases e : (pageAt s x (μ.pts T) y.1).guess b.1 with
      | none => rfl
      | some δ => rw [h b (.inr (under_iff.2 ⟨1, by omega, guess_ne (by rw [e]; nofun)⟩))]
  own s x T b h := by
    simp only [simRun, page] at h
    cases e : found X M x.2.1 with
    | none => rw [e] at h; exact (h rfl).elim
    | some y => rw [e] at h; exact shadow_under hb μ h
omit hb in
/-- The price of the five prefixes. -/
def ends (S : Setup) (W n : ℝ) : ℝ := Kinds.price W n (Fintype.card S.z.Sent) + Kinds.price W n (Fintype.card S.z.Salt) +
  3 * Kinds.price W n (Fintype.card S.z.D)
variable {G : Type} {RG : G → Type} (side : Table RG) {p : Asker RG Spot.Ans (Req S X M) Unit (Reply S X M) Prop} {j q d h n : ℕ}
  (hp : Late.Plays j q d h p) (hn : Law.Calls asks p n)
include hp hn
theorem real_ends : |won (play side False (pi Spot.law) (realRun μ).old p) - won (play side False (pi Spot.law) (freshReal μ) p)| ≤
    ends S (Core.work (j * q) d h) n :=
  (Kinds.chain side hp hn (real_ok hb μ)).trans_eq (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, ends, kinds]; ring)
theorem sim_ends : |won (play side False (pi Spot.law) (simRun μ).old p) - won (play side False (pi Spot.law) (freshSim μ) p)| ≤
    ends S (Core.work (j * q) d h) n :=
  (Kinds.chain side hp hn (sim_ok hb μ)).trans_eq (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, ends, kinds]; ring)
end
end Vrf.Ring.Hide

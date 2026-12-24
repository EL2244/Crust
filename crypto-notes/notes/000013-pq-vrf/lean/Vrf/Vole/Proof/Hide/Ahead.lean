import Vrf.Vole.Proof.Hide.Honest
/-! # The prover's hidden entries, drawn ahead -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function
open scoped ENNReal
section General
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- Entries at points that a first program names, of a kind that it never calls. -/
theorem sc_named (p : Prog Z V Prop) {q : Prog Z V α} {kind D : Z → Prop} (hq : Only (¬ kind ·) q) {spot : α → Z → Prop}
    (hs : ∀ a z, spot a z → kind z) (μ : PMF β) (H : α → β → Tab V)
    (hH : ∀ a T', (∀ z, spot a z → T' z = none) → sc ν p T' = mean μ fun x => sc ν p (atop T' (H a x)))
    {T : Tab V} (hT : ∀ z, kind z → T z ≠ none → D z) :
    sc ν p T ≤ mean μ fun x => sc ν (q >>= fun a => if ∃ z, spot a z ∧ D z then pure True else p.via (patch (H a x))) T := by
  simp only [sc_bind, sc_ite, sc_patch]
  rw [sc_probe ν p q, mean_comm]
  refine mean_mono _ fun r hr => ?_
  split
  · rw [mean_const]; exact sc_le_one ..
  · next n =>
    exact (hH r.1 r.2 fun z e => by_contra fun c =>
      n ⟨z, e, hT z (hs _ _ e) (by rwa [hq.keeps ν hr (not_not.2 (hs _ _ e))] at c)⟩).le
theorem mean_unif_inst {α : Type} {i j : Fintype α} [a : Nonempty α] (f : α → ℝ≥0∞) :
    mean (@unif α i a) f = mean (@unif α j a) f := by rw [Subsingleton.elim i j]
end General
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
def Pt.ground : Pt R X → Prop | .grind .. | .delta .. => True | _ => False
def Pt.labelled : Pt R X → Prop | .label .. => True | _ => False
theorem unground_rounds (k a h l) : Only (¬ Pt.ground ·) ((digests R X).rounds k a h l) := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact only_bind (only_call id) fun _ => only_bind (only_call id) fun _ => ih ..
theorem mean_unseen (f : S.Unseen → ℝ≥0∞) : mean (unif S.Unseen) f = mean (unif _) fun x => mean (unif _) fun k =>
    mean (unif _) fun y => f (x, k, y) :=
  (mean_unif_prod f).trans (congrArg _ (funext fun x => mean_unif_prod fun y => f (x, y)))
namespace Setup
variable {ζ : Ending X} {A : Setup R X ζ} (s : A.St) (w : A.W) (sent : X.Sent) (σ : X.Salt) (φ : Option (Proof A.O) → Run X R Prop) (D : Pt R X → Prop)
theorem only_front (k) : Only (¬ Pt.ground ·) (front s w σ k) :=
  only_bind ((A.Y.grow_only ..).mono (by rintro _ ⟨_, _, rfl⟩; exact id)) fun _ =>
    only_bind (only_allD fun _ => only_call id) fun _ => only_bind (only_all fun _ => only_call id) fun _ =>
    only_bind (only_all fun _ => only_call id) fun _ => only_bind (only_call id) fun _ => only_bind (only_call id) fun _ =>
    only_bind (only_call id) fun _ => only_bind (ζ.only_rounds (fun _ _ => id) (fun _ _ _ => id) ..) fun _ =>
    only_bind (ζ.only_chi id) fun _ => only_bind (ζ.only_third id) fun _ => trivial
/-- The verifier's seeds and tapes. -/
def seen (c : S.Chal) (o : A.T.Open) (hid : Fin S.τ → S.Com) : Run X R (S.Leaves S.Seed × S.Tapes) :=
  A.T.regrow σ c o >>= fun y => (y.getD default, ·) <$> A.O.opened σ c (y.getD default) hid
theorem only_seen (c o hid) : Only (¬ Pt.labelled ·) (seen (A := A) σ c o hid) :=
  only_bind ((A.Y.regrow_only ..).mono (by rintro _ ⟨_, _, rfl, -⟩; exact id)) fun _ =>
    only_map _ (only_map _ (only_allD fun _ => only_ite (fun _ => trivial) fun _ => only_call id))
def labs (c : S.Chal) (y : (i : Fin S.τ) → S.Tape i) (k : S.Mask → Bits S.Spare) (r : S.Leaves S.Seed × S.Tapes) :=
  label (corrected (rows r.1 r.2 c) (fixes r.1 (fun i j => if j = part c i then y i else r.2 i j) (A.x s w) k) c)
/-- The prover with the counters' answers installed at its last digest. -/
def planned (plan : A.F.Plan) (k : A.T.Tops × (S.Mask → Bits S.Spare)) : Run X R Prop := front s w σ k >>= fun r =>
  if ∃ z, (∃ i, z = .grind r.1 i ∨ z = .delta r.1 i) ∧ D z then pure True else
    (rest s w sent σ k >>= φ).via (patch (A.F.install plan r.1))
/-- The same, with the hashes of the labels that the verifier lacks. -/
def veiled (plan : A.F.Plan) (c : S.Chal) (o : A.T.Open) (u : A.Y.Rest) (y : S.Unseen) : Run X R Prop :=
  seen σ c o (fun i => (y.1 i).1) >>= fun r =>
    if ∃ z, (∃ k, z = labelAt s w σ r.2 (labs s w c y.1 y.2.1 r) k) ∧ D z then pure True else
      (planned s w sent σ φ D plan (A.Y.top (A.x s w ∘ .inl) c o u, y.2.1)).via
        (patch (put (labelAt s w σ r.2 (labs s w c y.1 y.2.1 r)) y.2.2))
theorem sc_install (p : Run X R Prop) (h : X.D) (T : Tb R X) (hT : ∀ z, (∃ i, z = .grind h i ∨ z = .delta h i) → T z = none) :
    sc Pt.law p T = mean A.F.plan fun plan => sc Pt.law p (atop T (A.F.install plan h)) := by
  have a : Injective fun i => (.grind h i : Pt R X) := fun _ _ e => by injection e
  have b : Injective fun i => (.delta h i : Pt R X) := fun _ _ e => by injection e
  refine (sc_put p a fun i => hT _ ⟨i, .inl rfl⟩).trans ?_
  have e := mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin X.counters) (fun _ => Fin X.den) fun _ => S.Chal).symm
    fun plan => sc Pt.law p (atop T (A.F.install plan h))
  refine .trans ?_ e
  rw [mean_unif_prod]
  refine (mean_unif_inst _).trans (congrArg _ (funext fun x => ?_))
  refine (sc_put p b fun i => atop_eq_none.2 ⟨hT _ ⟨i, .inr rfl⟩, putOn_off _ fun _ _ e => by cases e⟩).trans ?_
  refine (mean_unif_inst _).trans (congrArg _ (funext fun y => ?_))
  rw [atop_assoc]
  congr 2; funext z
  by_cases c : ∃ i, z = .grind h i ∨ z = .delta h i
  · obtain ⟨i, rfl | rfl⟩ := c
    · have : put (fun i => (.delta h i : Pt R X)) y (.grind h i) = none := putOn_off _ fun _ _ e => by cases e
      exact (atop_none this).trans ((put_at a x i).trans (if_pos rfl).symm)
    · exact (atop_some (put_at b y i)).trans (if_pos rfl).symm
  · refine .trans ?_ (Eq.symm (by_contra fun n => c (install_ne n)))
    exact atop_eq_none.2 ⟨putOn_off _ fun i _ e => c ⟨i, .inl e.symm⟩, putOn_off _ fun i _ e => c ⟨i, .inr e.symm⟩⟩
variable {T : Tb R X}
theorem sc_coins (hc : A.co.Unkeyed) (P : _ → Run X R Prop) : sc Pt.law (A.O.coins (A.U.st s) σ (A.x s w) >>= P) T ≤
    mean (unif (S.Mask → Bits S.Spare)) fun k => mean (unif A.T.Tops) fun a =>
      if A.co.once ∧ T (coinsAt s w σ) ≠ none then 1 else sc Pt.law (P (a, k)) (atop T (coinsTab s w σ (a, k))) := by
  have key (f : A.T.Tops × (S.Mask → Bits S.Spare) → ℝ≥0∞) : mean (unif (X.Tops × (S.Mask → Bits S.Spare)))
      (fun v => f (Prod.map A.e id v)) = mean (unif _) fun k => mean (unif _) fun a => f (a, k) := by
    rw [mean_comm, ← mean_unif_prod]; exact mean_unif_congr (A.e.prodCongr (.refl _)) f
  refine le_of_le_of_eq ?_ (key fun k => if A.co.once ∧ T (coinsAt s w σ) ≠ none then 1 else sc Pt.law (P k) (atop T (coinsTab s w σ k)))
  obtain ⟨T', e, sa, co, sh, op, pa, Y, St, W, K, U, x, a, t⟩ := A
  cases co with
  | keyed => exact hc.elim
  | fresh =>
    refine (sc_sample _ (unif _) (fun v => P (Prod.map e id v)) T).trans_le (mean_mono _ fun v _ => ?_)
    rw [if_neg fun h => h.1, coinsTab, if_neg, atop_empty]
    exacts [le_rfl, id]
  | derived r =>
    simp only [coinsTab, Coins.once, true_and, if_true]
    split
    · rw [mean_const]; exact sc_le_one ..
    · next n =>
      rw [sc_early _ _ (not_not.1 n)]
      refine mean_mono _ fun v _ => le_of_eq ?_
      erw [if_pos trivial, atop_update, atop_empty]
      obtain ⟨v₁, v₂⟩ := v
      simp only [Prod.map, Equiv.symm_apply_apply, id]
      refine (mean_bind ..).trans ?_
      erw [ro_some _ (update_self ..), mean_pure]; rfl
theorem sc_labels (p : Run X R Prop) (t l) (h : ∀ e, T (labelAt s w σ t l e) = none) :
    sc Pt.law p T = mean (unif (S.E → Bits S.Mask)) fun y => sc Pt.law p (atop T (put (labelAt s w σ t l) y)) :=
  (sc_put p (labelAt_inj s w σ t l) h).trans (mean_unif_inst (α := S.E → Bits S.Mask) _)
theorem sc_veiled (plan c o u x k) (hT : ∀ z, z.labelled → T z ≠ none → D z) :
    sc Pt.law (planned s w sent σ φ D plan (A.Y.top (A.x s w ∘ .inl) c o u, k)) T ≤
      mean (unif _) fun y => sc Pt.law (veiled s w sent σ φ D plan c o u (x, k, y)) T := by
  unfold veiled
  dsimp only
  generalize planned s w sent σ φ D plan (A.Y.top (A.x s w ∘ .inl) c o u, k) = p
  exact sc_named Pt.law p (only_seen σ c o fun i => (x i).1) (spot := fun r z => ∃ e, z = labelAt s w σ r.2 (labs s w c x k r) e)
    (by rintro _ _ ⟨_, rfl⟩; trivial) (unif (S.E → Bits S.Mask)) (fun r y => put (labelAt s w σ r.2 (labs s w c x k r)) y)
    (fun r T' h => sc_labels s w σ p r.2 _ fun e => h _ ⟨e, rfl⟩) hT
variable (hD : ∀ z, T z ≠ none → D z)
include hD
theorem ahead (hc : A.co.Unkeyed) : sc Pt.law (A.O.coins (A.U.st s) σ (A.x s w) >>= fun k => rest s w sent σ k >>= φ) T ≤
    mean A.F.plan fun plan => (A.F.found plan).elim 1 fun y => mean (A.opening y.2) fun o => mean (unif A.Y.Rest) fun u =>
      mean (unif S.Unseen) fun v => if ∃ z, early s w σ y.2 o u v z ≠ none ∧ D z then 1 else
        sc Pt.law (veiled s w sent σ φ D plan y.2 o u v) (atop T (early s w σ y.2 o u v)) := by
  let G (plan k a) := if A.co.once ∧ T (coinsAt s w σ) ≠ none then 1 else
    sc Pt.law (planned s w sent σ φ D plan (a, k)) (atop T (coinsTab s w σ (a, k)))
  have one (plan k a) : G plan k a ≤ 1 := by unfold G; split; exacts [le_rfl, sc_le_one ..]
  refine (sc_coins s w σ hc _).trans (le_trans (b := mean A.F.plan fun plan => mean (unif _) fun k => mean (unif _) (G plan k)) ?_ ?_)
  · rw [mean_comm A.F.plan]
    refine mean_mono _ fun k _ => ?_
    rw [mean_comm A.F.plan]
    refine mean_mono _ fun a _ => ?_
    split
    · rw [mean_const]
    · refine sc_named _ _ (only_front s w σ (a, k)) (by rintro _ _ ⟨_, rfl | rfl⟩ <;> trivial) _ _
        (fun r => sc_install _ r.1) fun z a b => hD z ((atop_ne b).resolve_right fun c => ?_)
      rw [(coinsTab_ne c).2] at a; exact a
  refine mean_mono _ fun plan _ => ?_
  rcases hf : A.F.found plan with _ | ⟨i, c⟩
  · exact mean_le_one _ fun _ => mean_le_one _ (one _ _)
  simp only [Option.elim]
  let δ := A.x s w ∘ Sum.inl
  let F (k) (r : A.T.Tops × Option A.T.Open × Tb R X) := if ∃ z, atop (coinsTab s w σ (r.1, k)) r.2.2 z ≠ none ∧ D z then 1 else
    sc Pt.law (planned s w sent σ φ D plan (r.1, k)) (atop T (atop (coinsTab s w σ (r.1, k)) r.2.2))
  have nodes (k) : mean (unif _) (G plan k) ≤ mean (A.opening c) fun o => mean (unif A.Y.Rest) fun u =>
      F k (A.Y.top δ c o u, some o, A.Y.nodes σ δ c o u) := by
    have law := A.Y.law σ δ c (found_ok hf).2
    have := congrArg (mean · (F k)) law
    simp only [mean_bind, mean_map] at this
    rw [← this]
    refine mean_mono _ fun a ha => ?_
    by_cases b : A.co.once ∧ T (coinsAt s w σ) ≠ none
    · refine (one ..).trans (le_mean _ fun r _ => le_of_eq (if_pos ⟨coinsAt s w σ, fun e => ?_, hD _ b.2⟩).symm)
      have := (atop_eq_none.1 e).1
      simp [coinsTab, b.1] at this
    · unfold G; rw [if_neg b, sc_probe _ _ (A.T.reveal σ a δ c)]
      refine (anew _ _ _ fun _ => sc_le_one ..).trans (mean_mono _ fun r hr => ?_)
      have : (a, r) ∈ ((A.opening c).bind fun o => (unif A.Y.Rest).map fun u =>
          (A.Y.top δ c o u, some o, A.Y.nodes σ δ c o u)).support := by
        rw [← law]; exact (PMF.mem_support_bind_iff ..).2 ⟨a, ha, (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩⟩
      obtain ⟨o, -, h⟩ := (PMF.mem_support_bind_iff ..).1 this
      obtain ⟨u, -, h⟩ := (PMF.mem_support_map_iff ..).1 h
      have e : r.2 = A.Y.nodes σ δ c o u := (congrArg (·.2.2) h).symm
      unfold F
      split_ifs with h1 h2 h2
      · rfl
      · obtain ⟨z, h1, h3⟩ := h1
        refine (h2 ⟨z, fun n => h1 (atop_eq_none.1 n).2, hD z ((atop_ne h3).resolve_right fun n => ?_)⟩).elim
        obtain ⟨_, _, rfl, -⟩ := A.Y.nodes_at _ _ _ _ _ _ (e ▸ h1)
        cases (coinsTab_ne n).2
      · exact sc_le_one ..
      · rw [atop_assoc]
  refine (mean_mono _ fun k _ => nodes k).trans ?_
  rw [mean_comm]
  refine mean_mono _ fun o _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun u _ => ?_
  rw [mean_unseen, mean_comm]
  refine mean_mono _ fun k _ => ?_
  by_cases b : ∃ i, D (leafAt s w σ c o u i)
  · obtain ⟨i, b⟩ := b
    refine le_trans (b := 1) ?_ (le_mean _ fun x _ => le_mean _ fun y _ => le_of_eq (if_pos ⟨_, ?_, b⟩).symm)
    · unfold F; split; exacts [le_rfl, sc_le_one ..]
    · exact fun e => put_full (leafAt_inj s w σ c o u) _ i (atop_eq_none.1 e).2
  unfold F
  split
  · next n =>
    obtain ⟨z, n, d⟩ := n
    exact le_mean _ fun x _ => le_mean _ fun y _ => le_of_eq (if_pos ⟨z, fun e => n (atop_eq_none.1 e).1, d⟩).symm
  · next n =>
    have free (i) : atop T (atop (coinsTab s w σ (A.Y.top δ c o u, k)) (A.Y.nodes σ δ c o u)) (leafAt s w σ c o u i) = none := by
      refine by_contra fun e => (atop_ne e).elim (fun e => b ⟨i, hD _ e⟩) fun e => (atop_ne e).elim (fun e => ?_) fun e => ?_
      · cases (coinsTab_ne e).2
      · obtain ⟨_, _, e, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; cases e
    refine (sc_put _ (leafAt_inj s w σ c o u) free).trans_le ((mean_unif_inst _).trans_le (mean_mono _ fun x _ => ?_))
    have m (y) : ¬ ∃ z, early s w σ c o u (x, k, y) z ≠ none ∧ D z := fun ⟨z, e, d⟩ =>
      (atop_ne e).elim (fun e => n ⟨z, e, d⟩) fun e => let ⟨i, e⟩ := put_ne e; b ⟨i, e ▸ d⟩
    simp only [if_neg (m _)]
    rw [atop_assoc]
    refine sc_veiled s w sent σ φ D plan c o u x k fun z a e => hD z ((atop_ne e).resolve_right fun e => ?_)
    rcases early_ne (y := (x, k, 0)) e with ⟨-, rfl⟩ | e | ⟨_, rfl⟩
    · exact a
    · obtain ⟨_, _, rfl, -⟩ := A.Y.nodes_at _ _ _ _ _ _ e; exact a
    · exact a
end Setup
end Vrf.Vole

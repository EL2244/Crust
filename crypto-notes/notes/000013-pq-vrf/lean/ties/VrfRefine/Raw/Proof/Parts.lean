import VrfRefine.Raw.Proof.Cells
/-! # Distinct places of uniform streams -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Function
open scoped ENNReal
variable {T Q γ : Type} {X : T → Type}

theorem mean_update [DecidableEq T] [Fintype T] [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] (t : T) (φ : ((t : T) → X t) → ℝ≥0∞) :
    mean (unif _) φ = mean (unif (X t)) fun v => mean (unif _) fun g => φ (update g t v) := by
  let e := (Equiv.piSplitAt t X).symm
  simp only [← mean_unif_congr e, mean_unif_prod]
  refine mean_congr _ fun v _ => .trans (mean_const _ _).symm (mean_congr _ fun u _ => mean_congr _ fun r _ => congrArg φ (funext fun j => ?_))
  by_cases c : j = t
  · subst c; simp [e]
  · simp [e, c]
theorem mapM_unif [DecidableEq T] [Fintype T] [∀ t, Fintype (X t)] [∀ t, Nonempty (X t)] (f : (t : T) → X t → γ) {l : List T} (nd : l.Nodup) :
    l.mapM (fun t => (unif (X t)).map (f t)) = (unif _).map fun g : (t : T) → X t => l.map fun t => f t (g t) := by
  induction l with
  | nil => exact (PMF.map_const ..).symm
  | cons t l ih =>
    rw [List.nodup_cons] at nd
    refine ext_mean fun φ => ?_
    rw [List.mapM_cons, ih nd.2, mean_map, mean_update t]
    simp only [mean_bind', mean_pure', mean_map, List.map_cons, update_self]
    refine mean_congr _ fun v _ => mean_congr _ fun g _ => congrArg (φ <| _ :: ·) (List.map_congr_left fun j hj => ?_)
    rw [update_of_ne fun e : j = t => nd.1 (e ▸ hj)]
/-- Draws under distinct names are read from one uniform function on the names. -/
theorem drawn_unif {R Y : Q → Type} [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] (m : ∀ x, Y x → R x) {ν : (x : Q) → PMF (R x)} {l : List Q}
    (nd : l.Nodup) (law : ∀ x ∈ l, (unif _).map (m x) = ν x) :
    drawn ν l = (unif _).map fun g : (x : {x // x ∈ l}) → Y x => l.attach.map fun x => ⟨x, m x (g x)⟩ := by
  refine .trans ?_ (mapM_unif (fun (x : {x // x ∈ l}) (y : Y x) => (⟨x, m x y⟩ : Σ x, R x)) (List.nodup_attach.2 nd))
  refine (congrArg (List.mapM _) (List.attach_map_subtype_val l).symm).trans (List.mapM_map.trans ?_)
  exact congrArg (List.mapM · _) (funext fun x => by rw [comp, ← law x x.2, PMF.map_comp]; rfl)
theorem parts : Parts := by
  refine fun A J _ _ _ => ⟨fun I _ e => unif_comp, fun S Q R K I _ place m ν c ns np h => ?_⟩
  let e (y : Σ x : {x // x ∈ K.points c}, I x) : {s // s ∈ K.strings c} × J :=
    (⟨_, (h y.1 y.1.2).2.1 y.2⟩, (place y.1 y.2).2)
  have inj : e.Injective := by
    rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ u
    cases (h x hx).2.2.2 y hy i j (Prod.ext (congrArg (·.1.1) u) (congrArg (·.2) u))
    rfl
  rw [drawn_unif (fun _ => id) ns fun _ _ => PMF.map_id _, drawn_unif m np fun x hx => (h x hx).2.2.1]
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_map, mean_map, ← mean_unif_congr (Equiv.curry _ J A), ← mean_unif_congr (Equiv.piCurry fun _ _ => A),
    show unif ((Σ x : {x // x ∈ K.points c}, I x) → A) = (unif _).map (· ∘ e) by convert (unif_comp (A := A) inj).symm, mean_map]
  refine mean_congr _ fun G _ => congrArg φ ?_
  let g (s : S) (j : J) := if u : s ∈ K.strings c then G (⟨s, u⟩, j) else default
  have : (K.strings c).attach.map (fun s => (⟨s.1, Equiv.curry _ J A G s⟩ : Σ _ : S, J → A)) = (K.strings c).map fun s => ⟨s, g s⟩ :=
    .symm (List.attach_map_val.symm.trans (List.map_congr_left fun s _ => congrArg _ (funext fun j => dif_pos s.2)))
  refine (congrArg (K.cuts c) this).trans (List.attach_map_val.symm.trans (List.map_congr_left fun x _ => congrArg _ ?_))
  refine ((h x x.2).1 _).trans (congrArg _ (funext fun i => ?_))
  rw [pick_map g _ ((h x x.2).2.1 i)]
  exact dif_pos _
end VrfRefine.Raw.Proof

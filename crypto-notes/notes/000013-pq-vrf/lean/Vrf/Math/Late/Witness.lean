import Vrf.Math.Late.Main
/-! # The premises hold together with a share below 1, and fail below the true share -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
variable (Z : Type) [Fintype Z] [Nonempty Z]

theorem one_point (z : Z) : mean (unif Z) (fun u => ind (u = z)) = .ofReal (1 / Fintype.card Z) := by
  rw [mean_ind_eq, unif_apply, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]

/-- One cell holds a point. An oracle call asks whether it is a given point, and a message opens the cell. -/
abbrev spot : Game (fun _ : Option Z => Prop) fun _ : Unit => Z where
  τ := Option Z
  start := none
  early x _ c := x = some (c ())
  late x t := x = t
  step _ _ := (fun v => (True, some v)) <$> call ()
  Inv t T := t = T ()
  bad _ := False
theorem spot_share (z : Z) : mean (pi fun _ : Unit => unif Z) (fun c => ind ((spot Z).early (some z) none (fill (fun _ => none) c) ≠
    (spot Z).late (some z) none)) = .ofReal (1 / Fintype.card Z) := by
  rw [Tape.pi_update _ (), ← one_point Z z]
  simp [fill, eq_comm]
theorem spot_ok : (spot Z).Ok (·.isSome) (·.isSome) (fun _ => unif Z) (1 / Fintype.card Z) where
  start := rfl
  keeps x t T _ _ r hr := by
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨v, T'⟩ : Z × Over fun _ : Unit => Z := y
    replace hy : (v, T') ∈ (rand (fun _ => unif Z) () T).support := lawWith_call (rand fun _ => unif Z) () T ▸ hy
    cases e : T () <;> simp [rand, Env.random, e] at hy
    · subst hy; simp
    · obtain ⟨rfl, rfl⟩ := hy; exact e.symm
  stays _ _ _ b := b.elim
  free _ _ _ a o := (o a).elim
  rare x t T a _ i _ := by
    obtain rfl : t = T () := i
    obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 a
    cases e : T () with
    | none => obtain rfl : T = fun _ => none := funext fun _ => e
              exact (spot_share Z z).le
    | some v => simp [fill, e, ind]
theorem spot_tight (ε : ℝ) (h : 0 ≤ ε) (ok : (spot Z).Ok (·.isSome) (·.isSome) (fun _ => unif Z) ε) : 1 / Fintype.card Z ≤ ε :=
  (ENNReal.ofReal_le_ofReal_iff h).1 ((spot_share Z (Classical.arbitrary Z)).ge.trans (ok.rare _ _ _ rfl rfl rfl id))

/-- The left replies with the table at a secret point. The right replies with a fresh bit, which plant puts at that point. -/
abbrev pointSlots : Slots (fun _ : Z => Bool) Unit Bool Unit where
  N := Unit
  X := Z
  W := Bool
  U := Z
  slot _ := some ()
  pick _ _ := .pure (some ((), ()))
  coins _ := unif Z
  cell _ := unif Bool
  rest _ := unif Z
  plant _ w u g := (u, update g u w)
  stuck _ := False
  left _ _ _ x g := .pure (some (g x), fun _ => none)
  both _ _ _ w _ := .pure (some w, fun _ => none, fun _ => none)
theorem secret_share (w : Bool) (g : Z → Bool) (z : Z) :
    mean (unif Z) (fun u => ind (update g u w z ≠ g z)) ≤ .ofReal (1 / Fintype.card Z) :=
  (mean_ind_mono _ fun _ _ e => by_contra fun n => e (update_of_ne (Ne.symm n) ..)).trans (one_point Z z).le
theorem pointSlots_ok : (pointSlots Z).Ok (pi fun _ => unif Bool) (fun _ => True) (1 / Fintype.card Z) where
  law k := ext_mean fun φ => by
    simp only [mean_bind, mean_map]
    exact (mean_comm ..).trans (congrArg _ (funext fun u => (Tape.pi_update (fun _ => unif Bool) u fun g => φ (u, g)).symm))
  pick _ _ _ := rfl
  reads k w u g g' n := by
    obtain rfl : g = g' := funext fun z => n z (.inl rfl)
    exact ⟨rfl, fun _ _ => rfl⟩
  writes k _ _ _ _ n := (n rfl).elim
  near k r s x g g' n := by rw [show g = g' from funext fun z => n z (.inl rfl)]
  agree g s k r _ w _ u _ _ := by simp [PMF.pure_map]
  own k r s w g y hy z := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  before k g z _ _ := mean_le _ fun w _ => secret_share Z w g z
  after g s k r _ w _ _ _ y hy z _ := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact secret_share Z w g z

/-- Both premises hold on four points with the share 1/4, and the first fails with 1/8. -/
theorem met : (spot (Fin 4)).Ok (·.isSome) (·.isSome) (fun _ => unif _) (1 / 4) ∧
    ¬ (spot (Fin 4)).Ok (·.isSome) (·.isSome) (fun _ => unif _) (1 / 8) ∧
    (pointSlots (Fin 4)).Ok (pi fun _ => unif Bool) (fun _ => True) (1 / 4) :=
  ⟨by simpa using spot_ok (Fin 4), fun ok => by have := spot_tight _ _ (by norm_num) ok; norm_num at this,
    by simpa using pointSlots_ok (Fin 4)⟩
end Vrf.Late

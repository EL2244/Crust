import VrfRefine.AsconRing.Statement.Aes
import VrfRefine.AsconRing.Proof.Games
/-! # The crate has the laws of the model on its own calls -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Classical Common Vrf.Ring
open Vrf.Vole Vrf.Nizk Vrf.Ideal
section
variable {W : Vrf.Ideal.World} {K X M V T Z Y : Type} {S : Vrf.Ring.Scheme W K X M V} {R : Z → Type} [∀ z, Fintype (R z)]
  [∀ z, Nonempty (R z)] {ρ : (z : S.Z) → Prog Z R (S.RZ z)} {tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T}
  (hρ : ∀ z, NoDraw (ρ z)) (ht : ∀ s π, NoDraw (tag s π)) (t : (z : Z) → R z)
include hρ ht
theorem routed_prove (s w) : fixed t ((S.routed ρ tag).Γ.prove s w) =
    (fixed (fun z => val t (ρ z)) (S.Γ.prove s w)).map (Option.map fun π => (π, val (fun z => val t (ρ z)) (tag s π))) := by
  refine (Vrf.Math.fixed_via _ _ _ (fun z => fixed_eq_val _ (hρ z)) _).trans ((fixed_bind ..).trans (congrArg _ (funext fun π => ?_)))
  rcases π with _ | π
  · rfl
  · exact (fixed_map ..).trans (by rw [fixed_eq_val _ (ht s π), PMF.pure_map]; rfl)
theorem routed_plain {s π} (h : NoDraw (S.Γ.verify s π.1)) : NoDraw ((S.routed ρ tag).Γ.verify s π) :=
  noDraw_via hρ (noDraw_bind h fun _ => noDraw_bind (ht ..) fun _ => trivial)
end
section
variable {S : Setup} [NeZero S.N] {ℓ : S.Lanes} {X M : Type} [Fintype X] {O : Vrf.Ideal.World} {Y Z : Type} {R : Z → Type}
  [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {ρ : (z : (S.coded ℓ X M O).Z) → Prog Z R ((S.coded ℓ X M O).RZ z)}
abbrev onCalls (ρ : (z : (S.coded ℓ X M O).Z) → Prog Z R ((S.coded ℓ X M O).RZ z)) := (S.coded ℓ X M O).routed ρ (S.tag ℓ X M O)
def placeOn (ρ : (z : (S.coded ℓ X M O).Z) → Prog Z R ((S.coded ℓ X M O).RZ z)) : (onCalls ρ).Listed := { lastPlace S ℓ X M O with }
theorem tag_plain (s π) : NoDraw (S.tag ℓ X M O s π) := noDraw_via (run_plain _) (ground_plain _ _ _ _ _)
theorem coded_plain (s π) : NoDraw ((S.coded ℓ X M O).Γ.verify s π) :=
  noDraw_via (run_plain _) (noDraw_ite (Ops.noDraw_verify (ops_correct S X M) (ops_plain S X M) _ _) trivial)
variable (hρ : ∀ z, NoDraw (ρ z)) (t : (y : _) → (onCalls ρ).Hashes Y y)
def beneath : (z : _) → (S.coded ℓ X M O).Hashes Y z
  | .inl (.inl z) => t (.inl (.inl z)) | .inl (.inr z) => val (fun y => t (.inl (.inr y))) (ρ z) | .inr a => t (.inr a)
variable {l : List Vrf.Ring.Block} {G : Fin S.N → Vrf.Ring.Block}
theorem spots_none (x m π) (h : (lastPlace S ℓ X M O).ring l = none ∨ π = none) : val t (((placeOn ρ).vrf Y).verify l x m π) = none := by
  dsimp only [Scheme.Listed.vrf]
  split
  · rename_i e; replace e : (lastPlace S ℓ X M O).ring l = _ := e; simp [e] at h
  · rfl
theorem spots_verify (e : (lastPlace S ℓ X M O).ring l = some G) (x m v π n) : val t (((placeOn ρ).vrf Y).verify l x m (some (v, π, n))) =
    let g := beneath t; let s := (⟨G, x, m, v⟩, point g none, point g (some x))
    if val (deep g) ((S.whole X M).ops.verify s π) = true ∧ val (deep g) (S.ground X M s π) = n then some (g (.inr (x, v))) else none := by
  replace e : (placeOn ρ).ring l = some G := e
  dsimp only [Scheme.Listed.vrf]
  rw [e]
  simp only [val_bind, val_ite, Vrf.Ring.up, Vrf.Nizk.own, val_via, Scheme.verify, val_map, val_pure, Bool.and_eq_true, decide_eq_true_eq]
  refine if_congr (and_congr (Eq.to_iff (congrArg (· = true) ?_)) (Eq.to_iff (congrArg (· = n) (val_via ..)))) rfl rfl
  exact (val_via ..).trans (congrArg _ (if_pos trivial))
include hρ
theorem spots_plain (l x m π) : NoDraw (((placeOn ρ).vrf Y).verify l x m π) := by
  dsimp only [Scheme.Listed.vrf]
  split
  · exact noDraw_bind trivial fun _ => noDraw_bind (up_plain fun _ _ => own_plain (routed_plain hρ tag_plain (coded_plain ..))) fun _ =>
      noDraw_ite (fun _ => trivial) trivial
  · trivial
theorem spots_prove (e : (lastPlace S ℓ X M O).ring l = some G) (k x m) : fixed t (((placeOn ρ).vrf Y).prove k l x m ()) =
    let g := beneath t
    (fixed g ((vrf S ℓ X M O Y).prove k l x m ())).map fun r => (r.1.map (Option.map fun p =>
      (p.1, p.2, val (deep g) (S.ground X M (⟨G, x, m, asconF k.key (point g (some x))⟩, point g none, point g (some x)) p.2))), ()) := by
  have p : ∀ v, (lastPlace S ℓ X M O).path l v = .pure (last G v) := fun v => congrArg (fun o => Calc.pure (Option.elim o 0 (last · v))) e
  have p' : ∀ v, (placeOn ρ).path l v = .pure (last G v) := p
  have e' : (placeOn ρ).ring l = some G := e
  have d : ∀ s w, fixed (fun z => t (.inl z)) (Vrf.Nizk.own ((onCalls ρ).Γ.prove s w)) =
      (fixed (fun z => beneath t (.inl z)) (Vrf.Nizk.own ((S.coded ℓ X M O).Γ.prove s w))).map
        (Option.map fun π => (π, val (deep (beneath t)) (S.ground X M s π))) := fun s w => by
    refine (Vrf.Math.fixed_via _ _ _ (fun _ => rfl) _).trans ((routed_prove hρ tag_plain _ s w).trans ?_)
    refine congrArg₂ PMF.map (congrArg Option.map (funext fun π => congrArg (π, ·) (val_via ..))) ?_
    exact (Vrf.Math.fixed_via _ _ _ (fun _ => rfl) _).symm
  dsimp only [Scheme.Listed.vrf]
  rw [e, e']
  simp only [p, p']
  rw [fixed_map, fixed_map]
  erw [Option.elim_some, Option.elim_some, fixed_up, fixed_up]
  simp only [fixed_map, fixed_bind, Scheme.prove]
  iterate 12 erw [PMF.pure_bind]
  erw [d]
  simp only [PMF.map_comp]
  refine (congrArg _ (PMF.map_comp ..)).trans ((PMF.map_comp ..).trans (congrArg₂ PMF.map (funext fun π => ?_) rfl))
  cases π <;> rfl
omit hρ in
theorem spots_idle (h : (lastPlace S ℓ X M O).ring l = none) (k x m) :
    fixed t (((placeOn ρ).vrf Y).prove k l x m ()) = .pure (some none, ()) := by
  replace h : (placeOn ρ).ring l = none := h
  dsimp only [Scheme.Listed.vrf]
  rw [h]; rfl
end
end VrfRefine.AsconRing

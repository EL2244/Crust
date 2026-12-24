import Vrf.Ring.Quantum.Statement.AnyKey
import Vrf.Qrom.Proof.Normal.Aside
import Vrf.Qrom.Played
import Vrf.Vole.Quantum.Proof.Pinned
/-! # One probability space for the games of parts 1 and 2 -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Quantum (Tabled)
open scoped ENNReal
section
variable {Q Q' Q₁ Q₂ Q₃ α : Type} {R : Q → Type} {R' : Q' → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type}
theorem law_route (E : Env Q R) (E' : Env Q' R') (r : (x : Q) → Prog Q' R' (R x)) (abs : E'.σ → E.σ) (hs : E'.start.map abs = E.start)
    (ha : ∀ x t, (lawWith E'.answer (r x) t).map (fun u => (u.1, abs u.2)) = E.answer x (abs t)) (p : Prog Q R α) :
    E'.law (p.via r) = E.law p := by
  rw [Env.law, Env.law, ← hs, PMF.bind_map]
  refine congrArg _ (funext fun t => ?_)
  have := lawWith_abs (h := fun x t => lawWith E'.answer (r x) t) abs (h' := E.answer) ha p t
  rw [lawWith_via, comp, ← this, PMF.map_comp]; rfl
def assoc : (c : (Q₁ ⊕ Q₂) ⊕ Q₃) → Prog _ (Two R₁ (Two R₂ R₃)) (Two (Two R₁ R₂) R₃ c)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => .ask (.inr (.inl z)) .ret | .inr a => .ask (.inr (.inr a)) .ret
def turn : (c : (Q₁ ⊕ Q₂) ⊕ Q₃) → Prog _ (Two (Two R₁ R₃) R₂) (Two (Two R₁ R₂) R₃ c)
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret | .inl (.inr z) => .ask (.inr z) .ret | .inr a => .ask (.inl (.inr a)) .ret
variable (E₁ : Env Q₁ R₁) (E₂ : Env Q₂ R₂) (E₃ : Env Q₃ R₃)
theorem law_assoc (p : Prog _ (Two (Two R₁ R₂) R₃) α) :
    (Core.beside E₁ (Core.beside E₂ E₃)).law (p.via assoc) = (Core.beside (Core.beside E₁ E₂) E₃).law p := by
  refine law_route _ _ _ (fun t : E₁.σ × E₂.σ × E₃.σ => ((t.1, t.2.1), t.2.2)) ?_ (fun x t => ?_) p
  · simp only [Core.beside, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map]; rfl
  · rcases x with (x | x) | x <;> simp only [assoc, lawWith, Core.beside, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp, PMF.pure_map] <;> rfl
theorem law_turn (p : Prog _ (Two (Two R₁ R₂) R₃) α) :
    (Core.beside (Core.beside E₁ E₃) E₂).law (p.via turn) = (Core.beside (Core.beside E₁ E₂) E₃).law p := by
  refine law_route _ _ _ (fun t : (E₁.σ × E₃.σ) × E₂.σ => ((t.1.1, t.2), t.1.2)) ?_ (fun x t => ?_) p
  · simp only [Core.beside, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map, comp_def]
    exact congrArg _ (funext fun s => PMF.bind_comm E₃.start E₂.start fun a b => .pure ((s, b), a))
  · rcases x with (x | x) | x <;> simp only [turn, lawWith, Core.beside, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp, PMF.pure_map] <;> rfl
theorem law_fill (g : (x : Q₁) → R₁ x) (p : Prog _ (Two R₁ R₂) α) :
    E₂.law (p.via (Math.fill g)) = (Core.beside (.fixed g) E₂).law p := by
  refine law_route _ _ _ (fun t => ((), t)) ?_ (fun x t => ?_) p
  · simp only [Core.beside, Env.fixed, PMF.pure_bind]
  · rcases x with x | x <;> simp only [Math.fill, lawWith_pure, lawWith_call, Core.beside, Env.fixed, PMF.pure_map]
theorem law_world (W : Ideal.World) (p : Prog _ (Two W.R R₂) α) :
    (Core.beside W.env E₂).law p = W.μ.bind fun ω => E₂.law (p.via (Math.fill (W.g ω))) := by
  simp only [Env.law, Core.beside, Ideal.World.env, PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun ω => congrArg _ (funext fun t => ?_))
  have := lawWith_abs (h := fun x t => lawWith E₂.answer (Math.fill (W.g ω) x) t) (ω, ·) (h' := (Core.beside W.env E₂).answer)
    (fun x t => by rcases x with x | x <;> simp only [Math.fill, lawWith_pure, lawWith_call, Core.beside, Ideal.World.env, PMF.pure_map]) p t
  rw [lawWith_via, comp]
  exact (congrArg (PMF.map Prod.fst) this).symm.trans (PMF.map_comp ..)
end

section
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} [Fintype Y] [Nonempty Y] (E₀ : Env S.Z S.RZ)
/-- The calls of the ring VRF with the public tables filled in. -/
def drop (ω : W.Ω) (c : (W.Z ⊕ S.Z) ⊕ X × V) : Prog _ (S.Side Y) (S.Hashes Y c) := (toSide c).via (Math.fill (W.g ω))
omit [Fintype Y] [Nonempty Y] in
theorem toSide_eq : toSide (S := S) (Y := Y) = assoc := funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
omit [Fintype Y] [Nonempty Y] in
theorem toWide_eq : toWide (S := S) (Y := Y) = turn := funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
theorem upon_law (p : Prog _ (S.Hashes Y) α) : (S.upon E₀ Y).law p = W.μ.bind fun ω => (side E₀).law (p.via (drop ω)) := by
  rw [upon, ← law_assoc, law_world, ← toSide_eq]; simp only [via_via]; rfl
theorem wide_law (p : Prog _ (S.Hashes Y) α) : (S.wide (outerHash X V Y) E₀).law (p.via toWide) = (S.upon E₀ Y).law p := by
  rw [toWide_eq]; exact law_turn ..
theorem chanceBy_eq (p : W.Ω → Prog _ (S.Hashes Y) Prop) : chanceBy W (side E₀) (fun ω => (p ω).via toSide) =
    ((W.μ.bind fun ω => (side E₀).law ((p ω).via (drop ω))) True).toReal := by
  simp only [chanceBy, ← law_fill, via_via]; rfl
theorem side_tabled (h : Tabled E₀ all) : Tabled (side (Y := Y) E₀) all := Normal.tabled_beside h _
end
theorem uponRandom : UponRandom := fun W K X M V Y α _ _ S p => by
  rw [Scheme.upon, Scheme.hashes, Scheme.outerHash, Math.law_beside, Math.law_beside, Math.law_beside, Scheme.env, Nizk.rom_law]
end Vrf.Ring.Owned

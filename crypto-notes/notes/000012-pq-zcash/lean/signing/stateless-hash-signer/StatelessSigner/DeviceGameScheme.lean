import StatelessSigner.DeviceForgeryBound
import StatelessSigner.SchemeInterface
/-! The game of devices for the scheme: answers are keys and signatures. -/
open Finset BigOperators Classical
namespace HashSigs.Seed
open Par
variable {Γ Val Out U Seed K P O M R C : Type} {π : Par Γ Val Out Val} {s : DT} [Inhabited Γ] [Inhabited Val]
  [Inhabited U]
local notation "t" => π.ty U Seed K P O M R Unit
inductive CA (π : Par Γ Val Out Val) (Seed P R : Type) (s : DT)
  | acct (a : GAns π Seed P R) (x : s.X4) | dev (x : s.X3) | master (m : s.Ms)  | stop
/-- Functions and a forger against devices. U only names the key of the reductions. -/
structure Game (π : Par Γ Val Out Val) (U Seed K P O M R C : Type) (s : DT) where
  F : Fns π Seed K P O M R
  h3 : s.Ms → Tab s
  h4 : s.Sk → Seed × s.X4
  adv : C → List (DQ (π.ty U Seed K P O M R Unit) s × CA π Seed P R s) → DQ (π.ty U Seed K P O M R Unit) s
  out : C → List (DQ (π.ty U Seed K P O M R Unit) s × CA π Seed P R s) → (s.Dev × s.Lab) × M × P × R × π.Body
  n : ℕ
theorem lst_map {τ α β} (φ : α → β) (d : s.Dev) (θ : List (DQ τ s × α)) :
    lst d (θ.map (Prod.map id φ)) = lst d θ := by
  induction θ with
  | nil => rfl
  | cons e θ ih => rcases e with ⟨_ | _ | _, _⟩ <;> simp only [List.map_cons, Prod.map, id, lst] <;> erw [ih]
namespace Game
variable (G : Game π U Seed K P O M R C s)
def sub (ms : s.Dev → s.Ms) (d : s.Dev) (l : s.Lab) := G.h4 ((G.h3 (ms d)).1 l)
noncomputable def ans (ms : s.Dev → s.Ms) : DQ t s → CA π Seed P R s
  | .acct d l none => .acct (.key (G.F.vk (G.sub ms d l).1) (G.F.B11 (G.sub ms d l).1).2.2) (G.sub ms d l).2
  | .acct d l (some x) => .acct (.sig (G.F.sign (G.sub ms d l).1 x.1 x.2)) (G.sub ms d l).2
  | .dev d => .dev (G.h3 (ms d)).2
  | .corrupt d => .master (ms d)
/-- A forgery under one of the first r accounts of an uncorrupted device. -/
def Wins (r : ℕ) (c : C × (s.Dev → s.Ms)) : Prop :=
  let θ := run (G.adv c.1) (fun _ => G.ans c.2) G.n
  let f := G.out c.1 θ
  ∃ j : Fin r, π.Vf G.F.Hc G.F.H8 (G.F.vk (G.sub c.2 f.1.1 f.1.2).1) f.2.1 f.2.2 ∧ ¬ asked θ (.corrupt f.1.1) ∧
    (∀ o, ¬ asked θ (.acct f.1.1 f.1.2 (some (o, f.2.1)))) ∧ (lst f.1.1 θ)[j.1]? = some f.1.2
/-- At most Q pairs an account, whatever the answers. -/
def Capped (Q : ℕ) : Prop := ∀ c (a : ℕ → CA π Seed P R s) e l,
  Set.ncard {x : O × M | asked (run (G.adv c) (fun θ _ => a θ.length) G.n) (.acct e l (some x))} ≤ Q
noncomputable def dn : DA t s → CA π Seed P R s
  | .acct a x => .acct (down a) x
  | .dev x => .dev x
  | .master m => .master m
  | .stop => .stop
variable (W : π.Wide) (z : Γ) (off : U) (c0 : C)
noncomputable def dv : Dv t s (π.Tw z) Γ (P × R × π.Body) C where
  Z := setup W G.F ⟨fun _ _ => .pub default, fun _ _ => (default, (G.out c0 []).2), 0⟩ z
  h3 := G.h3
  h4 := G.h4
  adv c θ := G.adv c (θ.map (Prod.map id dn))
  out c θ := G.out c (θ.map (Prod.map id dn))
  n := G.n
  off := off
theorem ans_eq (ms q) : G.ans ms q = dn ((G.dv W z off c0).real ms q) := by
  rcases q with ⟨d, l, _ | x⟩ | d | d
  · exact congrArg (CA.acct · _) (game_eq W G.F _ z (fun _ => (G.sub ms d l).1) (.pub default))
  · exact congrArg (CA.acct · _) (game_eq W G.F _ z (fun _ => (G.sub ms d l).1) (.sign default x.1 x.2))
  · rfl
  · rfl
theorem wins_iff (r c) : G.Wins r c ↔ (G.dv W z off c0).Win r c := by
  unfold Wins
  rw [run_map dn (G.adv c.1) (fun _ => (G.dv W z off c0).real c.2) _ G.n fun _ q => G.ans_eq W z off c0 c.2 q]
  simp only [asked_map, lst_map, ← vk_setup W G.F
    (⟨fun _ _ => .pub default, fun _ _ => (default, (G.out c0 []).2), 0⟩ : Forger π U Seed K P O M R Unit) z]
  rfl
theorem run_len {Q A : Type} (adv : List (Q × A) → Q) (ans n) : (run adv ans n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, ih]
theorem budget {Q} (h : G.Capped Q) : (G.dv W z off c0).Budget Q := by
  intro c a e l
  let b := fun k => a (run ((G.dv W z off c0).adv c) a k) ((G.dv W z off c0).adv c (run ((G.dv W z off c0).adv c) a k))
  have := h c (fun k => dn (b k)) e l
  rw [run_map dn (G.adv c) (fun θ _ => b θ.length) _ G.n fun _ _ => by rw [List.length_map]] at this
  simp only [asked_map] at this
  rw [← HashSigs.run_congr _ a (fun θ _ => b θ.length) _ fun j _ => by rw [run_len]]
  exact this
variable [Finite Γ] [Fintype U] [Fintype Seed] [Fintype K] [Fintype P] [Fintype O] [Fintype M] [Fintype R]
  [Fintype Val] [Fintype C] [Inhabited R] [Nonempty Seed] [Nonempty K] [Fintype s.Dev] [Fintype s.Lab]
  [Fintype s.Ms] [Fintype s.Sk] [Fintype s.X3] [Fintype s.X4] [Nonempty s.Ms] [Nonempty s.Sk]
/-- The bound on forgeries against devices with derived seeds, for the scheme. -/
theorem derived_seeds_std (Y : MarkingChances.Skip (ext W z)) (r : ℕ) {Q} (h : G.Capped Q) :
    let D := G.dv W z off c0
    pr (G.Wins r) ≤ MarkingChances.cr D.Z.Htop D.redCr + ∑ x : s.Dev × Fin r,
      (D.hop34 x.1 x.2 ((D.inner x.1 x.2).D1 default) + (D.inner x.1 x.2).terms default Y) ∧
    ∀ d j, (D.inner d j).Rules Y Q := by
  have := (G.dv W z off c0).derived_seeds_std Y W.w_pos r (G.budget W z off c0 h)
  exact ⟨(pr_le' fun c => (G.wins_iff W z off c0 r c).1).trans this.1, this.2⟩
end Game
end HashSigs.Seed

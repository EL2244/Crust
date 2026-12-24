import Vrf.Hash.OneInput.Proof.Fixed
import Vrf.Math.ViewHide
import Quantum.Textbook.Proof.Basic
/-! The real game as a mean over the whole table and the seeds. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View
open scoped ENNReal
variable {Msg X α β : Type} {s : Shape Msg} {e : s.Pt ↪ X} {n : ℕ}

theorem fixed_each {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) (f : Fin n → Prog Z V β) (φ : Fin n → α → β)
    (h : ∀ i, fixed g (f i) = p.map (φ i)) : fixed g (each n f) = (each n fun _ => p).map fun v i => φ i (v i) := by
  induction n with
  | zero => exact (PMF.pure_map _ _).trans (congrArg _ (Subsingleton.elim ..)) |>.symm
  | succ n ih =>
    show fixed g (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun v => pure (Fin.cons a v : Fin (n + 1) → β)) =
      (p.bind fun a => PMF.bind (each n fun _ => p) fun v => .pure (Fin.cons a v : Fin (n + 1) → α)).map _
    simp only [fixed_bind, h, ih _ (fun i => φ i.succ) fun i => h i.succ, PMF.bind_map, PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg PMF.pure (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem fixed_map {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) :
    fixed g (f <$> p) = (fixed g p).map f := fixed_bind g p _
theorem fixed_map_pure {Z : Type} {V : Z → Type} {g : (z : Z) → V z} (f : α → β) {p : Prog Z V α} {a : α}
    (h : fixed g p = .pure a) : fixed g (f <$> p) = .pure (f a) := by rw [fixed_map, h, PMF.pure_map]
theorem fixed_oracle (H : X → Node) (p : s.Pt) : (Sim.fixed H).rel (oracle e p) ((H ∘ e) p) := rfl
theorem fixed_keygen (H : X → Node) (t : Half) :
    fixed H (keygen s e t) = (unif Node).map fun k => (keyI s (H ∘ e) k t, k) :=
  congrArg (unif Node).bind (funext fun k => by
    have : fixed H (key s (oracle e) k t) = _ := sim_key s (Sim.fixed H) (fixed_oracle H) k t
    exact (fixed_bind H (key s (oracle e) k t) _).trans (by rw [this, PMF.pure_bind]; rfl))
theorem pr_rom [Fintype X] (p : Prog X (fun _ => Node) Prop) :
    (rom X).Pr p = (mean (unif (X → Node)) fun H => mean (fixed H p) ind).toReal := by
  rw [Env.Pr, rom, Ladder.law_random, ← mean_ind_true, ← Common.mean_bind]
  exact congrArg (fun q => (mean q ind).toReal) ((Quantum.Textbook.randomFunction X Node Prop p).1)

/-- The table and the seeds. -/
abbrev Real (X : Type) (n : ℕ) := (X → Node) × (Fin n → Node)
/-- A game's code from states that a function st makes of the draw and a plain state. -/
theorem code_eq [Fintype X] {I Q τ W : Type} {R : Q → Type} (c : Quantum.Code I R α Unit (fun _ : X => Node) Prop)
    (A : I → Prog Q R α) (χ : PMF W) (g : W → Real X n → (x : Q) → τ → R x × τ) (pub : W → Real X n → I)
    (st : W → Real X n → τ → c.σ) (t₀ : τ) (out : W → α → τ → Real X n → Prop)
    (first : ∀ H, fixed H (c.first ()) = χ.bind fun w => (unif (Fin n → Node)).map fun σ => (pub w (H, σ), st w (H, σ) t₀))
    (step : ∀ w ω x t, fixed ω.1 (c.host x (st w ω t)) = .pure ((g w ω x t).1, st w ω (g w ω x t).2))
    (last : ∀ w ω a t, fixed ω.1 (c.last a (st w ω t)) = .pure (out w a t ω)) :
    (rom X).Pr (c.run A ()) = (mean χ fun w => View.chance (g w) (pub w) t₀ A (out w)).toReal := by
  simp only [pr_rom, View.chance, mean_unif_prod]
  rw [mean_comm χ]
  refine congrArg _ (mean_congr _ fun H _ => ?_)
  rw [Quantum.Code.run, fixed_bind, first, Common.mean_bind, Common.mean_bind]
  refine mean_congr _ fun w _ => (mean_map ..).trans (mean_congr _ fun σ _ => ?_)
  dsimp only
  generalize A (pub w (H, σ)) = p
  clear first
  induction p generalizing t₀ with
  | ret a => exact (congrArg (mean · ind) (last w (H, σ) a t₀)).trans (mean_pure ..)
  | draw p k ih => exact (Common.mean_bind ..).trans (mean_congr _ fun b _ => ih b t₀)
  | ask x k ih =>
    rw [val_ask, ← ih]
    show mean (fixed H (((c.host x (st w (H, σ) t₀)).bind _).bind _)) _ = _
    rw [Law.bind_assoc, ← bind_eq, fixed_bind, step w (H, σ), PMF.pure_bind]; rfl

variable (e) (χ : PMF (Fin n → Half)) (corrupt : Bool) (salt : Fin n → Half)
local notation "S" => system s e χ corrupt
/-- A host that keeps the log of requests. -/
def host (O : (S).Log → X → Node) (ans : (c : (S).Ask) → (S).Reply c) :
    (c : X ⊕ (S).Ask) → (S).Log → Two (fun _ => Node) (S).Reply c × (S).Log
  | .inl x, l => (O l x, l)
  | .inr c, l => (ans c, ⟨c, ans c⟩ :: l)
def pubI (g : s.Pt → Node) (σ : Fin n → Node) (u : Fin n) : Key := keyI s g (σ u) (salt u)
def ansI (g : s.Pt → Node) (σ : Fin n → Node) : (c : (S).Ask) → (S).Reply c
  | .output a => evalI s g (σ a.1) (pubI salt g σ a.1) a.2.1 a.2.2
  | .act (.prove u x _) => (proveI s g (σ u) (pubI salt g σ u) x.1 x.2, ())
  | .act (.corrupt u) => if corrupt then some (σ u) else none
  | .peek p => p.elim
abbrev realHost (ω : Real X n) := host e χ corrupt (fun _ => ω.1) (ansI e χ corrupt salt (ω.1 ∘ e) ω.2)
abbrev realPub (ω : Real X n) := pubI salt (ω.1 ∘ e) ω.2
/-- The chance of out in the real game under the given salts. -/
abbrev realChance [Fintype X] (A : (S).Player α) (out : α → (S).Log → Real X n → Prop) : ℝ≥0∞ :=
  View.chance (realHost e χ corrupt salt) (realPub e salt) [] A out
abbrev keys (ω : Real X n) : (S).σ := fun u => (ω.2 u, ω.2 u)
theorem fixed_start (H : X → Node) (f : (S).Pub × (S).σ → β) : fixed H (f <$> (S).start) =
    χ.bind fun salt => (unif (Fin n → Node)).map fun σ => f (realPub e salt (H, σ), keys e χ corrupt (H, σ)) := by
  refine (fixed_map ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun salt => ?_)))
  refine (congrArg (PMF.map f) ((fixed_map ..).trans (congrArg (PMF.map _)
    (fixed_each H (unif Node) _ _ fun u => fixed_keygen H (salt u))))).trans ?_
  rw [← unif_pi, PMF.map_comp, PMF.map_comp]; rfl
theorem fixed_eval (H : X → Node) (k pk c m) : fixed H (eval s (oracle e) k pk c m) = .pure (evalI s (H ∘ e) k pk c m) :=
  sim_eval s (Sim.fixed H) (fixed_oracle H) ..
theorem fixed_prove (H : X → Node) (k pk c m) : fixed H (prove s (oracle e) k pk c m) = .pure (proveI s (H ∘ e) k pk c m) :=
  sim_prove s (Sim.fixed H) (fixed_oracle H) ..
theorem fixed_verify (H : X → Node) (pk c m π) : fixed H (verify s (oracle e) pk c m π) = .pure (verifyI s (H ∘ e) pk c m π) :=
  sim_verify s (Sim.fixed H) (fixed_oracle H) ..
theorem fixed_output (ω : Real X n) (a) : fixed ω.1 ((S).output (realPub e salt ω) a (keys e χ corrupt ω)) =
    .pure (ansI e χ corrupt salt (ω.1 ∘ e) ω.2 (.output a)) := fixed_eval ..
theorem fixed_act (ω : Real X n) (a) : fixed ω.1 ((S).act (realPub e salt ω) a (keys e χ corrupt ω)) =
    .pure (ansI e χ corrupt salt (ω.1 ∘ e) ω.2 (.act a), keys e χ corrupt ω) := by
  cases a with
  | prove u x _ =>
    exact (fixed_map_pure _ (fixed_map_pure _ (fixed_prove ..))).trans
      (congrArg (fun k => PMF.pure (_, k)) (Function.update_eq_self u (keys e χ corrupt ω)))
  | corrupt u => rfl
theorem fixed_host (ω : Real X n) (x l) : fixed ω.1 ((S).host x (realPub e salt ω, keys e χ corrupt ω, l)) =
    .pure ((realHost e χ corrupt salt ω x l).1, realPub e salt ω, keys e χ corrupt ω, (realHost e χ corrupt salt ω x l).2) := by
  rcases x with x | a | a | p
  · rfl
  · exact fixed_map_pure _ (fixed_output ..)
  · exact fixed_map_pure _ (fixed_act ..)
  · exact p.elim
theorem chance_eq [Fintype X] (win : (S).Goal α) (A : (S).Player α) (out : (Fin n → Half) → α → (S).Log → Real X n → Prop)
    (last : ∀ salt (ω : Real X n) a l, fixed ω.1 (win a (realPub e salt ω, keys e χ corrupt ω, l)) = .pure (out salt a l ω)) :
    (S).chance (rom X) win A = (mean χ fun salt => realChance e χ corrupt salt A (out salt)).toReal :=
  code_eq ((S).game win) A χ _ _ (fun salt ω l => (realPub e salt ω, keys e χ corrupt ω, l)) [] out
    (fun H => fixed_start e χ corrupt H _) (fixed_host e χ corrupt) last
theorem real_eq [Fintype X] (A : (S).Player Prop) :
    (S).real (rom X) A = (mean χ fun salt => realChance e χ corrupt salt A fun a _ _ => a).toReal := by
  refine code_eq (S).bare A χ _ _ (fun salt ω _ => (realPub e salt ω, keys e χ corrupt ω)) [] _
    (fun H => fixed_start e χ corrupt H _) (fun salt ω x l => ?_) fun _ _ _ _ => rfl
  rcases x with x | a | a | p
  · rfl
  · exact fixed_map_pure _ (fixed_output ..)
  · exact fixed_map_pure _ (fixed_act ..)
  · exact p.elim
end Vrf.Hash.OneInput

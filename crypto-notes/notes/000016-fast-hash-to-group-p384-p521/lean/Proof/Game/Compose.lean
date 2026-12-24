import Spec.Composition
import Proof.Game.Sampler

/-! # The composition theorem for single-stage games -/
namespace HashToGroup.Game
open Function
set_option linter.unusedSectionVars false

section Programs
variable {Q Q' α β γ σ τ : Type} {A : Q → Type} {A' : Q' → Type}

theorem run_bind (O : Oracle Q A σ) (P : Prog Q A α) (f : α → Prog Q A β) (s : σ) :
    (P.bind f).run O s = (P.run O s).bind fun r => (f r.1).run O r.2 := by
  induction P generalizing s <;> simp_all [Prog.bind, Prog.run]

theorem run_via (O : Oracle Q' A' σ) (g : (q : Q) → τ → Prog Q' A' (A q × τ)) (P : Prog Q A α) (t : τ) (s : σ) :
    (P.via g t).run O s = (P.run (fun q (u : τ × σ) => ((g q u.1).run O u.2).map fun r => (r.1.1, r.1.2, r.2))
      (t, s)).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction P generalizing t s <;>
    simp_all [Prog.via, Prog.run, run_bind, PMF.pure_map, PMF.map_bind, PMF.bind_map, comp_def]

theorem run_rename (O : Oracle Q' A' σ) (e : Q → Q') (back : (q : Q) → A' (e q) → A q) (P : Prog Q A α) (s : σ) :
    (P.rename e back).run O s = P.run (fun q s => (O (e q) s).map fun r => (back q r.1, r.2)) s := by
  induction P generalizing s <;> simp_all [Prog.rename, Prog.run, PMF.bind_map, comp_def]

/-- An oracle may be run on an image of its state. -/
theorem run_state (O : Oracle Q A σ) (O' : Oracle Q A τ) (φ : σ → τ)
    (h : ∀ q s, O' q (φ s) = (O q s).map fun r => (r.1, φ r.2)) (P : Prog Q A α) (s : σ) :
    P.run O' (φ s) = (P.run O s).map fun r => (r.1, φ r.2) := by
  induction P generalizing s <;> simp_all [Prog.run, PMF.pure_map, PMF.map_bind, PMF.bind_map, comp_def]

theorem out_state (O : Oracle Q A σ) (O' : Oracle Q A τ) (φ : σ → τ)
    (h : ∀ q s, O' q (φ s) = (O q s).map fun r => (r.1, φ r.2)) (P : Prog Q A α) (s : σ) :
    P.out O' (φ s) = P.out O s := by
  rw [Prog.out, run_state O O' φ h, PMF.map_comp]; rfl

theorem bind_assoc (P : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (P.bind f).bind g = P.bind fun a => (f a).bind g := by
  induction P <;> simp_all [Prog.bind]

theorem rename_bind (e : Q → Q') (back : (q : Q) → A' (e q) → A q) (P : Prog Q A α) (f : α → Prog Q A β) :
    (P.bind f).rename e back = (P.rename e back).bind fun a => (f a).rename e back := by
  induction P <;> simp_all [Prog.bind, Prog.rename]

theorem asks_iff_cost (P : Prog Q A α) (n : ℕ) : P.Asks n ↔ P.Cost (fun _ => 1) n := by
  induction P generalizing n with
  | ret a => simp [Prog.Asks, Prog.Cost]
  | ask q k ih => cases n <;> simp [Prog.Asks, Prog.Cost, ih]
  | rand p k ih => simp [Prog.Asks, Prog.Cost, ih]

theorem Prog.Cost.mono {w w' : Q → ℕ} (hw : ∀ q, w' q ≤ w q) {P : Prog Q A α} {n n' : ℕ} (h : P.Cost w n)
    (hn : n ≤ n') : P.Cost w' n' := by
  induction P generalizing n n' with
  | ret a => trivial
  | ask q k ih => have := hw q; have := h.1; exact ⟨by omega, fun a => ih a (h.2 a) (by omega)⟩
  | rand p k ih => exact fun ω => ih ω (h ω) hn

theorem Prog.Cost.bind {w : Q → ℕ} {P : Prog Q A α} {f : α → Prog Q A β} {n m : ℕ} (h : P.Cost w n)
    (hf : ∀ a, (f a).Cost w m) : (P.bind f).Cost w (n + m) := by
  induction P generalizing n with
  | ret a => exact (hf a).mono (fun _ => le_rfl) (by omega)
  | ask q k ih =>
    have := h.1
    exact ⟨by omega, fun a => (ih a (h.2 a)).mono (fun _ => le_rfl) (by omega)⟩
  | rand p k ih => exact fun ω => ih ω (h ω)

theorem Prog.Cost.scale {w : Q → ℕ} (c : ℕ) {P : Prog Q A α} {n : ℕ} (h : P.Cost w n) :
    P.Cost (fun q => c * w q) (c * n) := by
  induction P generalizing n with
  | ret a => trivial
  | ask q k ih => exact ⟨Nat.mul_le_mul_left c h.1, fun a => by rw [← Nat.mul_sub]; exact ih a (h.2 a)⟩
  | rand p k ih => exact fun ω => ih ω (h ω)

theorem Prog.Cost.rename {w : Q → ℕ} {w' : Q' → ℕ} {e : Q → Q'} (back : (q : Q) → A' (e q) → A q)
    (hw : ∀ q, w' (e q) = w q) {P : Prog Q A α} {n : ℕ} (h : P.Cost w n) : (P.rename e back).Cost w' n := by
  induction P generalizing n with
  | ret a => trivial
  | ask q k ih => exact ⟨hw q ▸ h.1, fun a => ih _ (hw q ▸ h.2 _)⟩
  | rand p k ih => exact fun ω => ih ω (h ω)

theorem Prog.Cost.via {w : Q → ℕ} {w' : Q' → ℕ} {g : (q : Q) → σ → Prog Q' A' (A q × σ)}
    (hg : ∀ q s, (g q s).Cost w' (w q)) {P : Prog Q A α} {n : ℕ} (h : P.Cost w n) (s : σ) :
    (P.via g s).Cost w' n := by
  induction P generalizing n s with
  | ret a => trivial
  | ask q k ih =>
    have := h.1
    exact ((hg q s).bind fun r => ih r.1 (h.2 r.1) r.2).mono (fun _ => le_rfl) (by omega)
  | rand p k ih => exact fun ω => ih ω (h ω) s

end Programs

variable {C M X Y Z : Type} {R : C → Type}

/-- The game with the adversary in it, over any oracle with two interfaces. -/
theorem out_against {σ} (G : SecurityGame R M Z) (A : Adversary R M X) (O : Oracle (M ⊕ M) (Answer M X Z) σ) (s : σ) :
    (against G A).out O s = G.out (σ := A.State × σ) (fun
      | .inl c, u => ((A.step c u.1).run (fun m => O (.inl m)) u.2).map fun r => (r.1.1, r.1.2, r.2)
      | .inr m, u => (O (.inr m) u.2).map fun r => (r.1, u.1, r.2)) (A.init, s) := by
  simp only [Prog.out, against, run_bind, run_via, Prog.run, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
  refine congrArg₂ PMF.bind (congrFun (congrArg (fun O => G.run O) (funext₂ fun q u => ?_)) _) rfl
  cases q with
  | inl c =>
    rw [Adversary.serve, run_rename]
    congr 2
    funext m s
    exact PMF.map_id _
  | inr m => simp only [Adversary.serve, Prog.run, PMF.map_bind, PMF.pure_map]; rfl

/-- The count of oracle calls. If the simulator asks at most c questions a step, each question of A becomes
at most c questions of the composed adversary, and the questions of the game stay as they are. -/
theorem compose_cost {G : SecurityGame R M Z} {A : Adversary R M X} {S : Simulator M X Y} {a b c n : ℕ}
    (hS : ∀ m s, (S.step m s).Asks c) (h : (against G A).Cost (weights (a * c) b) n) :
    (against G (A.compose S)).Cost (weights a b) n := by
  have inner {α : Type} (P : Prog M (fun _ => X) α) (k : α → Prog (M ⊕ M) (Answer M X Z) Bool)
      (k' : α × S.State → Prog (M ⊕ M) (Answer M Y Z) Bool)
      (hk : ∀ r n, (k r.1).Cost (weights (a * c) b) n → (k' r).Cost (weights a b) n) (s n)
      (h : ((P.rename .inl fun _ x => x).bind k).Cost (weights (a * c) b) n) :
      (((P.via S.step s).rename .inl fun _ y => y).bind k').Cost (weights a b) n := by
    induction P generalizing s n with
    | ret x => exact hk (x, s) n h
    | rand p j ih => exact fun ω => ih ω s n (h ω)
    | ask m j ih =>
      have h1 : a * c ≤ n := h.1
      simp only [Prog.via, rename_bind, bind_assoc]
      refine (((((asks_iff_cost _ _).1 (hS m s)).scale a).rename _ fun _ => (Nat.mul_one a).symm).bind
        fun r => ih r.1 r.2 _ (h.2 r.1)).mono (fun _ => le_rfl) ?_
      simp only [weights]; omega
  suffices ∀ t s n, ((G.via A.serve t).bind fun r => .ret r.1).Cost (weights (a * c) b) n →
      ((G.via (A.compose S).serve (t, s)).bind fun r => .ret r.1).Cost (weights a b) n from this _ _ _ h
  clear h
  induction G with
  | ret x => exact fun _ _ _ _ => trivial
  | rand p k ih => exact fun t s n h ω => ih ω t s n (h ω)
  | ask q k ih =>
    intro t s n h
    cases q with
    | inr m => exact ⟨h.1, fun z => ih z t s _ (h.2 z)⟩
    | inl i =>
      have e : (A.compose S).serve (Z := Z) (.inl i) (t, s) = (((A.step i t).via S.step s).rename .inl
          fun _ y => y).bind fun r => .ret (r.1.1, r.1.2, r.2) := rename_bind ..
      simp only [Prog.via, bind_assoc] at h ⊢
      rw [e]; erw [bind_assoc]
      exact inner _ _ _ (fun r n h => ih r.1.1 r.1.2 r.2 n h) s n h

variable [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-- The answers of the construction read through out. -/
def readOut (out : Y → Z) : (q : M ⊕ M) → Answer M X Y q → Answer M X Z q
  | .inl _ => fun x => x
  | .inr _ => out

theorem out_rename {Q Q' α σ : Type} {A : Q → Type} {A' : Q' → Type} (O : Oracle Q' A' σ) (e : Q → Q')
    (back : (q : Q) → A' (e q) → A q) (P : Prog Q A α) (s : σ) :
    (P.rename e back).out O s = P.out (fun q s => (O (e q) s).map fun r => (back q r.1, r.2)) s := by
  rw [Prog.out, run_rename]; rfl

theorem win_real (f : X → Y) (out : Y → Z) (G : SecurityGame R M Z) (A : Adversary R M X) :
    win (out ∘ f) G A = ((against G A).rename id (readOut out)).accept (realWorld f) fun _ => none := by
  change pr (G.out _ _) = pr (Prog.out _ _ _)
  rw [out_rename, out_against]
  congr 2
  funext q ⟨s, T⟩
  cases q with
  | inl c =>
    simp only [gameWorld]
    congr 2
    funext m s
    exact (PMF.map_id _).symm
  | inr m => simp only [gameWorld, realWorld, id, PMF.map_comp]; rfl

theorem win_ideal (S : Simulator M X Y) (out : Y → Z) (G : SecurityGame R M Z) (A : Adversary R M X) :
    win out G (A.compose S)
      = ((against G A).rename id (readOut out)).accept (idealWorld S) (S.init, fun _ => none) := by
  change pr (G.out _ _) = pr (Prog.out _ _ _)
  rw [out_rename, out_against]
  refine congrArg pr (out_state _ _ (fun u : A.State × S.State × (M → Option Y) => ((u.1, u.2.1), u.2.2)) ?_ G
    (A.init, S.init, fun _ => none))
  rintro q ⟨t, s, T⟩
  cases q with
  | inl c =>
    simp only [gameWorld, Adversary.compose, run_bind, run_via, Prog.run, PMF.bind_map, PMF.map_bind,
      PMF.pure_map, PMF.map_comp, comp_def]
    refine congrArg₂ PMF.bind (congrFun (congrArg (fun O => (A.step c t).run O) (funext₂ fun m u => ?_)) _) rfl
    exact (PMF.map_id _).symm
  | inr m => simp only [gameWorld, idealWorld, id, PMF.map_comp]; rfl

/-- The composition theorem. A game that asks m ↦ out (f (h m)), played by an adversary that asks h, is won
within q ε as often as the same game on m ↦ out (F m), for a random oracle F to Y, by the adversary composed
with the simulator; q bounds the questions of game and adversary together. -/
theorem composition {f : X → Y} {S : Simulator M X Y} {ε : ℝ} (h : Indifferentiable f S ε) (out : Y → Z)
    (G : SecurityGame R M Z) (A : Adversary R M X) {q : ℕ} (hq : (against G A).Asks q) :
    |win (out ∘ f) G A - win out G (A.compose S)| ≤ q * ε := by
  rw [win_real, win_ideal]
  exact h q _ ((asks_iff_cost _ _).2 (((asks_iff_cost _ _).1 hq).rename (e := id) _ fun _ => rfl))

/-- The same with a simulator that asks at most one question a step: the ideal game has at most q questions too. -/
theorem composition_one {f : X → Y} {S : Simulator M X Y} {ε : ℝ} (h : Indifferentiable f S ε)
    (hS : ∀ m s, (S.step m s).Asks 1) (out : Y → Z) (G : SecurityGame R M Z) (A : Adversary R M X) {q : ℕ}
    (hq : (against G A).Asks q) :
    |win (out ∘ f) G A - win out G (A.compose S)| ≤ q * ε ∧ (against G (A.compose S)).Asks q :=
  ⟨composition h out G A hq, (asks_iff_cost _ _).2 <| (compose_cost (a := 1) (b := 1) hS
    (((asks_iff_cost _ _).1 hq).mono (by rintro (_ | _) <;> rfl) le_rfl)).mono (by rintro (_ | _) <;> rfl) le_rfl⟩

/-- A game that respects r is won as often on any two forms of the construction that r relates. -/
theorem win_congr {r : Z → Z → Prop} {c c' : X → Z} (h : ∀ x, r (c x) (c' x)) {G : SecurityGame R M Z}
    (hG : Respects r G) (A : Adversary R M X) : win c G A = win c' G A := by
  suffices ∀ u, G.out (gameWorld c A) u = G.out (gameWorld c' A) u from congrArg pr (this _)
  induction G with
  | ret a => intro u; simp only [out_ret]
  | rand p k ih => intro u; simp only [out_rand]; exact congrArg _ (funext fun ω => ih ω (hG ω) u)
  | ask q k ih =>
    rintro ⟨s, T⟩
    cases q with
    | inl i => simp only [out_ask, gameWorld]; exact congrArg _ (funext fun a => ih _ (hG _) _)
    | inr m =>
      simp only [out_ask, gameWorld, PMF.bind_map, comp_def]
      exact congrArg _ (funext fun a => by rw [ih _ (hG.2 _), hG.1 _ _ (h a.1)])

end HashToGroup.Game

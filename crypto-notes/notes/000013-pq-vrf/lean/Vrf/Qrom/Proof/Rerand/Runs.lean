import Vrf.Qrom.Proof.Rerand.Close
import Quantum.Lift.Proof.Serve
/-! # Runs that answer each point from one cell, with one bit of state -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Function Reset
open Puncture (tab)
open scoped ENNReal
variable {Q X P P' α β σ : Type} {R : Q → Type} {RA : Ask X → Type} {S : Regs}

def Ask.point : Ask X → X | .hash x | .request x => x
abbrev Asks (R : Q → Type) (RA : Ask X → Type) := Prog (Q ⊕ Ask X) (Two R RA)
variable (rd : (c : Ask X) → P → RA c) (up : Ask X → P → Prop → Prop) (fin : Prop → Prop → Prop)
def host : (c : Q ⊕ Ask X) → Prop → On R X P (Two R RA c × Prop)
  | .inl y, s => .ask (.inl y) fun r => .ret (r, s)
  | .inr c, s => .ask (.inr c.point) fun u => .ret (rd c u, up c u s)
def run (p : Asks R RA Prop) (s : Prop) : On R X P Prop := (p.serve (host rd up) s).bind fun r => .ret (fin r.1 r.2)
theorem run_mapped (m : X → P' → P) (p : Asks R RA Prop) (s) : (run rd up fin p s).via (mapped m) =
    run (fun c u => rd c (m c.point u)) (fun c u => up c (m c.point u)) fin p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask c k ih => rcases c with y | c <;> exact congrArg (Prog.ask _) (funext fun r => ih _ _)
theorem pr_mapped (E : Env Q R) (ν : X → PMF P') (m : X → P' → P) (p : Asks R RA Prop) (s) :
    E.Pr (aside ν (run (fun c u => rd c (m c.point u)) (fun c u => up c (m c.point u)) fin p s)) =
      E.Pr (aside (fun x => (ν x).map (m x)) (run rd up fin p s)) := by
  rw [← run_mapped, pr_same E (same_mapped _ _ _)]
/-- A verdict that ignores the bit ignores how it is kept. -/
theorem run_plain (up' : Ask X → P → Prop → Prop) (p : Asks R RA Prop) (s s') :
    run rd up (fun a _ => a) p s = run rd up' (fun a _ => a) p s' := by
  induction p generalizing s s' with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s s')
  | ask c k ih => rcases c with y | c <;> exact congrArg (Prog.ask _) (funext fun r => ih _ _ _)
theorem run_via (k : (c : Q ⊕ Ask X) → On R X P (Two R RA c)) (h₁ : ∀ y, k (.inl y) = .ask (.inl y) .ret)
    (h₂ : ∀ c, k (.inr c) = .ask (.inr c.point) fun u => .ret (rd c u)) (p : Asks R RA Prop) (s) :
    p.via k = run rd up (fun a _ => a) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask c f ih =>
    rcases c with y | c
    · rw [Prog.via, h₁]; exact congrArg (Prog.ask _) (funext fun r => ih _ _)
    · rw [Prog.via, h₂]; exact congrArg (Prog.ask _) (funext fun r => ih _ _)
theorem pr_or (E : Env Q R) (ν : X → PMF P) {f f₁ f₂ : Prop → Prop → Prop} (h : ∀ a s, f a s → f₁ a s ∨ f₂ a s) (p : Asks R RA Prop) (s) :
    E.Pr (aside ν (run rd up f p s)) ≤ E.Pr (aside ν (run rd up f₁ p s)) + E.Pr (aside ν (run rd up f₂ p s)) := by
  have e (f : Prop → Prop → Prop) : E.law (aside ν (run rd up f p s)) True =
      Common.mean (E.law (aside ν (p.serve (host rd up) s))) fun r => ind (f r.1 r.2) := by
    rw [run, show (fun r : Prop × Prop => (.ret (f r.1 r.2) : On R X P Prop)) = fun r => Quantum.up (.ret (f r.1 r.2)) from rfl,
      aside_bind_up, ← mean_ind_true]
    simp only [Env.law, lawWith_bind, lawWith, Common.mean_bind, Common.mean_map, mean_pure]
  simp only [Env.Pr, e]
  exact toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)
    ((mean_ind_mono _ fun r _ => h r.1 r.2).trans (mean_ind_or_le ..))

/-! ## On fixed tables -/
variable (E : Env Q R) (g : X → P)
def val (p : Asks R RA Prop) (s : Prop) (e : E.σ) : ℝ≥0∞ :=
  Quantum.mean (tab (V := fun _ => P) E g) (run rd up fin p s) e fun r => ind r.1
theorem val_ret (a s e) : val rd up fin E g (.ret a) s e = ind (fin a s) := Quantum.mean_ret ..
theorem val_draw (q : PMF β) (k s e) : val rd up fin E g (.draw q k) s e = ∑' b, q b * val rd up fin E g (k b) s e :=
  Quantum.mean_draw ..
theorem val_left (y k s e) : val rd up fin E g (.ask (.inl y) k) s e = ∑' r, E.answer y e r * val rd up fin E g (k r.1) s r.2 :=
  Quantum.mean_ask ..
theorem val_right (c k s e) : val rd up fin E g (.ask (.inr c) k) s e =
    val rd up fin E g (k (rd c (g c.point))) (up c (g c.point) s) e := (Quantum.mean_ask ..).trans (tsum_pure_mul' ..)
theorem val_le_one (p s e) : val rd up fin E g p s e ≤ 1 := Quantum.mean_le _ _ _ fun _ => ind_le_one _
theorem val_flagged {v : Prop} (hu : ∀ c u s, s → up c u s) (hf : ∀ a s, s → (fin a s ↔ v)) (p : Asks R RA Prop) {s : Prop} (hs : s) (e) :
    val rd up fin E g p s e = ind v := by
  induction p generalizing s e with
  | ret a => rw [val_ret, ind_congr (hf a s hs)]
  | draw q k ih => simp only [val_draw, ih _ hs, psum_const]
  | ask c k ih =>
    rcases c with y | c
    · simp only [val_left, ih _ hs, psum_const]
    · rw [val_right, ih _ (hu _ _ _ hs)]
/-- Until the bit is set the two runs agree, and then the second says `v`. -/
theorem val_until {v : Prop} (rd' : (c : Ask X) → P → RA c) (hu : ∀ c u s, s → up c u s) (hf : ∀ a s, s → (fin a s ↔ v))
    (hf' : ∀ a s, ¬ s → (fin a s ↔ a)) (h : ∀ c s, up c (g c.point) s ∨ rd' c (g c.point) = rd c (g c.point))
    (p : Asks R RA Prop) (s e) : let x := val rd' up (fun a _ => a) E g p s e; let y := val rd up fin E g p s e
    (v → x ≤ y) ∧ (¬ v → y ≤ x) := by
  have stop (p : Asks R RA Prop) (s s' e) (p') (hs : s) : let x := val rd' up (fun a _ => a) E g p' s' e
      let y := val rd up fin E g p s e; (v → x ≤ y) ∧ (¬ v → y ≤ x) := by
    simp only [val_flagged rd up fin E g hu hf p hs]
    exact ⟨fun h => ind_pos h ▸ val_le_one .., fun h => ind_neg h ▸ zero_le⟩
  induction p generalizing s e with
  | ret a =>
    by_cases hs : s
    · exact stop _ _ _ _ _ hs
    · simp only [val_ret, ind_congr (hf' a s hs), le_refl, implies_true, and_self]
  | draw q k ih => simp only [val_draw]; exact ⟨fun h => wsum_le fun b _ => (ih b s e).1 h, fun h => wsum_le fun b _ => (ih b s e).2 h⟩
  | ask c k ih =>
    rcases c with y | c
    · simp only [val_left]; exact ⟨fun h => wsum_le fun r _ => (ih _ s _).1 h, fun h => wsum_le fun r _ => (ih _ s _).2 h⟩
    · simp only [val_right]
      rcases h c s with a | a
      · exact stop _ _ _ _ _ a
      · rw [a]; exact ih _ _ e

/-! ## Around a quantum player -/
/-- A host that answers each call by one call keeps live counts of classical calls. -/
theorem live_one {G : Type} {RG : G → Type} {Q' : Type} {R' : Q' → Type} {h : (x : G) → σ → Prog Q' R' (RG x × σ)}
    {last : α → σ → β} {c : G → Bool} {c' : Q' → Bool} (one : ∀ x s, ∃ (y : Q') (f : R' y → RG x × σ), h x s = .ask y (fun r => .ret (f r)) ∧ c' y = c x)
    {t : Tree S G RG α} {o ok q d m ψ n} (ht : t.Caps o ok q d m) (st : ∀ f, ok f → Stays h f) (u : t.Live c ψ n) (s) :
    (t.serve h (fun a s => .ret (last a s)) s).Live c' ψ n := by
  induction t generalizing q d m ψ n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) (u b hb) s
  | ask x k ih =>
    obtain ⟨y, f, e, hc⟩ := one x s
    rw [Tree.serve, e]
    exact ⟨hc ▸ u.1, fun r => hc ▸ ih _ (ht.2 _) (u.2 _) _⟩
  | act m op k ih => exact fun i hi => ih i (ht.2 i) (u i hi) s
  | layer l f k ih =>
    have v := Live.serve (Live.imp u fun v hv => ih ht.2.2.2 hv s) h s
    rw [serve_every fun x => st _ (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem counted_live {G : Type} {RG : G → Type} {a c : G → Bool} {t : Tree S G RG Prop} {ψ o j q d m n} {p : Prog G RG Prop}
    (hψ : Quantum.mass ψ = 1) (ht : t.Caps o (Reads a c · j) q d m) (u : t.Live c ψ n) (e : Same p (t.shadow ψ)) :
    Counted a c j q d n p :=
  have cut := Log.cutOff _ _ _ _ t _ False ψ n _ _ q d m u ht
  counted_tree hψ cut.2.2 (e.trans (same_of_alike cut.1).symm)
theorem counted_one {G : Type} {RG : G → Type} {Q' : Type} {R' : Q' → Type} {h : (x : G) → σ → Prog Q' R' (RG x × σ)}
    {last : Prop → σ → Prop} {a c : G → Bool} {a' c' : Q' → Bool}
    (one : ∀ x s, ∃ (y : Q') (f : R' y → RG x × σ), h x s = .ask y (fun r => .ret (f r)) ∧ c' y = c x)
    (pw : ∀ x s, a x → ∃ g, Reads a' c' g (if c x then 1 else 0) ∧ h x s = (·, s) <$> g) {p : Prog G RG Prop} {j q d n}
    (u : Counted a c j q d n p) (s) : Counted a' c' j q d n ((p.serve h s).bind fun r => .ret (last r.1 r.2)) := by
  obtain ⟨B, m, e⟩ := u
  exact counted_live m.1 (caps_serve _ (m.2 ()) (fun f s v => mul_one j ▸ (v.served pw).2 s) s)
    (live_one one (m.2 ()) (fun f v => (v.served pw).1) (Lifting.live_of_caps (m.2 ()) _) s)
    (((e.serve h s).bind fun _ => .refl _).trans
      (same_of_alike (shadow_serve (fun a s => .ret (last a s)) (m.2 ()) (fun f v => (v.served pw).1) _ s)))
theorem close_run {E : Env Q R} {a : Q → Bool} (hE : Tabled E a) {o : Q ⊕ Ask X → Bool} (ho : ∀ y, o (.inl y) = a y)
    (hu : ∀ c u s, o (.inr c) → up c u s = s) {p : Asks R RA Prop} {j q d c} (hp : Counted o Sum.isRight j q d c p)
    (ν ν' : X → PMF P) {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ x, excess (ν x) (ν' x) ≤ .ofReal ε) (s) :
    |E.Pr (aside ν (run rd up fin p s)) - E.Pr (aside ν' (run rd up fin p s))| ≤ loss j q d c ε := by
  refine close hE (counted_one ?_ ?_ hp s) ν ν' h0 h
  · rintro (y | c) s <;> exact ⟨_, _, rfl, rfl⟩
  · rintro (y | c) s hx
    · exact ⟨.ask (.inl y) .ret, ⟨(ho y).symm.trans hx, le_rfl, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inr c.point) fun u => .ret (rd c u), ⟨rfl, le_rfl, fun _ => trivial⟩, by simp only [host, hu c _ s hx]; rfl⟩
end Vrf.Qrom.Rerand

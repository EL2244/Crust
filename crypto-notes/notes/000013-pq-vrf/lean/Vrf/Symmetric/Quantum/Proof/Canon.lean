import Vrf.Symmetric.Quantum.Proof.Lift
import Vrf.Symmetric.Proof.SimReal
/-! # The teller's code at fixed tables, and the two ideal games -/
noncomputable section
namespace Vrf.Symmetric.Told
open Classical Vrf.Core Function Vrf.Math
open Vole (Bits Probe)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
variable {G Z Q Q' α σ : Type} {RG : G → Type} {V : Z → Type} {A : Q → Type} {A' : Q' → Type} (D : Told RG V)

theorem serve_at {h : (x : Q) → σ → Prog Q' A' (A x × σ)} {s : σ} {f : (x : Q) → Prog Q' A' (A x)} (e : ∀ x, h x s = (·, s) <$> f x)
    (p : Prog Q A α) : p.serve h s = (·, s) <$> p.via f := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ l k ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, ih, _root_.map_bind]
  | hc x k ih => simp only [serve_seq, serve_call, via_bind, via_call, e, bind_map_left, ih, _root_.map_bind]
theorem fixed_via_congr {Q₀ : Type} {A₀ : Q₀ → Type} {g : (x : Q) → A x} {g' : (x : Q') → A' x} {f : (x : Q₀) → Prog Q A (A₀ x)}
    {f' : (x : Q₀) → Prog Q' A' (A₀ x)} (e : ∀ x, fixed g (f x) = fixed g' (f' x)) (p : Prog Q₀ A₀ α) :
    fixed g (p.via f) = fixed g' (p.via f') := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ l k ih => simp only [via_bind, via_sample, fixed_seq, fixed_sample, ih]
  | hc x k ih => simp only [via_bind, via_call, fixed_seq, e, ih]
abbrev St := D.F.PK × D.F.D × D.Kept
variable (up : (c : G ⊕ Z) → Prog Q A (Two RG V c)) (test : Bits D.S.Label → Prog Q A (Option D.F.Key)) (out : D.F.In → Prog Q A (Option D.F.Val))
/-- The teller's answers, from any source of oracles, tests and values. -/
def host : (c : (G ⊕ Z) ⊕ D.values.Ask) → D.St → Prog Q A (Two (Two RG V) D.values.Reply c × D.St)
  | .inl c, s => (·, s) <$> D.oracle up test c s.2.2
  | .inr (.output e), s => (·, s) <$> out e.2
  | .inr (.act (.prove _ x _)), s => do
    let y ← out x
    (fun r => (r.1, s.1, s.2.1, r.2)) <$> D.proof up test s.1 s.2.1 x (y.getD D.y₀) s.2.2
  | .inr (.act (.corrupt _)), s => pure (none, s)
  | .inr (.peek p), _ => p.elim
variable {up test out} {g₁ : (x : Q) → A x} {f : (x : Q') → Prog Q A (A' x)} {up' : (c : G ⊕ Z) → Prog Q' A' (Two RG V c)} 
  {test' : Bits D.S.Label → Prog Q' A' (Option D.F.Key)} {out' : D.F.In → Prog Q' A' (Option D.F.Val)}
  {g : (c : G ⊕ Z) → Two RG V c} {τ : Bits D.S.Label → Option D.F.Key} {v : D.F.In → D.F.Val}
  (hu : ∀ c, fixed g₁ ((up' c).via f) = .pure (g c)) (ht : ∀ δ, fixed g₁ ((test' δ).via f) = .pure (τ δ))
include hu ht
theorem answer_eq (c) : fixed g₁ ((D.answer up' test' c).via f) = fixed g (D.answer call (fun δ => pure (τ δ)) c) := by
  cases c with
  | other c => exact hu _
  | hash z => exact hu _
  | said s => rfl
  | test s δ =>
    simp only [answer, via_bind, fixed_seq, ht, PMF.pure_bind, fixed_pure]
    cases τ δ with
    | none => rfl
    | some k => simp only [Option.elim_some, via_map, fixed_map, via_via]; exact congrArg _ (fixed_via_congr (g' := g) (f' := call) (fun c => hu c) _)
theorem oracle_eq (c l) : fixed g₁ ((D.oracle up' test' c l).via f) = fixed g (D.oracle call (fun δ => pure (τ δ)) c l) := by
  cases c
  exacts [hu _, (congrArg _ (via_via ..)).trans (fixed_via_congr (D.answer_eq hu ht) _)]
theorem proof_eq (pk d x y l) :
    fixed g₁ ((D.proof up' test' pk d x y l).via f) = fixed g (D.proof call (fun δ => pure (τ δ)) pk d x y l) := by
  simp only [proof, via_bind, via_map, fixed_seq, fixed_map, via_via]
  rw [fixed_via_congr (g' := g) (f' := call) (fun c => hu c)]
  exact congrArg _ (funext fun t => congrArg _ (fixed_via_congr (D.answer_eq hu ht) _))
omit hu ht
variable (g τ v) in
abbrev canon := D.host call (fun δ => pure (τ δ)) fun x => (pure (some (v x)) : World RG V _)
include hu ht in
theorem host_eq (ho : ∀ x, fixed g₁ ((out' x).via f) = .pure (some (v x))) (c s) :
    fixed g₁ ((D.host up' test' out' c s).via f) = fixed g (D.canon τ v c s) := by
  rcases c with c | e | (_ | _) | p
  · simp only [canon, host, via_map, fixed_map, D.oracle_eq hu ht]
  · simp only [canon, host, via_map, fixed_map, ho, fixed_pure]
  · simp only [canon, host, via_map, via_bind, fixed_seq, fixed_map, ho, fixed_pure, PMF.pure_bind, D.proof_eq hu ht]
  · rfl
  · exact p.elim
variable (B : D.values.Player Prop)
variable (τ v) in
/-- The run from pk. -/
def play (pk : D.F.PK) : World RG V Prop := do
  let d ← D.F.read pk; Prod.fst <$> (B fun _ => pk).serve (D.canon τ v) (pk, d, [])
/-- The teller, on any routines f that answer its calls from tables. -/
theorem teller_eq {f : (x : (G ⊕ Z) ⊕ D.F.keyed.tested.Ask) → Prog Q A (Two (Two RG V) D.F.keyed.tested.Reply x)}
    (hu : ∀ c, fixed g₁ (f (.inl c)) = .pure (g c)) (ht : ∀ δ, fixed g₁ (f (.inr (.peek δ))) = .pure (τ δ))
    (ho : ∀ x, fixed g₁ (f (.inr (.output x))) = .pure (some (v x))) (pk) :
    fixed g₁ ((D.teller.run B pk).via f) = fixed g (D.play τ v B pk) := by
  have e : D.teller.host = D.host (fun c => left (call c)) (fun δ => right (call (R := D.F.keyed.tested.Reply) (.peek δ)))
      fun x => right (call (R := D.F.keyed.tested.Reply) (.output x)) := by
    funext c s; rcases c with c | e | (_ | _) | p <;> rfl
  have r : fixed g₁ ((left (D.F.read pk)).via f) = fixed g (D.F.read pk) := by
    rw [left, via_via]; exact (fixed_via_congr (f' := call) (fun c => by rw [via_call]; exact hu c) _).trans (by rw [via_self])
  rw [Code.run, e, play]
  simp only [teller, via_bind, fixed_seq, LawfulMonad.bind_assoc, pure_bind, via_pure, via_serve, r]
  refine congrArg _ (funext fun d => .trans ?_ (fixed_seq ..).symm)
  refine Qrom.Normal.run_eq Eq (fun c s _ e φ φ' H => e ▸ ?_) (fun _ _ _ _ => rfl) _ rfl
  rw [D.host_eq (v := v) (fun c => by rw [left, via_via, via_call, via_call]; exact hu c) (fun δ => by rw [right, via_via, via_call, via_call]; exact ht δ)
    fun x => by rw [right, via_via, via_call, via_call]; exact ho x]
  exact congrArg _ (funext fun r => H _ _ _ rfl)

variable (ω : PMF D.F.PK) (η : PMF D.F.Val)
/-- The ideal owner, with its values in a table. -/
def drawnValues (g : (c : G ⊕ Z) → Two RG V c) : (c : (G ⊕ Z) ⊕ D.F.keyed.tested.Ask) →
    Prog D.F.In (fun _ => D.F.Val) (Two (Two RG V) D.F.keyed.tested.Reply c)
  | .inl c => pure (g c) | .inr (.output x) => some <$> call (R := fun _ => D.F.Val) x | .inr (.act a) => a.elim | .inr (.peek _) => pure none
theorem blank_eq (g) : fixed g (((D.F.keyed.blank ω).game fun _ => η).run (D.teller.run B) ()) =
    Qrom.Normal.drawn η (sample ω >>= fun pk => (D.teller.run B pk).via (D.drawnValues g)) := by
  refine Qrom.Normal.aside_drawn (e := Sum.elim Empty.elim id) (fun | .inl e => e.elim | .inr _ => id) ?_ ?_ fun t => ?_
  · rintro (a | a) (b | b) e <;> first | exact a.elim | exact b.elim | exact congrArg _ e
  · rintro (a | a); exacts [a.elim, PMF.map_id _]
  refine congrArg ω.bind (funext fun pk => ?_)
  have := serve_at (h := ((D.F.keyed.blank ω).game fun _ => η).host) (s := ((), []))
    (f := fun c => Prod.fst <$> ((D.F.keyed.blank ω).game fun _ => η).host c ((), [])) (by
    rintro (c | x | a | p) <;> first | rfl | exact a.elim) (D.teller.run B pk)
  have e := (congrArg (· >>= fun r => pure r.1) this).trans ((bind_map_left ..).trans (bind_pure _))
  refine (congrArg (fixed _) e).trans (fixed_via_congr (f' := D.drawnValues g) ?_ _)
  rintro ((c | c) | x | a | p) <;> first | rfl | exact a.elim
theorem sim_run (g) (t : D.F.In → D.F.Val) (g₁ : (c : (G ⊕ Z) ⊕ Empty ⊕ Fin 1 × D.F.In) → Two (Two RG V) (Two Nothing fun _ => D.F.Val) c)
    (h₁ : ∀ c, g₁ (.inl c) = g c) (h₂ : ∀ e, g₁ (.inr (.inr e)) = t e.2) :
    fixed g₁ ((codeOf ((D.sim ω).game fun _ => η)).run B ()) = ω.bind fun pk => fixed g (D.play (fun _ => none) t B pk) := by
  have hu (l c) : fixed g₁ ((D.sim ω).under l (left (left (call c)))) = .pure (g c) := congrArg PMF.pure (h₁ c)
  have r (pk) : fixed g₁ ((D.sim ω).under [] (left (left (D.F.read pk)))) = fixed g (D.F.read pk) := by
    rw [System.Sim.under, left, left, via_via, via_via]
    exact (fixed_via_congr (f' := call) (fun c => hu [] c) _).trans (by rw [via_self])
  refine congrArg ω.bind (funext fun pk => ?_)
  have e : ∀ k : _ → Prog _ _ Prop, fixed g₁ (((fun y : (Fin 1 → D.F.PK) × D.St => (y.1, y.2, ([] : List (D.values.Act × Bool)))) <$> (D.sim ω).under []
      (left (left (D.F.read pk)) >>= fun d => pure (fun _ => pk, pk, d, []))) >>= k) =
      (fixed g (D.F.read pk)).bind fun d => fixed g₁ (k (fun _ => pk, (pk, d, []), [])) := fun k => by
    rw [← r, System.Sim.under, System.Sim.under, via_bind]
    refine (fixed_seq ..).trans ((congrArg (PMF.bind · _) ((fixed_map ..).trans (congrArg _ (fixed_seq ..)))).trans ?_)
    simp only [via_pure, fixed_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext fun a => (PMF.bind_map ..).trans (PMF.pure_bind ..))
  refine (e _).trans (.trans (congrArg _ (funext fun d => (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm))) (fixed_seq ..).symm)
  refine Qrom.Normal.run_eq (fun s s' => s.1 = s') ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c ⟨s, l⟩ _ rfl φ φ' H
  rcases c with c | e | (⟨i, x, _⟩ | _) | p
  · simp only [System.Sim.game, sim, System.Sim.under, via_map, fixed_map, host, PMF.bind_map]
    erw [D.oracle_eq (g := g) (τ := fun _ => none) (hu l) fun _ => rfl, PMF.bind_map, PMF.bind_map, fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun r => H _ _ _ rfl)
  · exact (PMF.pure_bind ..).trans ((congrArg (fun y => φ (some y, s, l)) (h₂ e)).trans ((H _ _ _ rfl).trans (PMF.pure_bind ..).symm))
  · have o : System.Opened (S := D.values) ((.prove i x (), true) :: l) (i, x) :=
      ⟨_, List.suffix_rfl, .inr ⟨x, (), List.mem_cons_self, .inl rfl⟩⟩
    simp only [System.Sim.game, sim, System.Sim.under, via_map, via_bind, via_pure, pure_bind, fixed_seq, fixed_map, host, right, via_call, if_pos o,
      PMF.bind_map, PMF.bind_bind, fixed_pure, PMF.pure_bind, comp_def, fixed_call, h₂]
    erw [D.proof_eq (g := g) (τ := fun _ => none) (hu _) fun _ => rfl, PMF.bind_bind]
    simp only [PMF.pure_bind, canon, host, pure_bind, fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun r => (PMF.pure_bind ..).trans (H _ _ _ rfl))
  · exact (PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (PMF.pure_bind ..).symm)
  · exact p.elim
theorem sim_eq (g) : fixed g (((D.sim ω).game fun _ => η).run B ()) = fixed g (((D.F.keyed.blank ω).game fun _ => η).run (D.teller.run B) ()) := by
  rw [blank_eq]
  refine Qrom.Normal.aside_drawn (e := Sum.elim Empty.elim Prod.snd) (fun | .inl e => e.elim | .inr _ => id) ?_ ?_ fun t => ?_
  · rintro (a | a) (b | b) e <;> first | exact a.elim | exact b.elim | exact congrArg _ (Prod.ext (Subsingleton.elim ..) e)
  · rintro (a | a); exacts [a.elim, PMF.map_id _]
  refine (D.sim_run B ω η g t _ (fun _ => rfl) fun _ => rfl).trans (congrArg ω.bind (funext fun pk => .symm ?_))
  exact D.teller_eq B (g₁ := t) (f := D.drawnValues g) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) pk
end Vrf.Symmetric.Told

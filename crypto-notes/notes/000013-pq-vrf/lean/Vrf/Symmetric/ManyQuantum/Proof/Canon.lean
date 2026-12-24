import Vrf.Symmetric.ManyQuantum.Statement.Claims
import Vrf.Symmetric.Quantum.Proof.Named
import Vrf.Math.EachLaws
/-! # The teller's code at fixed tables, and the two ideal games -/
noncomputable section
namespace Vrf.Symmetric.Told
open Classical Vrf.Core Function Vrf.Math
open Vole (Bits Probe)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
variable {G Z Q Q' α σ : Type} {RG : G → Type} {V : Z → Type} {A : Q → Type} {A' : Q' → Type} {D : Told RG V} (X : D.Mimic) {m : ℕ}

variable (up : (c : G ⊕ Z) → Prog Q A (Two RG V c)) (test : Fin m × Bits D.S.Label → Prog Q A (Option D.F.Key))
  (out : Fin m × D.F.In → Prog Q A (Option D.F.Val))
/-- The teller's answers, from any source of oracles, tests and values. -/
def Mimic.answers : (c : (G ⊕ Z) ⊕ (D.crowd m).Ask) → X.State m → Prog Q A (Two (Two RG V) (D.crowd m).Reply c × X.State m)
  | .inl c, s => (·, s) <$> X.oracle up test s.1 c s.2.2
  | .inr (.output e), s => (·, s) <$> out e
  | .inr (.act (.prove i x _)), s => do
    let y ← out (i, x)
    (fun r => (r.1, s.1, s.2.1, r.2)) <$> X.proof up test s.1 s.2.1 (i, x) (y.getD D.y₀) s.2.2
  | .inr (.act (.corrupt _)), s => pure (none, s)
  | .inr (.peek p), _ => p.elim
variable {up test out} {g₁ : (x : Q) → A x} {f : (x : Q') → Prog Q A (A' x)} {up' : (c : G ⊕ Z) → Prog Q' A' (Two RG V c)}
  {test' : Fin m × Bits D.S.Label → Prog Q' A' (Option D.F.Key)} {out' : Fin m × D.F.In → Prog Q' A' (Option D.F.Val)}
  {g : (c : G ⊕ Z) → Two RG V c} {τ : Fin m × Bits D.S.Label → Option D.F.Key} {v : Fin m × D.F.In → D.F.Val}
  (hu : ∀ c, fixed g₁ ((up' c).via f) = .pure (g c)) (ht : ∀ δ, fixed g₁ ((test' δ).via f) = .pure (τ δ))
include hu ht
theorem reply_eq (pk c) : fixed g₁ ((reply up' test' pk c).via f) = fixed g (reply call (fun δ => pure (τ δ)) pk c) := by
  cases c with
  | test s δ =>
    simp only [reply]
    cases holder pk (D.back s).pk
    exacts [rfl, D.answer_eq hu (fun δ => ht (_, δ)) _]
  | other c => exact hu _
  | hash z => exact hu _
  | said s => rfl
theorem Mimic.oracle_eq (pk c l) : fixed g₁ ((X.oracle up' test' pk c l).via f) = fixed g (X.oracle call (fun δ => pure (τ δ)) pk c l) := by
  cases c
  exacts [hu _, (congrArg _ (via_via ..)).trans (fixed_via_congr (reply_eq hu ht pk) _)]
theorem Mimic.proof_eq (pk d e y l) :
    fixed g₁ ((X.proof up' test' pk d e y l).via f) = fixed g (X.proof call (fun δ => pure (τ δ)) pk d e y l) := by
  simp only [proof, via_bind, via_map, fixed_seq, fixed_map, via_via]
  rw [fixed_via_congr (g' := g) (f' := call) (fun c => hu c)]
  exact congrArg _ (funext fun t => congrArg _ (fixed_via_congr (reply_eq hu ht pk) _))
omit hu ht
variable (g τ v) in
abbrev Mimic.canon := X.answers call (fun δ => pure (τ δ)) fun e => (pure (some (v e)) : World RG V _)
include hu ht in
theorem Mimic.answers_eq (ho : ∀ x, fixed g₁ ((out' x).via f) = .pure (some (v x))) (c s) :
    fixed g₁ ((X.answers up' test' out' c s).via f) = fixed g (X.canon τ v c s) := by
  rcases c with c | e | (_ | _) | p
  · simp only [canon, answers, via_map, fixed_map, X.oracle_eq hu ht]
  · simp only [canon, answers, via_map, fixed_map, ho, fixed_pure]
  · simp only [canon, answers, via_map, via_bind, fixed_seq, fixed_map, ho, fixed_pure, PMF.pure_bind, X.proof_eq hu ht]
  · rfl
  · exact p.elim
variable (g) in
/-- What is read for all keys, at fixed tables. -/
def datas (pk : Fin m → D.F.PK) (i : Fin m) : D.F.D := D.F.data g (pk i)
variable (g) in
theorem fixed_reads (pk : Fin m → D.F.PK) : fixed g (reads pk) = .pure (datas g pk) := fixed_each_pure g _ _ fun _ => D.F.fixed_read ..
variable (B : (D.crowd m).Player α)
variable (τ v) in
/-- The run from pk. -/
def Mimic.play (pk : Fin m → D.F.PK) (d : Fin m → D.F.D) : World RG V α := Prod.fst <$> (B pk).serve (X.canon τ v) (pk, d, X.start)
variable (B : (D.crowd m).Player Prop)
/-- The teller, on any routines f that answer its calls from tables. -/
theorem Mimic.teller_eq {f : (x : (G ⊕ Z) ⊕ (D.F.keyed.testedAny m).Ask) → Prog Q A (Two (Two RG V) (D.F.keyed.testedAny m).Reply x)}
    (hu : ∀ c, fixed g₁ (f (.inl c)) = .pure (g c)) (ht : ∀ δ, fixed g₁ (f (.inr (.peek δ))) = .pure (τ δ))
    (ho : ∀ x, fixed g₁ (f (.inr (.output x))) = .pure (some (v x))) (pk) :
    fixed g₁ (((X.teller m).run B pk).via f) = fixed g (X.play τ v B pk (datas g pk)) := by
  have e : (X.teller m).host = X.answers (fun c => left (call c)) (fun δ => right (call (R := (D.F.keyed.testedAny m).Reply) (.peek δ)))
      fun x => right (call (R := (D.F.keyed.testedAny m).Reply) (.output x)) := by
    funext c s; rcases c with c | e | (_ | _) | p <;> rfl
  have r : fixed g₁ ((left (reads pk)).via f) = .pure (datas g pk) := by
    rw [left, via_via]; exact (fixed_via_congr (f' := call) (fun c => by rw [via_call]; exact hu c) _).trans (by rw [via_self, fixed_reads])
  rw [Code.run, e, play]
  simp only [teller, via_bind, fixed_seq, LawfulMonad.bind_assoc, pure_bind, via_pure, via_serve, r, PMF.pure_bind]
  refine .trans ?_ (fixed_seq ..).symm
  refine Qrom.Normal.run_eq Eq (fun c s _ e φ φ' H => e ▸ ?_) (fun _ _ _ _ => rfl) _ rfl
  rw [X.answers_eq (v := v) (fun c => by rw [left, via_via, via_call, via_call]; exact hu c) (fun δ => by rw [right, via_via, via_call, via_call]; exact ht δ)
    fun x => by rw [right, via_via, via_call, via_call]; exact ho x]
  exact congrArg _ (funext fun r => H _ _ _ rfl)

variable (ω : PMF D.F.PK) (η : PMF D.F.Val)
/-- The ideal owners, with their values in a table. -/
def drawnAny (g : (c : G ⊕ Z) → Two RG V c) : (c : (G ⊕ Z) ⊕ (D.F.keyed.testedAny m).Ask) →
    Prog (Fin m × D.F.In) (fun _ => D.F.Val) (Two (Two RG V) (D.F.keyed.testedAny m).Reply c)
  | .inl c => pure (g c) | .inr (.output x) => some <$> call (R := fun _ => D.F.Val) x | .inr (.act a) => a.elim | .inr (.peek _) => pure none
theorem blankAny_eq (g) (C : (D.F.keyed.testedAny m).Player Prop) : fixed g (((D.F.keyed.blankAny m ω).game fun _ => η).run C ()) =
    Qrom.Normal.drawn η (sample (each m fun _ => ω) >>= fun pk => (C pk).via (drawnAny g)) := by
  refine Qrom.Normal.aside_drawn (e := Sum.elim Empty.elim id) (fun | .inl e => e.elim | .inr _ => id) ?_ ?_ fun t => ?_
  · rintro (a | a) (b | b) e <;> first | exact a.elim | exact b.elim | exact congrArg _ e
  · rintro (a | a); exacts [a.elim, PMF.map_id _]
  refine congrArg (each m fun _ => ω).bind (funext fun pk => ?_)
  have := serve_at (h := ((D.F.keyed.blankAny m ω).game fun _ => η).host) (s := ((), []))
    (f := fun c => Prod.fst <$> ((D.F.keyed.blankAny m ω).game fun _ => η).host c ((), [])) (by
    rintro (c | x | a | p) <;> first | rfl | exact a.elim) (C pk)
  have e := (congrArg (· >>= fun r => pure r.1) this).trans ((bind_map_left ..).trans (bind_pure _))
  refine (congrArg (fixed _) e).trans (fixed_via_congr (f' := drawnAny g) ?_ _)
  rintro ((c | c) | x | a | p) <;> first | rfl | exact a.elim
abbrev Mimic.Full := X.State m × List ((D.crowd m).Act × Bool)
/-- The start of the simulator, from pk. -/
theorem Mimic.sim_start (g₁ : (c : (G ⊕ Z) ⊕ Empty ⊕ Fin m × D.F.In) → Two (Two RG V) (Two Nothing fun _ => D.F.Val) c)
    (h₁ : ∀ c, g₁ (.inl c) = g c) (pk) (k : _ → Prog _ _ Prop) :
    fixed g₁ (((fun y : (Fin m → D.F.PK) × X.State m => (y.1, y.2, ([] : List ((D.crowd m).Act × Bool)))) <$> (X.sim m ω).under []
      (left (left (reads pk)) >>= fun d => pure (pk, pk, d, X.start))) >>= k) = fixed g₁ (k (pk, (pk, datas g pk, X.start), [])) := by
  have r : fixed g₁ ((X.sim m ω).under [] (left (left (reads pk)))) = .pure (datas g pk) := by
    rw [System.Sim.under, left, left, via_via, via_via]
    exact (fixed_via_congr (g' := g) (f' := call) (fun c => by exact congrArg PMF.pure (h₁ c)) _).trans (by rw [via_self, fixed_reads])
  rw [System.Sim.under, via_bind]
  refine (fixed_seq ..).trans ((congrArg (PMF.bind · _) ((fixed_map ..).trans (congrArg _ ((fixed_seq ..).trans
    ((congrArg (PMF.bind · _) r).trans (PMF.pure_bind ..)))))).trans ?_)
  exact (PMF.bind_map ..).trans (PMF.pure_bind ..)
theorem Mimic.sim_run (g) (t : Fin m × D.F.In → D.F.Val) (g₁ : (c : (G ⊕ Z) ⊕ Empty ⊕ Fin m × D.F.In) → Two (Two RG V) (Two Nothing fun _ => D.F.Val) c)
    (h₁ : ∀ c, g₁ (.inl c) = g c) (h₂ : ∀ e, g₁ (.inr (.inr e)) = t e) :
    fixed g₁ ((codeOf ((X.sim m ω).game fun _ => η)).run B ()) =
      (each m fun _ => ω).bind fun pk => fixed g (X.play (fun _ => none) t B pk (datas g pk)) := by
  have hu (l c) : fixed g₁ ((X.sim m ω).under l (left (left (call c)))) = .pure (g c) := congrArg PMF.pure (h₁ c)
  refine congrArg (each m fun _ => ω).bind (funext fun pk => ?_)
  refine (X.sim_start ω g₁ h₁ pk _).trans ((fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm))
  refine Qrom.Normal.run_eq (fun s s' => s.1 = s') ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c ⟨s, l⟩ _ rfl φ φ' H
  rcases c with c | e | (⟨i, x, _⟩ | _) | p
  · simp only [System.Sim.game, sim, System.Sim.under, via_map, fixed_map, answers, PMF.bind_map]
    erw [X.oracle_eq (g := g) (τ := fun _ => none) (hu l) fun _ => rfl, PMF.bind_map, PMF.bind_map, fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun r => H _ _ _ rfl)
  · exact (PMF.pure_bind ..).trans ((congrArg (fun y => φ (some y, s, l)) (h₂ e)).trans ((H _ _ _ rfl).trans (PMF.pure_bind ..).symm))
  · have o : System.Opened (S := D.crowd m) ((.prove i x (), true) :: l) (i, x) :=
      ⟨_, List.suffix_rfl, .inr ⟨x, (), List.mem_cons_self, .inl rfl⟩⟩
    simp only [System.Sim.game, sim, System.Sim.under, via_map, via_bind, via_pure, pure_bind, fixed_seq, fixed_map, answers, right, via_call, if_pos o,
      PMF.bind_map, PMF.bind_bind, fixed_pure, PMF.pure_bind, comp_def, fixed_call, h₂]
    erw [X.proof_eq (g := g) (τ := fun _ => none) (hu _) fun _ => rfl, PMF.bind_bind]
    simp only [PMF.pure_bind, canon, answers, pure_bind, fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun r => (PMF.pure_bind ..).trans (H _ _ _ rfl))
  · exact (PMF.pure_bind ..).trans ((H _ _ _ rfl).trans (PMF.pure_bind ..).symm)
  · exact p.elim
theorem Mimic.sim_eq (g) : fixed g (((X.sim m ω).game fun _ => η).run B ()) =
    fixed g (((D.F.keyed.blankAny m ω).game fun _ => η).run ((X.teller m).run B) ()) := by
  rw [blankAny_eq]
  refine Qrom.Normal.aside_drawn (e := Sum.elim Empty.elim id) (fun | .inl e => e.elim | .inr _ => id) ?_ ?_ fun t => ?_
  · rintro (a | a) (b | b) e <;> first | exact a.elim | exact b.elim | exact congrArg _ e
  · rintro (a | a); exacts [a.elim, PMF.map_id _]
  refine (X.sim_run B ω η g t _ (fun _ => rfl) fun _ => rfl).trans (congrArg (each m fun _ => ω).bind (funext fun pk => .symm ?_))
  exact X.teller_eq B (g₁ := t) (f := drawnAny g) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) pk
end Vrf.Symmetric.Told

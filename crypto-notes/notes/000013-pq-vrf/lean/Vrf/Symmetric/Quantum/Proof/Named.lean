import Vrf.Symmetric.Quantum.Proof.Ascon
import Vrf.Symmetric.Statement.NamedQuantum
import Vrf.Symmetric.Proof.Loose
/-! # Names cost nothing against quantum queries -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Vole (Bits)
open Qrom (Counted Reads)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own rom)
variable {G Z α : Type} {RG : G → Type} {V : Z → Type}
theorem plain_via {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {p : Prog Q A α} {f : (x : Q) → Prog Q' A' (A x)} {c}
    (h : Law.Plain Qrom.all p c) (hf : ∀ x, Law.Plain Qrom.all (f x) 1) : Law.Plain Qrom.all (p.via f) c := by
  induction p generalizing c with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ((hf x).bind fun r => ih r (h.2.2 r)).mono (by have := h.2.1; omega)
namespace Frame
variable {W P K SK : Type} (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (gen : World RG V (F.PK × SK))
  (key : SK → F.Key) (prove : SK → F.St → W → Prog Z V (Option P))
abbrev one := (F.owned Γ SK gen key prove).system ((F.owned Γ SK gen key prove).lasting 1 false true)
/-- The owner's answers. -/
def owner (pk : F.PK) (s : SK) : (c : (G ⊕ Z) ⊕ (F.one Γ gen key prove).Ask) → World RG V (Two (Two RG V) (F.one Γ gen key prove).Reply c)
  | .inl c => call c
  | .inr (.output e) => some <$> F.keyed.value pk (key s) e.2
  | .inr (.act (.prove _ x _)) => do
    let y ← F.keyed.value pk (key s) x; let t ← F.stmt pk x y
    (fun π => (π.map (y, ·), ())) <$> own (prove s t (← left (F.witness t (key s))))
  | .inr (.act (.corrupt _)) => pure none
  | .inr (.peek p) => p.elim
theorem left_owner (pk s) (p : World RG V α) : (left p).via (F.owner Γ gen key prove pk s) = p := by
  rw [left, via_via]; exact (congrArg (p.via ·) (funext fun _ => via_call ..)).trans (via_self p)
theorem bare_run (B : (F.one Γ gen key prove).Player Prop) :
    (F.one Γ gen key prove).bare.run B () = gen >>= fun y => (B fun _ => y.1).via (F.owner Γ gen key prove y.1 y.2) := by
  have e (y : F.PK × SK) : (Fin.cons y Fin.elim0 : Fin 1 → F.PK × SK) = fun _ => y := funext fun i => by fin_cases i; rfl
  simp only [Code.run, System.bare, each_succ, bind_map_left, LawfulMonad.bind_assoc,
    show ∀ f : Fin 0 → World RG V (F.PK × SK), each 0 f = pure Fin.elim0 from fun _ => rfl, pure_bind, e]
  refine bind_congr fun y => ?_
  have := Told.serve_at (h := (F.one Γ gen key prove).bare.host) (s := (fun _ => y.1, fun _ => (y.2, y.2)))
    (f := F.owner Γ gen key prove y.1 y.2) ?_ (B fun _ => y.1)
  · exact (congrArg (· >>= fun r => pure r.1) this).trans ((bind_map_left ..).trans (bind_pure _))
  rintro (x | e | (⟨i, x, _⟩ | _) | p)
  · rfl
  · rfl
  · simp only [System.bare, owner, Functor.map_map, _root_.map_bind, map_pure, bind_pure_comp]
    rw [show update (fun _ : Fin 1 => (y.2, y.2)) i (y.2, y.2) = fun _ => (y.2, y.2) from update_eq_self i _]
  · rfl
  · exact p.elim
end Frame
namespace Told.Named
variable {D : Told RG V} [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) {ν : (z : Z) → PMF (V z)} {c : ℕ}
  (A : N.values.Player Prop) (ω : PMF D.F.PK) (η : PMF D.F.Val)
theorem plain_world (u : N.Ok ν c) (d x) : Law.Plain Qrom.all (N.world d x) (c + 1) := by
  rcases x with x | z
  · exact ⟨rfl, Nat.succ_pos _, fun _ => trivial⟩
  simp only [world, Subjects.world, Subjects.relay]
  cases N.J.get z
  exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, (plain_via (u.swap ..) fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩).bind
    fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩]
theorem still (u : N.Ok ν c) : (N.sim ω).Still (fun _ => η) (c + 1) := by
  refine ((systemPlayed _ Prop _ N.values (fun a _ => pure a) (fun _ => η) true).2.2.2.2 (N.sim ω) _).1 (fun x t => ⟨_, plain_via (N.plain_world u ..) ?_, rfl⟩) (·.elim)
  rintro (g | z)
  · exact ⟨rfl, one_pos, fun _ => trivial⟩
  refine Law.Plain.bind (b := 0) (Law.Plain.bind (a := 1) (b := 0) ?_ fun _ => trivial) fun _ => trivial
  unfold oracle Vole.Ops.Tells.query
  dsimp only
  split
  · trivial
  split <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
/-- The renamer's answers, as routines. -/
def relay (d : D.F.D) (c : (G ⊕ Z) ⊕ N.values.Ask) := Prod.fst <$> N.renamer.host c d
theorem host_eq (c d) : N.renamer.host c d = (·, d) <$> N.relay d c := by
  rcases c with c | i | (⟨i, t, _⟩ | i) | z <;> first | exact z.elim | simp only [relay, renamer, Functor.map_map]
theorem run_eq (k) : N.renamer.run A k = left (D.F.read (k 0)) >>= fun d => (A k).via (N.relay d) := by
  refine (bind_map_left ..).trans (bind_congr fun d => ?_)
  exact (congrArg (· >>= fun r => pure r.1) (serve_at (N.host_eq · d) (A k))).trans ((bind_map_left ..).trans (bind_pure _))
theorem real_eq (ok : D.Ok) (u : N.Ok ν c) {E : Env G RG} (hE : Tabled E Qrom.all) :
    N.values.real (rom E ν) A = D.values.real (rom E ν) (N.renamer.run A) := by
  have hS := steady_of_tabled (tabled_rom ν hE)
  let p : World RG V ((D.F.PK × D.SK) × D.F.D) := do
    let y ← D.F.keygen; let κ ← sample (unif D.C); ((y.1, D.join y.2 κ), ·) <$> D.F.read y.1
  let k (a : (D.F.PK × D.SK) × D.F.D) : World RG V Prop := (A fun _ => a.1.1).via (D.F.owner N.Γ D.gen D.key N.prove a.1.1 a.1.2)
  have e₁ : N.values.real (rom E ν) A = (rom E ν).Pr (p >>= k) := hS.eq fun g => by
    rw [Frame.bare_run]
    simp only [p, k, fixed_seq, fixed_map, PMF.bind_bind, ok.gen.fixed_eq, fixed_sample, fixed_pure, PMF.pure_bind, Frame.fixed_read, PMF.pure_map]
  have e₂ := ((looseWorlds G RG E hE).1 Z _ V N.J ν u.law).2 _ _ p (fun a => D.F.flips fun _ => pure a.2) k
    (Hop.calls_add (m := 0) (n := 0) ok.apart.1 fun _ _ _ => Law.calls_map.2 (ok.apart.2 _)) (fun a => D.F.noDraw_swap a.2) fun a g => by
      rw [Frame.val_swap]; exact flip_flip (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [e₁, Env.Pr, e₂]
  refine hS.eq fun g => ?_
  rw [Frame.bare_run]
  simp only [p, k, fixed_seq, fixed_map, PMF.bind_bind, ok.gen.fixed_eq, fixed_sample, fixed_pure, PMF.pure_bind, Frame.fixed_read, PMF.pure_map,
    run_eq, via_bind, via_via]
  refine congrArg _ (funext fun ⟨pk, x⟩ => congrArg _ (funext fun κ => ?_))
  erw [run_eq, via_bind, fixed_seq, Frame.left_owner, Frame.fixed_read, PMF.pure_bind, via_via]
  refine fixed_via_congr ?_ _
  rintro (c | i | (⟨i, t, _⟩ | i) | z)
  · simp only [Frame.owner, via_call, relay, renamer, Functor.map_map, id_map', Frame.left_owner]
  · simp only [Frame.owner, via_map, relay, renamer, Functor.map_map, id_map', right, via_call, Frame.left_world]
  · have s : fixed g (D.F.stmt pk t (D.F.v g pk x t)) = .pure (D.F.st g pk x t) := by
      simp only [Frame.stmt, fixed_seq, Frame.fixed_read, PMF.pure_bind, fixed_left, Vole.fixed_eq_val _ (D.F.plain.2.1 pk t),
        Vole.fixed_eq_val _ (D.F.plain.2.2.1 pk t _), fixed_pure]; rfl
    have s' (y) : (D.F.stmt pk t y).via (N.world (D.F.data g pk)) = D.F.stmt pk t y := by
      simp only [Frame.stmt, via_bind, Frame.left_world, via_pure,
        D.F.quiet_world N.J (m := Sum.isRight) (fun c h => by cases c; exacts [(nomatch h), rfl]) (ok.apart.2 pk) (D.F.plain.1 pk)]
    have r := (u.renames (D.join x κ) (fun s => Vole.val (fun c => g (.inl c)) (D.F.flips (fun _ => pure (D.F.data g pk)) s)) (D.F.st g pk x t)
      (D.F.wt g pk x t) ((congrFun (D.F.val_swap _ _) _).trans (flip_name (name := Stmt.name) (by exact fun _ => rfl) (fun _ => rfl) _))).fixed_eq
      fun z => g (.inr z)
    simp only [Frame.owner, relay, renamer, Functor.map_map, via_map, via_bind, right, via_call, fixed_map, fixed_seq, Frame.left_world, ok.key, s',
      Frame.fixed_value, PMF.pure_bind, s, Frame.fixed_wt, D.F.fixed_world N.J g (D.F.noDraw_swap _), r, PMF.map_bind, PMF.map_comp]
    rw [show fixed g (own (D.prove (D.join x κ) (D.F.st g pk x t) (D.F.wt g pk x t))) = _ from fixed_right ..]
    exact congrArg (PMF.map · _) (funext fun π => by cases π <;> rfl)
  · rfl
  · exact z.elim
abbrev State (D : Told RG V) := D.St × List (D.values.Act × Bool)
abbrev Below (D : Told RG V) := Prog ((G ⊕ Z) ⊕ Empty ⊕ Fin 1 × D.F.In) (Two (Two RG V) (Two Nothing fun _ => D.F.Val))
def plainHost (c) (s : State D) : Below D (Two (Two RG V) D.values.Reply c × State D) := ((D.sim ω).game fun _ => η).host c s
def namedHost (c) (s : State D) : Below D (Two (Two RG V) N.values.Reply c × State D) := ((N.sim ω).game fun _ => η).host c s
theorem under_eq {β : Type} (l) (p : D.values.Reads Nothing β) : (N.sim ω).under l p = (D.sim ω).under l p :=
  congrArg (p.via ·) (funext (by rintro ((_ | _) | _) <;> rfl))
def seen (s : State D) (c) : Below D (Two RG V c) :=
  (D.sim ω).under s.2 (D.oracle (fun c => left (left (call c))) (fun _ => pure none) c s.1.2.2)
theorem left_game {β : Type} (p : World RG V β) (s) : (left p).serve (plainHost ω η) s = (·, s) <$> p.via (seen ω s) := by
  rw [left, serve_via]
  simp only [serve_call]
  exact serve_at (fun c => (congrArg (Prog.bind · _) (via_map ..)).trans (Law.bind_assoc ..)) p
theorem game_eq (c s) : N.namedHost ω η c s = (N.relay s.1.2.1 c).serve (plainHost ω η) s := by
  rcases c with c | i | (⟨i, t, _⟩ | i) | z
  · simp only [relay, renamer, Functor.map_map, id_map']
    erw [left_game]
    refine (congrArg (Prog.bind · _) ((N.under_eq ω ..).trans (via_map ..))).trans ((Law.bind_assoc ..).trans (congrArg (Prog.bind · _)
      ((via_via ..).trans (congrArg (Prog.via · _) (funext fun c => congrArg _ ((Law.bind_assoc ..).trans (bind_ret _)))))))
  · rfl
  · simp only [relay, renamer, Functor.map_map, right, via_call, serve_map, serve_call]
    refine (congrArg (Prog.bind · _) ((N.under_eq ω ..).trans (via_map ..))).trans ((Law.bind_assoc ..).trans (Eq.symm ?_))
    exact Law.bind_assoc ((D.sim ω).under ((.prove i t (), true) :: s.2) ((D.sim ω).act (.prove i t ()) true s.1)) _ _
  · rfl
  · exact z.elim
theorem keeps_data (c s) : Leaves (fun r => r.2.1.2.1 = s.1.2.1) (N.namedHost ω η c s) := by
  rcases c with c | i | (⟨i, t, _⟩ | i) | z
  · exact Nizk.leaves_map_iff.2 (Nizk.leaves_via (A := fun a : _ × D.St => a.2.2.1 = s.1.2.1) (Hop.leaves_map _ fun _ => rfl) _)
  · exact fun _ => rfl
  · refine Hop.leaves_bind (P := fun r : Bool × D.St => r.2 = s.1) (by exact rfl) ?_
    rintro ⟨b, _⟩ rfl
    exact Hop.leaves_bind (P := fun r : _ × D.St => r.2.2.1 = s.1.2.1) (Nizk.leaves_via (A := fun r : _ × D.St => r.2.2.1 = s.1.2.1) (Nizk.leaves_map_iff.2
      (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => rfl)) _) fun _ h => h
  · rfl
  · exact z.elim
theorem ideal_eq (ok : D.Ok) (g) : fixed g (((N.sim ω).game fun _ => η).run A ()) =
    fixed g (((D.sim ω).game fun _ => η).run (N.renamer.run A) ()) := by
  refine .trans (aside_eq g _ (p := (codeOf ((N.sim ω).game fun _ => η)).run A ()) (p' := (codeOf ((D.sim ω).game fun _ => η)).run (N.renamer.run A) ())
    fun t => congrArg ω.bind (funext fun pk => ?_)) (congrArg (fun ν => fixed g (aside ν _)) (funext (by rintro (_ | _) <;> rfl)))
  generalize hg : Math.join g t = g₁
  have rd (s) : fixed g₁ ((D.F.read pk).via (seen ω s)) = fixed g (D.F.read pk) := by
    have := ok.apart.2 pk
    generalize D.F.read pk = p at this
    induction p with
    | ret => rfl
    | draw d k ih => exact bind_congr_support _ fun b hb => ih b (this b hb)
    | ask x k ih => cases x; exacts [hg ▸ ih _ (this.2 _), nomatch this.1]
  have r : fixed g₁ ((D.sim ω).under [] (left (left (D.F.read pk)))) = fixed g (D.F.read pk) := by
    rw [System.Sim.under, left, left, via_via, via_via]
    exact (fixed_via_congr (f' := call) (fun c => by subst hg; rfl) _).trans (by rw [via_self])
  have e : ∀ k : _ → Prog _ _ Prop, fixed g₁ (((fun y : (Fin 1 → D.F.PK) × D.St => (y.1, y.2, ([] : List (D.values.Act × Bool)))) <$> (D.sim ω).under []
      (left (left (D.F.read pk)) >>= fun d => pure (fun _ => pk, pk, d, []))) >>= k) = fixed g₁ (k (fun _ => pk, (pk, D.F.data g pk, []), [])) := fun k => by
    rw [System.Sim.under, via_bind]
    refine (fixed_seq ..).trans ((congrArg (PMF.bind · _) ((fixed_map ..).trans (congrArg _ ((fixed_seq ..).trans
      ((congrArg (PMF.bind · _) (r.trans (D.F.fixed_read g pk))).trans (PMF.pure_bind ..)))))).trans ?_)
    exact (PMF.bind_map ..).trans (PMF.pure_bind ..)
  refine .trans ?_ (e _).symm
  refine (congrArg (fun p => fixed g₁ ((_ <$> p) >>= _)) (N.under_eq ω [] _)).trans ((e _).trans ?_)
  erw [run_eq, serve_seq, left_game ω η, bind_map_left, LawfulMonad.bind_assoc, fixed_seq g₁ (Prog.via ..), rd, D.F.fixed_read, PMF.pure_bind, serve_via]
  refine congrArg (fun p => fixed g₁ (p >>= _)) ?_
  have := Nizk.serve_abs_inv id (h := N.namedHost ω η) (Inv := fun s => s.1.2.1 = D.F.data g pk)
    (h' := fun c s => (N.relay (D.F.data g pk) c).serve (plainHost ω η) s)
    (fun c s i => Nizk.leaves_mono (N.keeps_data ω η c s) fun _ h => h.trans i)
    (fun c s i => (bind_ret _).trans ((N.game_eq ω η c s).trans (by rw [i]; rfl))) (A fun _ => pk) (s := ((pk, D.F.data g pk, []), [])) rfl
  exact (bind_ret _).symm.trans this
end Told.Named
section
variable {G Z : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V} [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) {ν c}
theorem renamer_msg {m : _ → Bool} {k} (hm : ∀ x, (m (.inr x)).toNat ≤ k) (x d) : Law.Calls m (N.renamer.host (.inr x) d) k := by
  rcases x with i | (⟨i, t, _⟩ | i) | z
  exacts [⟨hm _, fun _ => trivial⟩, ⟨hm _, fun _ => trivial⟩, ⟨hm _, fun _ => trivial⟩, z.elim]
theorem renamer_lift (u : N.Ok ν c) {o o' : _ → Bool} {r} (ho : ∀ x, o' (.inr x) = false) (hr : ∀ pk, Law.Calls (o' ∘ .inl) (D.F.read pk) r)
    (hw : ∀ b x, Law.Calls (o' ∘ .inl) (N.world b x) (if o (.inl x) then 1 else 0)) : Lifting N.renamer Sum.isLeft o Sum.isLeft o' id r 0 := by
  refine ⟨?_, fun k => ⟨Law.calls_map.2 (calls_left (hr _)), Hop.leaves_map _ fun _ => rfl⟩, ?_, fun _ _ => trivial⟩
  · rintro (x | x) s hx
    exacts [⟨_, reads_of (a := Qrom.all) (Reads.of_plain (m := Qrom.all) (N.plain_world u s x) fun _ _ => rfl).noDraw (hw s x)
      fun y => by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, nomatch hx]
  · rintro (x | x) s hx
    exacts [(hx rfl).elim, renamer_msg N (fun x => (congrArg _ (ho x)).le) ..]
theorem world_calls {m : G ⊕ Z → Bool} {a b} (ha : ∀ d s, Law.Calls (m ∘ .inl) (D.F.flips (fun _ => pure d) s) a) (hb : ∀ z, (m (.inr z)).toNat ≤ b) (d z) :
    Law.Calls m (N.world d (.inr z)) (a + b) := by
  simp only [Told.Named.world, Subjects.world, Subjects.relay]
  cases N.J.get z
  exacts [⟨(hb _).trans (Nat.le_add_left ..), fun _ => trivial⟩, Hop.calls_add (calls_left (ha ..)) fun _ => ⟨hb _, fun _ => trivial⟩]
theorem renamer_onZ (ok : D.Ok) (u : N.Ok ν c) : Lifting N.renamer Sum.isLeft onZ Sum.isLeft onZ id 0 0 := by
  refine renamer_lift N u (fun _ => rfl) (fun pk => by convert ok.apart.2 pk using 1; funext c; cases c <;> rfl) ?_
  rintro b (x | z)
  exacts [⟨le_rfl, fun _ => trivial⟩, world_calls N (a := 0) (b := 1) (fun _ _ => calls_none _ fun _ => rfl) (fun _ => le_rfl) ..]
theorem renamer_onG (u : N.Ok ν c) {o r} (hr : ∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r)
    (hf : ∀ b s, Law.Calls o (D.F.flips (fun _ => pure b) s) 1) : Lifting N.renamer Sum.isLeft Sum.isLeft Sum.isLeft (onG o) id r 0 := by
  refine renamer_lift N u (fun _ => rfl) (fun pk => by convert hr pk using 1; funext c; cases c <;> rfl) ?_
  rintro b (x | z)
  exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, world_calls N (m := fun c => onG (M := D.values.Ask) o (.inl c)) (a := 1) (b := 0) hf (fun _ => le_rfl) ..]
theorem replies [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (c) : Nonempty (Two (Two RG V) N.values.Reply c) := by
  rcases c with (c | c) | e | (_ | _) | p
  exacts [inferInstance, inferInstance, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
end
theorem namedValues : NamedValues := fun G Z RG V _ _ _ _ D E ν ok hE _ _ _ N c ω η u => ⟨N.still ω η u, fun A => by
  intro B
  have := replies N
  refine ⟨?_, fun n hn => ⟨fun k => (Proof.calls_run (c := N.renamer) (n₁ := 0) (n₃ := 0)
    (fun _ => Law.calls_map.2 (calls_left (calls_none _ fun _ => rfl))) (fun x s => ?_) (fun _ _ => trivial) hn k |> (Law.calls_mono · (by omega))),
    fun j q d h => ⟨fun hA k => by simpa using (renamer_onZ N ok u).counted hA hn k,
      fun o r hA hr hf k => by simpa using (renamer_onG N u hr hf).counted hA hn k⟩⟩⟩
  · rw [System.Sim.delta, System.Sim.delta, N.real_eq A ok u hE, (steady_of_tabled (tabled_rom ν hE)).eq (N.ideal_eq A ω η ok)]
  · cases x
    exacts [Law.calls_map.2 (calls_left (calls_none _ fun _ => rfl)), renamer_msg N (fun _ => le_rfl) ..]⟩
theorem namedOutputs : NamedOutputs := fun G Z RG V _ _ _ _ D E ν ok hE _ _ _ N c Y μ ω η ρ u hρ sp => by
  have nv := namedValues G Z RG V D E ν ok hE N c ω η u
  refine ⟨still_toScheme (Qrom.Normal.outerHash.1 _ _ Y _ _ N.values id Qrom.Normal.named μ (N.sim ω) _ _ nv.1).1,
    fun ε A j j' q d h h' n hides c₁ c' hn => ?_⟩
  have a := Qrom.Normal.outerHash.2.2.1 _ Y _ N.scheme N.user (rom E ν) μ (N.sim ω) (fun _ => η) _ ρ A j' q d h' nv.1
    (tabled_rom ν hE) hρ (fun _ => sp) c'
  obtain ⟨s, v⟩ := holder_counts N.Γ D.gen D.key N.prove μ A n hn
  obtain ⟨e, w⟩ := nv.2 ((Qrom.Normal.toValues id Qrom.Normal.named μ).run A)
  have b := (values G Z RG V D E ν ok hE ω η).2 ε _ j q d h n hides (((w n s).2 j q d h).1 (v onZ j q d h (fun _ => rfl) c₁)) (w n s).1
  have z : (rom E ν).Pr (((N.sim ω).game fun _ => η).run (fun k => pure (¬ Injective k)) ()) = 0 :=
    Nizk.pr_zero _ (Nizk.leaves_map_iff.2 (Nizk.leaves_served (A := Not) (Hop.leaves_bind (Hop.leaves_true _) fun y _ => by
      exact not_not.2 fun _ _ _ => Subsingleton.elim (α := Fin 1) ..) _ _))
  unfold Told.Named.simulator Told.Named.reduce
  linarith
open Vole in
theorem AsconVrf.named_ok (In G c z co) : (AsconVrf.named In G c z co).Ok Pt.law 2 := by
  let L := AsconVrf.lean In G c z co 0
  refine ⟨hashedSubjects_law, fun _ _ => ⟨rfl, two_pos, fun _ => trivial⟩, fun _ σ s w e => ?_⟩
  have := prove_via (lean_blind L) (h := hashedSubjects.relay (fun s => pure (σ s)) call) (u := call) (fun z h => Subjects.relay_none _ h)
    (n := Stmt.name) (n' := id) (x := (s, (), fun _ _ => ())) (lean_sees L rfl (congrArg pure e)) w
  have := congrArg (Option.map (recast (O := L.ops) (n := id) (n' := Stmt.name)) <$> ·) (this.trans (via_self _))
  refine ((Prog.Same.sample_pure _ _).via _).trans (.trans (.of_eq (.trans ?_ this)) ((Prog.Same.sample_pure (w, ((), fun _ _ => ())) fun y : _ × L.R.Say => L.ops.prove (s, y.2) y.1).map _).symm)
  exact ((Functor.map_map ..).trans ((congrArg (· <$> _) (funext fun π => by cases π <;> rfl)).trans (id_map _))).symm
open Vole in
theorem AsconVrf.namedHolds (hA : AsconVrf.AtAscon) (hT : AsconVrf.Telling) (hF : AsconVrf.Telling128) (hS : LeanSalted) (hN : AsconVrf.Thin) :
    AsconVrf.Named := fun In G c z co hc => by
  intro N L
  have f := AsconVrf.forms In G c z co .hashed (digests (S := L.S) _ _) id rfl
  have ok := f.2.1 hc
  have u := AsconVrf.named_ok In G c z co
  have o (μ : PMF Cipher.Dg) := namedOutputs _ _ _ _ _ _ Pt.law ok AsconVrf.tabled_law N 2 _ μ (unif _) (unif _) _ u (by positivity) AsconVrf.spread_block
  have red (one ε) (hq : L.QHides (digests (S := L.S) _ _) id rfl one ε) : AsconVrf.NamedReduces In G c z co (ε L.faker.stuck) := fun μ A q d h n m => by
    have c₁ k := counted_drawn (both Ascon.P) (m.1 k)
    have := (o μ).2 _ A.real 1 1 q d h h n (f.2.2 one ε hq).2 (fun k => counted_less (by rintro (((_ | _) | _) | _) u <;> first | rfl | cases u) (c₁ k))
      (fun k => counted_less (by rintro ((_ | _) | _) u <;> first | rfl | cases u) (c₁ k)) fun k => calls_drawn _ (sends_iff.1 m.2 k)
    have b := AsconVrf.bad_le (tabled_rom (Pt.law (R := L.R) (X := L.X)) (AsconVrf.tabled_law (In := In)))
    simp only [hideAt, le_refl, implies_true, if_true, Nat.cast_one, one_mul, mul_one_div] at this
    exact this.trans (add_le_add (add_le_add (add_le_add le_rfl b) le_rfl) le_rfl)
  refine ⟨rfl, fun μ => (o μ).1, fun μ A q d h n m => ?_, red, fun e hG hf hz hb B => ?_⟩
  · obtain ⟨s, v⟩ := AsconVrf.held N.Γ _ _ N.prove μ m
    have r (pk) : Law.Calls (Sum.elim AsconVrf.points fun _ => false) ((AsconVrf.hashFrame In (AsconVrf.Hashes In G c z co .hashed)).read pk) 1 :=
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    have := replies N
    have : ∀ c, Nonempty (Two (Two _ N.values.Reply) (fun _ : Bool × AsconVrf.Block => AsconVrf.Block) c) :=
      fun | .inl c => replies N c | .inr _ => inferInstance
    have k := AsconVrf.passed_counts (h := h + 1) ok (sends_iff.2 fun k => calls_of_drawn AsconVrf.full ((drawn_passing ..).symm ▸
      (((namedValues _ _ _ _ _ _ Pt.law ok AsconVrf.tabled_law N 2 (unif _) (unif _) u).2 _).2 n fun k => calls_drawn _ (sends_iff.1 s k)).1 k))
      (fun k => (((renamer_onZ N ok u).pass true).counted (v onZ true fun _ => rfl) s k).mono le_rfl le_rfl le_rfl (by omega))
      fun k => (((renamer_onG N u r fun _ _ => ⟨le_rfl, fun _ => trivial⟩).pass false).counted (v Sum.isLeft false fun _ => rfl) s k).mono
        le_rfl le_rfl le_rfl (by omega)
    refine AsconVrf.lands hA hT hF hN (fun pk => ?_) k.1 k.2.1 (k.2.2 1 1 r (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial)
    simp only [AsconVrf.Calling.real, AsconVrf.passedNamed, drawn_passing, drawn_layer]; rfl
  subst e
  have h₁ : Fintype.card L.Head = 128 := Fintype.card_fin _
  have := red _ _ (hS L B ⟨hG, (AsconVrf.constraints In G.K).2.1, hf, trivial⟩ hz (by
    rw [Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos hb)).2
  simp only [h₁] at this; exact this
end Vrf.Symmetric

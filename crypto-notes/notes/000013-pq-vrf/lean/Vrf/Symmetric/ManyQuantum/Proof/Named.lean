import Vrf.Symmetric.ManyQuantum.Proof.Top
/-! # Names cost nothing against quantum queries -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Vole (Bits)
open Qrom (Counted Reads)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own rom)
variable {G Z α : Type} {RG : G → Type} {V : Z → Type} {m : ℕ}
namespace Frame
variable {W P K SK : Type} (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (gen : World RG V (F.PK × SK))
  (key : SK → F.Key) (prove : SK → F.St → W → Prog Z V (Option P))
variable (m) in
abbrev several := (F.owned Γ SK gen key prove).system ((F.owned Γ SK gen key prove).lasting m false true)
/-- The owners' answers. -/
def owners (y : Fin m → F.PK × SK) :
    (c : (G ⊕ Z) ⊕ (F.several m Γ gen key prove).Ask) → World RG V (Two (Two RG V) (F.several m Γ gen key prove).Reply c)
  | .inl c => call c
  | .inr (.output e) => F.owner Γ gen key prove (y e.1).1 (y e.1).2 (.inr (.output (0, e.2)))
  | .inr (.act (.prove i x a)) => F.owner Γ gen key prove (y i).1 (y i).2 (.inr (.act (.prove 0 x a)))
  | .inr (.act (.corrupt _)) => pure none
  | .inr (.peek p) => p.elim
theorem left_owners (y : Fin m → F.PK × SK) (p : World RG V α) : (left p).via (F.owners Γ gen key prove y) = p := by
  rw [left, via_via]; exact (congrArg (p.via ·) (funext fun _ => via_call ..)).trans (via_self p)
theorem bare_runs (B : (F.several m Γ gen key prove).Player Prop) : (F.several m Γ gen key prove).bare.run B () =
    each m (fun _ => gen) >>= fun y => (B fun i => (y i).1).via (F.owners Γ gen key prove y) := by
  simp only [Code.run, System.bare, bind_map_left]
  refine bind_congr fun y => ?_
  have := Told.serve_at (h := (F.several m Γ gen key prove).bare.host) (s := (fun i => (y i).1, fun i => ((y i).2, (y i).2)))
    (f := F.owners Γ gen key prove y) ?_ (B fun i => (y i).1)
  · exact (congrArg (· >>= fun r => pure r.1) this).trans ((bind_map_left ..).trans (bind_pure _))
  rintro (x | e | (⟨i, x, _⟩ | _) | p)
  · rfl
  · rfl
  · simp only [System.bare, owners, owner, Functor.map_map, _root_.map_bind, map_pure, bind_pure_comp]
    rw [show update (fun i => ((y i).2, (y i).2)) i ((y i).2, (y i).2) = fun i => ((y i).2, (y i).2) from update_eq_self i _]
  · rfl
  · exact p.elim
end Frame
namespace Told.Named
variable {D : Told RG V} [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) {ν : (z : Z) → PMF (V z)} {c : ℕ} (X : D.Mimic)
  (A : (N.crowd m).Player Prop) (ω : PMF D.F.PK) (η : PMF D.F.Val)
/-- The data of the key that stands in a statement. -/
abbrev dataIn (pk : Fin m → D.F.PK) (d : Fin m → D.F.D) (p : D.F.PK) : D.F.D := (holder pk p).elim (Classical.arbitrary _) d
abbrev swap (pk : Fin m → D.F.PK) (d : Fin m → D.F.D) := D.F.flips fun p => pure (dataIn pk d p)
theorem swap_eq (pk : Fin m → D.F.PK) (d s) : swap pk d s = D.F.flips (fun _ => pure (dataIn pk d s.pk)) s := rfl
theorem noDraw_swap (pk : Fin m → D.F.PK) (d s) : NoDraw (swap pk d s) := D.F.noDraw_swap _ s
theorem val_swap (pk : Fin m → D.F.PK) (d g) : (fun s => Vole.val g (swap pk d s)) =
    flip Stmt.name fun s => ⟨s.pk, s.x, s.y, dataIn pk d s.pk, Vole.val g (D.F.point s.pk s.x), Vole.val g (D.F.extra s.pk s.x s.y)⟩ :=
  funext fun s => congrFun (D.F.val_swap (dataIn pk d s.pk) g) s
theorem dataIn_datas (g) (pk : Fin m → D.F.PK) (i) : dataIn pk (datas g pk) (pk i) = D.F.data g (pk i) := by
  cases e : holder pk (pk i) with
  | none => exact absurd e (by rw [holder, dif_pos ⟨i, rfl⟩]; nofun)
  | some j => rw [dataIn, e, Option.elim_some, datas, holder_spec e]
theorem plain_worldAny (u : N.Ok ν c) (pk : Fin m → D.F.PK) (d x) : Law.Plain Qrom.all (N.worldAny pk d x) (c + 1) := by
  rcases x with x | z
  · exact ⟨rfl, Nat.succ_pos _, fun _ => trivial⟩
  simp only [worldAny, Subjects.world, Subjects.relay]
  cases N.J.get z
  exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, (plain_via (u.swap ..) fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩).bind
    fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩]
theorem stillAny (x : X.Ok) (u : N.Ok ν c) : (N.simAny X m ω).Still (fun _ => η) (c + 1) :=
  ((systemPlayed _ Prop _ (N.crowd m) (fun a _ => pure a) (fun _ => η) true).2.2.2.2 (N.simAny X m ω) _).1
    (fun _ _ => ⟨_, plain_via (N.plain_worldAny u ..) fun z => by exact Law.Plain.bind (b := 0) (Law.Plain.bind (a := 1) (b := 0)
      (x.blind (fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) z _) fun _ => by trivial) fun _ => by trivial, rfl⟩) (·.elim)
/-- The renamer's answers, as routines. -/
def relays (s) (c : (G ⊕ Z) ⊕ (N.crowd m).Ask) := Prod.fst <$> (N.renamerAny m).host c s
theorem hosts_eq (c s) : (N.renamerAny m).host c s = (·, s) <$> N.relays s c := by
  rcases c with c | i | (⟨i, t, _⟩ | i) | z <;> first | exact z.elim | simp only [relays, renamerAny, Functor.map_map]
theorem runs_eq {β} (A : (N.crowd m).Player β) (k) : (Code.mk _ (N.renamerAny m).first (N.renamerAny m).host fun a _ => pure a).run A k =
    left (reads k) >>= fun d => (A k).via (N.relays (k, d)) := by
  refine (bind_map_left ..).trans (bind_congr fun d => ?_)
  exact (congrArg (· >>= fun r => pure r.1) (serve_at (N.hosts_eq · (k, d)) (A k))).trans ((bind_map_left ..).trans (bind_pure _))
theorem run_any (k) : (N.renamerAny m).run A k = left (reads k) >>= fun d => (A k).via (N.relays (k, d)) := N.runs_eq A k
theorem reads_apart (ok : D.Ok) (pk : Fin m → D.F.PK) : Law.Calls Sum.isRight (reads pk) 0 :=
  Law.calls_mono (calls_each_mul fun _ => ok.apart.2 _) (Nat.mul_zero m).le
/-- One call to an owner, behind the swap. -/
theorem owners_world (ok : D.Ok) (u : N.Ok ν c) (g) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) (κ : Fin m → D.C) (x) :
    let y i := (pk i, D.join (k i) (κ i))
    fixed g ((D.F.owners N.Γ D.gen D.key N.prove y x).via (N.worldAny pk (datas g pk))) =
      fixed g ((N.relays (pk, datas g pk) x).via (D.F.owners D.Γ D.gen D.key D.prove y)) := by
  intro y
  rcases x with c | i | (⟨i, t, _⟩ | i) | z
  · simp only [Frame.owners, via_call, relays, renamerAny, Functor.map_map, id_map', Frame.left_owners]
  · simp only [Frame.owners, Frame.owner, via_map, relays, renamerAny, Functor.map_map, id_map', right, via_call, Frame.left_world]
  · have s' (y) : (D.F.stmt (pk i) t y).via (N.worldAny pk (datas g pk)) = D.F.stmt (pk i) t y := by
      simp only [Frame.stmt, via_bind, Frame.left_world, via_pure,
        D.F.quiet_world N.J (m := Sum.isRight) (fun c h => by cases c; exacts [(nomatch h), rfl]) (ok.apart.2 _) (D.F.plain.1 _)]
    have r := (u.renames (D.join (k i) (κ i)) (fun s => Vole.val (fun c => g (.inl c)) (swap pk (datas g pk) s)) (D.F.st g (pk i) (k i) t)
      (D.F.wt g (pk i) (k i) t) ((congrFun (val_swap _ _ _) _).trans ((congrArg (flip Stmt.name _) rfl).trans
        ((flip_name (name := Stmt.name) (by exact fun _ => rfl) (fun _ => rfl) (D.F.st g (pk i) (k i) t)).trans
          (congrArg (Stmt.mk _ _ _ · _ _) (dataIn_datas g pk i)))))).fixed_eq fun z => g (.inr z)
    simp only [y, Frame.owners, Frame.owner, relays, renamerAny, Functor.map_map, via_map, via_bind, right, via_call, fixed_map, fixed_seq, Frame.left_world,
      ok.key, s', Frame.fixed_value, PMF.pure_bind, fixed_stmt, Frame.fixed_wt, D.F.fixed_world N.J g (noDraw_swap _ _), r, PMF.map_bind, PMF.map_comp]
    rw [show fixed g (own (D.prove (D.join (k i) (κ i)) (D.F.st g (pk i) (k i) t) (D.F.wt g (pk i) (k i) t))) = _ from fixed_right ..]
    exact congrArg (PMF.map · _) (funext fun π => by cases π <;> rfl)
  · rfl
  · exact z.elim
/-- After the keys are made, names and statements may be swapped. -/
theorem law_swapped (ok : D.Ok) (u : N.Ok ν c) {E : Env G RG} (hE : Tabled E Qrom.all) (k : (Fin m → D.F.PK × D.SK) → World RG V Prop) :
    (rom E ν).Pr (each m (fun _ => D.gen) >>= k) = (rom E ν).Pr ((D.F.keyed.crowd m).keygen >>= fun y =>
      sample (unif (Option (Fin m) → D.C)) >>= fun κ => reads y.1 >>= fun d =>
        (k fun i => (y.1 i, D.join (y.2 i) (κ (some i)))).via (N.worldAny y.1 d)) := by
  have hS := steady_of_tabled (tabled_rom ν hE)
  let p : World RG V _ := do
    let y ← (D.F.keyed.crowd m).keygen; let κ ← sample (unif (Option (Fin m) → D.C)); (y, κ, ·) <$> reads y.1
  have e := ((looseWorlds G RG E hE).1 Z _ V N.J ν u.law).2 _ _ p (fun a => swap a.1.1 a.2.2) (fun a => k fun i => (a.1.1 i, D.join (a.1.2 i) (a.2.1 (some i))))
    (Hop.calls_add (m := 0) (n := 0) (crowd_apart ok) fun _ _ _ => Law.calls_map.2 (reads_apart ok _)) (fun a => noDraw_swap _ _) fun a g => by
      rw [val_swap]; exact flip_flip (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  refine (hS.eq fun g => ?_).trans ((congrArg (fun l : PMF Prop => (l True).toReal) e).trans (congrArg (rom E ν).Pr ?_))
  · simp only [p, fixed_seq, fixed_gens ok, fixed_map, PMF.bind_bind, fixed_sample, fixed_reads, PMF.pure_map, PMF.pure_bind, PMF.bind_map, comp_def]
  · simp only [p, LawfulMonad.bind_assoc, bind_map_left]
theorem real_any (ok : D.Ok) (u : N.Ok ν c) {E : Env G RG} (hE : Tabled E Qrom.all) :
    (N.crowd m).real (rom E ν) A = (D.crowd m).real (rom E ν) ((N.renamerAny m).run A) := by
  rw [System.real, System.real, Frame.bare_runs, Frame.bare_runs, N.law_swapped ok u hE]
  refine (steady_of_tabled (tabled_rom ν hE)).eq fun g => ?_
  simp only [fixed_seq g (each ..), fixed_gens ok, PMF.bind_bind, PMF.bind_map, comp_def]
  refine (fixed_seq ..).trans (congrArg _ (funext fun y => (fixed_seq ..).trans ?_))
  rw [fixed_sample]
  refine congrArg _ (funext fun κ => ?_)
  erw [run_any, via_bind, fixed_seq, fixed_seq, Frame.left_owners, fixed_reads, PMF.pure_bind, PMF.pure_bind, via_via, via_via]
  exact fixed_via_congr (N.owners_world ok u g y.1 y.2 fun i => κ (some i)) _
abbrev Under (D : Told RG V) (m : ℕ) := Prog ((G ⊕ Z) ⊕ Empty ⊕ Fin m × D.F.In) (Two (Two RG V) (Two Nothing fun _ => D.F.Val))
def plainAny (c) (s : X.Full (m := m)) : Under D m (Two (Two RG V) (D.crowd m).Reply c × X.Full (m := m)) := ((X.sim m ω).game fun _ => η).host c s
def namedAny (c) (s : X.Full (m := m)) : Under D m (Two (Two RG V) (N.crowd m).Reply c × X.Full (m := m)) := ((N.simAny X m ω).game fun _ => η).host c s
theorem under_any {β : Type} (l) (p : (D.crowd m).Reads Nothing β) : (N.simAny X m ω).under l p = (X.sim m ω).under l p :=
  congrArg (p.via ·) (funext (by rintro ((_ | _) | _) <;> rfl))
def seenAny (s : X.Full (m := m)) (c) : Under D m (Two RG V c) :=
  (X.sim m ω).under s.2 (X.oracle (fun c => left (left (call c))) (fun _ => pure none) s.1.1 c s.1.2.2)
theorem left_any {β : Type} (p : World RG V β) (s : X.Full (m := m)) : (left p).serve (plainAny X ω η) s = (·, s) <$> p.via (seenAny X ω s) := by
  rw [left, serve_via]
  simp only [serve_call]
  exact serve_at (fun c => (congrArg (Prog.bind · _) (via_map ..)).trans (Law.bind_assoc ..)) p
theorem game_any (c) (s : X.Full (m := m)) : N.namedAny X ω η c s = (N.relays (s.1.1, s.1.2.1) c).serve (plainAny X ω η) s := by
  rcases c with c | i | (⟨i, t, _⟩ | i) | z
  · simp only [relays, renamerAny, Functor.map_map, id_map']
    erw [left_any]
    refine (congrArg (Prog.bind · _) ((N.under_any X ω ..).trans (via_map ..))).trans ((Law.bind_assoc ..).trans (congrArg (Prog.bind · _)
      ((via_via ..).trans (congrArg (Prog.via · _) (funext fun c => congrArg _ ((Law.bind_assoc ..).trans (bind_ret _)))))))
  · rfl
  · simp only [relays, renamerAny, Functor.map_map, right, via_call, serve_map, serve_call]
    refine (congrArg (Prog.bind · _) ((N.under_any X ω ..).trans (via_map ..))).trans ((Law.bind_assoc ..).trans (Eq.symm ?_))
    exact Law.bind_assoc ((X.sim m ω).under ((.prove i t (), true) :: s.2) ((X.sim m ω).act (.prove i t ()) true s.1)) _ _
  · rfl
  · exact z.elim
theorem keeps_any (c) (s : X.Full (m := m)) : Leaves (fun r => (r.2.1.1, r.2.1.2.1) = (s.1.1, s.1.2.1)) (N.namedAny X ω η c s) := by
  let I {β} (a : β × X.State m) := (a.2.1, a.2.2.1) = (s.1.1, s.1.2.1)
  rcases c with c | i | (⟨i, t, _⟩ | i) | z
  · exact Nizk.leaves_map_iff.2 (Nizk.leaves_via (A := I) (Hop.leaves_map _ fun _ => rfl) _)
  · exact fun _ => rfl
  · refine Hop.leaves_bind (P := fun r : Bool × X.State m => r.2 = s.1) (by exact rfl) ?_
    rintro ⟨b, _⟩ rfl
    exact Hop.leaves_bind (P := I) (Nizk.leaves_via (A := I) (Nizk.leaves_map_iff.2
      (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => rfl)) _) fun _ h => h
  · rfl
  · exact z.elim
theorem ideal_any (ok : D.Ok) (g) : fixed g (((N.simAny X m ω).game fun _ => η).run A ()) =
    fixed g (((X.sim m ω).game fun _ => η).run ((N.renamerAny m).run A) ()) := by
  refine .trans (aside_eq g _ (p := (codeOf ((N.simAny X m ω).game fun _ => η)).run A ())
    (p' := (codeOf ((X.sim m ω).game fun _ => η)).run ((N.renamerAny m).run A) ())
    fun t => congrArg (each m fun _ => ω).bind (funext fun pk => ?_)) (congrArg (fun ν => fixed g (aside ν _)) (funext (by rintro (_ | _) <;> rfl)))
  generalize hg : Math.join g t = g₁
  have rd (s : X.Full (m := m)) : fixed g₁ ((reads pk).via (seenAny X ω s)) = .pure (datas g pk) := by
    rw [← fixed_reads]
    conv_rhs => rw [← via_self (reads pk)]
    refine (fixed_via_off (reads_apart ok pk) (f' := fun c => pure (g c)) fun | .inl c, _ => by subst hg; rfl).trans (fixed_via_congr (fun _ => by rfl) _)
  have e := X.sim_start ω g₁ (g := g) (fun _ => by subst hg; rfl) pk
  refine .trans ?_ (e _).symm
  refine (congrArg (fun p => fixed g₁ ((_ <$> p) >>= _)) (N.under_any X ω [] _)).trans ((e _).trans ?_)
  erw [run_any, serve_seq, left_any X ω η, bind_map_left, LawfulMonad.bind_assoc, fixed_seq g₁ (Prog.via ..), rd, PMF.pure_bind, serve_via]
  refine congrArg (fun p => fixed g₁ (p >>= _)) ?_
  have := Nizk.serve_abs_inv id (h := N.namedAny X ω η) (Inv := fun s => (s.1.1, s.1.2.1) = (pk, datas g pk))
    (h' := fun c s => (N.relays (pk, datas g pk) c).serve (plainAny X ω η) s)
    (fun c s i => Nizk.leaves_mono (N.keeps_any X ω η c s) fun _ h => h.trans i)
    (fun c s i => (bind_ret _).trans ((N.game_any X ω η c s).trans (by rw [i]; rfl))) (A pk) (s := ((pk, datas g pk, X.start), [])) rfl
  exact (bind_ret _).symm.trans this
theorem msg_any {o : _ → Bool} {k} (hm : ∀ x, (o (.inr x)).toNat ≤ k) (x d) : Law.Calls o ((N.renamerAny m).host (.inr x) d) k := by
  rcases x with i | (⟨i, t, _⟩ | i) | z
  exacts [⟨hm _, fun _ => trivial⟩, ⟨hm _, fun _ => trivial⟩, ⟨hm _, fun _ => trivial⟩, z.elim]
theorem lift_any (u : N.Ok ν c) {o o' : _ → Bool} {r} (ho : ∀ x, o' (.inr x) = false) (hr : ∀ pk, Law.Calls (o' ∘ .inl) (D.F.read pk) r)
    (hw : ∀ pk b x, Law.Calls (o' ∘ .inl) (N.worldAny (m := m) pk b x) (if o (.inl x) then 1 else 0)) :
    Lifting (N.renamerAny m) Sum.isLeft o Sum.isLeft o' id (m * r) 0 := by
  refine ⟨?_, fun k => ⟨Law.calls_map.2 (calls_left (calls_each_mul fun _ => hr _)), Hop.leaves_map _ fun _ => rfl⟩, ?_, fun _ _ => trivial⟩
  · rintro (x | x) s hx
    exacts [⟨_, reads_of (a := Qrom.all) (Reads.of_plain (m := Qrom.all) (N.plain_worldAny u s.1 s.2 x) fun _ _ => rfl).noDraw (hw _ _ x)
      fun y => by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, nomatch hx]
  · rintro (x | x) s hx
    exacts [(hx rfl).elim, N.msg_any (fun x => (congrArg _ (ho x)).le) ..]
theorem calls_any {o : G ⊕ Z → Bool} {a b} (ha : ∀ d s, Law.Calls (o ∘ .inl) (D.F.flips (fun _ => pure d) s) a) (hb : ∀ z, (o (.inr z)).toNat ≤ b)
    (pk : Fin m → D.F.PK) (d z) : Law.Calls o (N.worldAny pk d (.inr z)) (a + b) := by
  simp only [worldAny, Subjects.world, Subjects.relay]
  cases N.J.get z
  exacts [⟨(hb _).trans (Nat.le_add_left ..), fun _ => trivial⟩, Hop.calls_add (calls_left (ha ..)) fun _ => ⟨hb _, fun _ => trivial⟩]
theorem any_onZ (ok : D.Ok) (u : N.Ok ν c) : Lifting (N.renamerAny m) Sum.isLeft onZ Sum.isLeft onZ id (m * 0) 0 := by
  refine N.lift_any u (fun _ => rfl) (fun pk => by convert ok.apart.2 pk using 1; funext c; cases c <;> rfl) ?_
  rintro pk b (x | z)
  exacts [⟨le_rfl, fun _ => trivial⟩, N.calls_any (a := 0) (b := 1) (fun _ _ => calls_none _ fun _ => rfl) (fun _ => le_rfl) ..]
theorem any_onG (u : N.Ok ν c) {o r} (hr : ∀ pk, Law.Calls (Sum.elim o fun _ => false) (D.F.read pk) r)
    (hf : ∀ b s, Law.Calls o (D.F.flips (fun _ => pure b) s) 1) : Lifting (N.renamerAny m) Sum.isLeft Sum.isLeft Sum.isLeft (onG o) id (m * r) 0 := by
  refine N.lift_any u (fun _ => rfl) (fun pk => by convert hr pk using 1; funext c; cases c <;> rfl) ?_
  rintro pk b (x | z)
  exacts [⟨Bool.toNat_le _, fun _ => trivial⟩, N.calls_any (o := fun c => onG (M := (D.crowd m).Ask) o (.inl c)) (a := 1) (b := 0) hf (fun _ => le_rfl) ..]
instance namedReplies [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] (c) : Nonempty (Two (Two RG V) (N.crowd m).Reply c) := by
  rcases c with (c | c) | e | (_ | _) | p
  exacts [inferInstance, inferInstance, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
theorem sends_any {n} (hn : Sends Sum.isLeft A n) : Sends Sum.isLeft ((N.renamerAny m).run A) n := fun k =>
  Law.calls_mono (Proof.calls_run (c := N.renamerAny m) (n₁ := 0) (n₃ := 0) (fun _ => Law.calls_map.2 (calls_left (calls_none _ fun _ => rfl)))
    (fun | .inl _, _ => Law.calls_map.2 (calls_left (calls_none _ fun _ => rfl)) | .inr _, _ => N.msg_any (fun _ => le_rfl) ..)
    (fun _ _ => trivial) hn k) (by omega)
end Told.Named
namespace Many
theorem namedValues : NamedValues := fun G Z RG V _ _ _ _ D E ν ok hE X m x _ _ _ N c ω η u => ⟨N.stillAny X ω η x u, fun A =>
  ⟨by rw [System.Sim.delta, System.Sim.delta, N.real_any A ok u hE, (steady_of_tabled (tabled_rom ν hE)).eq (N.ideal_any X A ω η ok)],
    fun n hn => ⟨N.sends_any A hn, fun j q d h => ⟨fun hA => by simpa using (N.any_onZ ok u).played hA hn,
      fun o r hA hr hf => by simpa using (N.any_onG u hr hf).played hA hn⟩⟩⟩⟩
theorem namedOutputs : NamedOutputs := fun G Z RG V _ _ _ _ D E ν ok hE X m x _ _ _ N c Y μ ω η ρ ρ' u hρ sp sp' => by
  have nv := namedValues G Z RG V D E ν ok hE X m x N c ω η u
  refine ⟨still_toScheme (Qrom.Normal.outerHash.1 _ _ Y _ _ (N.crowd m) id Qrom.Normal.named μ (N.simAny X m ω) _ _ nv.1).1,
    fun ε A j j' q d h h' n hides c₁ c' hn => ?_⟩
  have a := Qrom.Normal.outerHash.2.2.1 _ Y _ N.scheme (N.users m) (rom E ν) μ (N.simAny X m ω) (fun _ => η) _ ρ A j' q d h' nv.1
    (tabled_rom ν hE) hρ (fun _ => sp) c'
  obtain ⟨s, v⟩ := holder_counts N.Γ D.gen D.key N.prove μ A n hn
  obtain ⟨e, w⟩ := nv.2 ((Qrom.Normal.toValues id Qrom.Normal.named μ).run A)
  have b := (values G Z RG V D E ν ok hE X m x ω η).2 ε _ j q d h n hides
    (fun k => by simpa using (N.any_onZ ok u).counted (v onZ j q d h (fun _ => rfl) c₁) s k) (w n s).1
  have z := clash_le (tabled_rom ν hE) (N.simAny X m ω) (fun _ => η) sp' rfl fun _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
  unfold Told.Named.simulatorAny Told.Named.reduceAny
  linarith
end Many
end Vrf.Symmetric

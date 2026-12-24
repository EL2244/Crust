import Vrf.Symmetric.Quantum.Proof.Canon
import Vrf.Symmetric.Proof.Rename
/-! # The real game, and the telling game, around the simulator with tests -/
noncomputable section
namespace Vrf.Symmetric.Told
open Classical Vrf.Core Function Vrf.Math
open Vole (Bits Probe Wits Proof proving Plays)
open Qrom (Counted)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
open scoped ENNReal
variable {G Z α : Type} {RG : G → Type} {V : Z → Type} (D : Told RG V) (γ : (c : G) → RG c) (pk : D.F.PK) (k : D.F.Key) (d : D.F.D)

abbrev Asking := Asker RG V D.R.St Unit (Proof D.O)
def other (p : Prog G RG α) : D.Asking α := p.via fun c => call (Ask.other c)
/-- The owner's answers, with requests for proofs handed on. -/
def front : (c : (G ⊕ Z) ⊕ D.values.Ask) → D.Asking (Two (Two RG V) D.values.Reply c)
  | .inl (.inl c) => call (Ask.other c)
  | .inl (.inr z) => call (Ask.hash z)
  | .inr (.output e) => some <$> D.other (D.F.fn k <$> D.F.point pk e.2)
  | .inr (.act (.prove _ x _)) => do
    let y ← D.other (D.F.fn k <$> D.F.point pk x); let t ← D.other (D.F.claim pk d x y)
    (fun π => (π.map (y, ·), ())) <$> call (R := Ask.Reply RG V (Proof D.O)) (Ask.prove (D.st t) ())
  | .inr (.act (.corrupt _)) => pure none
  | .inr (.peek p) => p.elim
def string (s : D.R.St) : Bits D.S.Wit := Vole.val γ (D.F.witness (D.back s) k)
def wits : Wits D.R RG := fun s =>
  pure (if D.Fit s (D.string γ k s) ∧ D.S.cut (D.string γ k s) = D.F.offset k then some (D.string γ k s, D.say) else none)
theorem valid : (D.wits γ k).Valid := fun s => ⟨trivial, fun x hx => by
  have hx : (if _ then _ else _) = some x := hx
  split_ifs at hx with h; cases hx; exact h.1⟩
variable (B : D.values.Player Prop)
theorem plays [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] {j q l h n} (c : ∀ k, Counted Sum.isLeft onZ j q l h (B k)) (hn : Sends Sum.isLeft B n) :
    Plays j q l h n ((B fun _ => pk).via (D.front pk k d)) := by
  have z {m : Ask G Z D.R.St Unit → Bool} (hm : ∀ c, m (.other c) = false) {β} (p : Prog G RG β) : Law.Calls m (D.other p) 0 :=
    Nizk.calls_via_zero (fun c => by exact ⟨by simp [hm], fun _ => trivial⟩) p
  have msg {m : Ask G Z D.R.St Unit → Bool} (hm : ∀ c, m (.other c) = false) {u} (hu : ∀ s, (m (.prove s ())).toNat ≤ u) (x) :
      Law.Calls m (D.front pk k d (.inr x)) u := by
    rcases x with e | (_ | _) | p
    exacts [Law.calls_mono (Law.calls_map.2 (z hm _)) u.zero_le, (zero_add u).subst (Hop.calls_add (z hm _) fun _ =>
      (zero_add u).subst (Hop.calls_add (z hm _) fun _ => ⟨hu _, fun _ => trivial⟩)), trivial, p.elim]
  constructor
  · have := counted_code (I := D.values.Pub) (J := Unit) ⟨Unit, fun _ => pure (fun _ => pk, ()), fun c u => (·, u) <$> D.front pk k d c, fun a _ => pure a⟩
      (a' := fun c => !(c matches .prove ..)) (o' := (· matches .hash _)) (k := 1) (r := 0) (w := 0) (fun _ _ => pk) c hn ?_
      (fun _ => ⟨trivial, rfl⟩) ?_ (fun _ _ => trivial) ()
    · simp only [mul_one, one_mul, zero_mul, zero_add, Code.run, pure_bind, serve_still, bind_map_left, bind_pure] at this
      convert this using 2 <;> (rename_i c; cases c <;> rfl)
    · rintro ((c | c) | x) s hx
      exacts [⟨_, by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, ⟨_, by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, nomatch hx]
    · rintro (x | x) s hx
      exacts [(hx rfl).elim, Law.calls_map.2 (msg (fun _ => rfl) (fun _ => le_rfl) x)]
  · refine Nizk.calls_via_one ?_ (hn _)
    rintro ((c | c) | x)
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, msg (fun _ => rfl) (fun _ => le_rfl) x]

variable {D γ pk k} {g : (c : G ⊕ Z) → Two RG V c} (hγ : (fun c => g (.inl c)) = γ) (ok : D.Ok)
  (hy : (pk, k) ∈ (fixed g D.F.keygen).support) (hk : D.good k)
include hγ ok hy hk in
theorem wits_st (x) : D.wits γ k (D.st (D.F.st g pk k x)) = pure (some (D.F.wt g pk k x, D.say)) := by
  have := (ok.honest g).2 (D.F.st g pk k x) k hk ((ok.honest g).1 _ hy) (D.F.v_eq g pk k x) rfl
  have e : D.string γ k (D.st (D.F.st g pk k x)) = D.F.wt g pk k x := by rw [string, ok.back, ← hγ]; rfl
  rw [wits, e, if_pos ⟨ok.fit _ _ this.1, (ok.secret _).symm.trans this.2⟩]
theorem other_via {f : (c : Ask G Z D.R.St Unit) → World RG V (c.Reply RG V (Proof D.O))} (e : ∀ c, f (.other c) = call (Sum.inl c))
    (p : Prog G RG α) : (D.other p).via f = left p := by
  rw [other, via_via]; exact congrArg (p.via ·) (funext fun c => (via_call ..).trans (e c))
include hγ ok hy hk in
/-- The owner with the prover's key c. -/
theorem real_eq (c : D.C) : fixed g (Prod.fst <$> (B fun _ => pk).serve D.values.bare.host (fun _ => pk, fun _ => (D.join k c, D.join k c))) =
    fixed g (((B fun _ => pk).via (D.front pk k (D.F.data g pk))).via (proving (D.wits γ k) (D.prover c))) := by
  erw [serve_at (f := fun x => Prod.fst <$> D.values.bare.host x (fun _ => pk, fun _ => (D.join k c, D.join k c))), Functor.map_map, id_map', via_via]
  · refine fixed_via_congr ?_ _
    have o {β} (p : Prog G RG β) := other_via (f := proving (D.wits γ k) (D.prover c)) (fun _ => rfl) p
    rintro ((x | x) | e | (⟨i, x, _⟩ | _) | p)
    · rfl
    · rfl
    · simp only [System.bare, front, Functor.map_map, via_map, o, ok.key, left]
    · have e (s w) : fixed g (own (D.prove (D.join k c) s w)) = fixed g (own (D.prover c (D.st s, D.say) w)) :=
        ((ok.prove k c s w).via _).fixed_eq g
      have s : fixed g (D.F.stmt pk x (D.F.v g pk k x)) = .pure (D.F.st g pk k x) := by
        simp only [Frame.stmt, fixed_seq, Frame.fixed_read, PMF.pure_bind, fixed_left, Vole.fixed_eq_val _ (D.F.plain.2.1 pk x),
          Vole.fixed_eq_val _ (D.F.plain.2.2.1 pk x _), fixed_pure]; rfl
      simp only [System.bare, front, Functor.map_map, via_map, via_bind, via_call, o, ok.key, e, fixed_map, fixed_seq, Frame.fixed_value,
        PMF.pure_bind, s, Frame.fixed_claim, Frame.fixed_wt, proving, wits_st hγ ok hy hk, fixed_pure, PMF.map_bind, PMF.pure_map]
      simp only [left, via_pure, fixed_pure, PMF.pure_bind]; rfl
    · rfl
    · exact p.elim
  · rintro (x | e | (⟨i, x, _⟩ | _) | p)
    · rfl
    · simp only [System.bare, Functor.map_map]
    · simp only [System.bare, Functor.map_map, _root_.map_bind, map_pure]
      rw [show update (fun _ : Fin 1 => (D.join k c, D.join k c)) i (D.join k c, D.join k c) = fun _ => (D.join k c, D.join k c) from update_eq_self i _]
    · rfl
    · exact p.elim
/-- The answers of the owner with tests. -/
def opened (k : D.F.Key) (δ : Bits D.S.Label) : Option D.F.Key := if δ = D.F.offset k then some k else none
include hγ in
theorem answer_wits (c) (h : ¬ c matches .said _) : fixed g ((D.wits γ k).answer c) = fixed g (D.answer call (fun δ => pure (opened k δ)) c) := by
  cases c with
  | other => rfl
  | hash => rfl
  | said => exact (h rfl).elim
  | test s δ =>
    simp only [Wits.answer, wits, answer, pure_bind, opened]
    split_ifs with a b b
    · simp only [Option.elim_some, via_self, fixed_map, fixed_left, hγ, Vole.fixed_eq_val _ (D.F.plain.2.2.2 _ k), fixed_pure, PMF.pure_map]
      simp only [string] at a; simp [string, a.1]
    · exact congrArg PMF.pure (if_neg fun e : D.S.cut _ = δ => b (e.symm.trans a.2))
    · simp only [Option.elim_some, via_self, fixed_map, fixed_left, hγ, Vole.fixed_eq_val _ (D.F.plain.2.2.2 _ k), fixed_pure, PMF.pure_map]
      exact congrArg _ (if_neg fun e => a ⟨e.1, e.2.trans b⟩).symm
    · rfl
include hγ ok hy hk in
/-- The simulator with the owner's tests is the teller's run. -/
theorem told_eq : fixed g ((D.T.simulate D.once ((B fun _ => pk).via (D.front pk k (D.F.data g pk)))).via (D.wits γ k).answer) =
    fixed g (D.play (opened k) (D.F.v g pk k) B pk) := by
  rw [play, fixed_seq, Frame.fixed_read, PMF.pure_bind, Vole.Ops.Tells.simulate, via_map, serve_via, via_serve]
  refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine Qrom.Normal.run_eq (fun l s => s = (pk, D.F.data g pk, l)) ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c l _ rfl φ φ' H
  replace H (r l) := H r l _ rfl
  have o {β} (p : Prog G RG β) (l) : ((D.other p).serve (D.T.host D.once) l).via (D.wits γ k).answer = (·, l) <$> left p := by
    rw [other, serve_via, serve_at (f := fun c => call (Probe.other c)) (fun _ => serve_call ..), via_map, via_via]; rfl
  rcases c with (c | z) | e | (⟨i, x, _⟩ | _) | p
  · exact (PMF.pure_bind ..).trans ((H ..).trans (PMF.pure_bind ..).symm)
  · have : fixed g ((D.T.query l z).via (D.wits γ k).answer) = fixed g ((D.T.query l z).via (D.answer call fun δ => pure (opened k δ))) := by
      unfold Vole.Ops.Tells.query
      split
      · rfl
      split
      · rfl
      simp only [via_bind, via_call, fixed_seq]
      rw [answer_wits hγ (.test ..) nofun]
      exact congrArg _ (funext fun w => by cases Option.bind w _ <;> rfl)
    simp only [front, serve_call, Vole.Ops.Tells.host, via_map, fixed_map, this, canon, host, oracle, PMF.bind_map]
    exact congrArg _ (funext fun r => H ..)
  · simp only [front, serve_map, via_map, o, fixed_map, Frame.fixed_value, PMF.pure_map, PMF.pure_bind, canon, host, fixed_pure]; exact H ..
  · have : fixed g ((D.T.host D.once (.prove (D.st (D.F.st g pk k x)) ()) l).via (D.wits γ k).answer) =
        fixed g ((D.T.host D.once (.prove (D.st (D.F.st g pk k x)) ()) l).via (D.answer call fun δ => pure (opened k δ))) := by
      unfold Vole.Ops.Tells.host
      dsimp only
      split
      · rfl
      simp only [via_bind, via_call, Wits.answer, wits_st hγ ok hy hk, answer, pure_bind, via_via, via_pure]
      simp only [left, via_pure, map_pure, pure_bind, Option.map_some, via_bind, via_via, via_call, Wits.answer]
    simp only [front, serve_seq, serve_map, serve_call, via_bind, via_map, o, bind_map_left, fixed_seq, fixed_map, Frame.fixed_value,
      PMF.pure_bind, Frame.fixed_claim, this, canon, host, proof, pure_bind, Option.getD_some, via_self, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun r => H ..)
  · exact (PMF.pure_bind ..).trans ((H ..).trans (PMF.pure_bind ..).symm)
  · exact p.elim
theorem tested_eq : fixed g (D.F.keyed.tested.bare.run (D.teller.run B) ()) =
    (fixed g D.F.keygen).bind fun y => fixed g (D.play (opened y.2) (D.F.v g y.1 y.2) B y.1) := by
  refine (fixed_seq ..).trans ((congrArg (PMF.bind · _) (fixed_map ..)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => ?_))))
  have := serve_at (h := D.F.keyed.tested.bare.host) (s := y) (f := fun c => Prod.fst <$> D.F.keyed.tested.bare.host c y) (by
    rintro (c | x | a | p) <;> first | rfl | exact a.elim | simp only [System.bare, Functor.map_map]) (D.teller.run B y.1)
  have e := (congrArg (· >>= fun r => pure r.1) this).trans ((bind_map_left ..).trans (bind_pure _))
  refine (congrArg (fixed _) e).trans (D.teller_eq B (fun _ => rfl) (fun δ => ?_) (fun x => ?_) _)
  · simp only [System.bare, fixed_map, fixed_pure, PMF.pure_map, opened]; congr
  simp only [System.bare, fixed_map, Frame.fixed_value, PMF.pure_map]
end Vrf.Symmetric.Told

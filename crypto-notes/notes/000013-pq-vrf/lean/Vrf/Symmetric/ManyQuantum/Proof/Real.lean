import Vrf.Symmetric.ManyQuantum.Proof.Canon
/-! # The real game, and the telling game, around the simulator with tests -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Vrf.Math
open Vole (Bits Probe Wits Proof proving Plays)
open Qrom (Counted Reads)
open Common hiding right
open Quantum (Code Tabled)
open Nizk (World own Asker Ask rom)
open scoped ENNReal
theorem holder_self {PK : Type} {m : ℕ} {pk : Fin m → PK} (h : Injective pk) (i) : holder pk (pk i) = some i :=
  (dif_pos ⟨i, rfl⟩).trans (congrArg _ (h (Exists.choose_spec (p := fun j => pk j = pk i) _)))
theorem holder_spec {PK : Type} {m : ℕ} {pk : Fin m → PK} {p i} (h : holder pk p = some i) : pk i = p := by
  unfold holder at h; split_ifs at h with e; cases h; exact e.choose_spec
namespace Told
variable {G Z α : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V} (X : D.Mimic) {m : ℕ} (γ : (c : G) → RG c)
  (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) (d : Fin m → D.F.D)

/-- The owners' answers, with requests for proofs handed on. -/
def fronts : (c : (G ⊕ Z) ⊕ (D.crowd m).Ask) → D.Asking (Two (Two RG V) (D.crowd m).Reply c)
  | .inl (.inl c) => call (Ask.other c)
  | .inl (.inr z) => call (Ask.hash z)
  | .inr (.output e) => D.front (pk e.1) (k e.1) (d e.1) (.inr (.output (0, e.2)))
  | .inr (.act (.prove i x a)) => D.front (pk i) (k i) (d i) (.inr (.act (.prove 0 x a)))
  | .inr (.act (.corrupt _)) => pure none
  | .inr (.peek p) => p.elim
/-- The owner of a statement, and its witness. -/
def whose (s : D.R.St) : Option (Fin m) := holder pk (D.back s).pk
def witsAny : Wits D.R RG := fun s => (whose pk s).elim (pure none) fun i => D.wits γ (k i) s
theorem validAny : (witsAny γ pk k).Valid := fun s => by
  unfold witsAny; cases whose pk s
  exacts [⟨trivial, nofun⟩, D.valid γ _ s]
theorem fronts_msg {o : Ask G Z D.R.St Unit → Bool} (ho : ∀ c, o (.other c) = false) {u} (hu : ∀ s, (o (.prove s ())).toNat ≤ u) (x) :
    Law.Calls o (fronts pk k d (.inr x)) u := by
  have z {β} (p : Prog G RG β) : Law.Calls o (D.other p) 0 := Nizk.calls_via_zero (fun c => by exact ⟨by simp [ho], fun _ => trivial⟩) p
  rcases x with e | (_ | _) | p
  exacts [Law.calls_mono (Law.calls_map.2 (z _)) u.zero_le, (zero_add u).subst (Hop.calls_add (z _) fun _ =>
    (zero_add u).subst (Hop.calls_add (z _) fun _ => ⟨hu _, fun _ => trivial⟩)), trivial, p.elim]
theorem playsAny [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] {B : (D.crowd m).Player Prop} {j q l h n}
    (c : ∀ k, Counted Sum.isLeft onZ j q l h (B k)) (hn : Sends Sum.isLeft B n) : Plays j q l h n ((B pk).via (fronts pk k d)) := by
  have : ∀ c, Nonempty (Two (Two RG V) (D.crowd m).Reply c) := by
    rintro ((c | c) | e | (_ | _) | p)
    exacts [inferInstance, inferInstance, ⟨none⟩, ⟨(none, ())⟩, ⟨none⟩, ⟨()⟩]
  constructor
  · have := counted_code (I := (D.crowd m).Pub) (J := Unit) ⟨Unit, fun _ => pure (pk, ()), fun c u => (·, u) <$> fronts pk k d c, fun a _ => pure a⟩
      (a' := fun c => !(c matches .prove ..)) (o' := (· matches .hash _)) (k := 1) (r := 0) (w := 0) (fun _ => pk) c hn ?_
      (fun _ => ⟨trivial, rfl⟩) ?_ (fun _ _ => trivial) ()
    · simp only [mul_one, one_mul, zero_mul, zero_add, Code.run, pure_bind, serve_still, bind_map_left, bind_pure] at this
      convert this using 2 <;> (rename_i c; cases c <;> rfl)
    · rintro ((c | c) | x) s hx
      exacts [⟨_, by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, ⟨_, by exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, nomatch hx]
    · rintro (x | x) s hx
      exacts [(hx rfl).elim, Law.calls_map.2 (fronts_msg pk k d (fun _ => rfl) (fun _ => le_rfl) x)]
  · refine Nizk.calls_via_one ?_ (hn _)
    rintro ((c | c) | x)
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fronts_msg pk k d (fun _ => rfl) (fun _ => le_rfl) x]

variable {γ pk k} {g : (c : G ⊕ Z) → Two RG V c} (hγ : (fun c => g (.inl c)) = γ) (ok : D.Ok)
/-- The keys come from key generation, are good, and have different public keys. -/
structure Sound (g : (c : G ⊕ Z) → Two RG V c) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) : Prop where
  (made : ∀ i, (pk i, k i) ∈ (fixed g D.F.keygen).support) (good : ∀ i, D.good (k i)) (apart : Injective pk)
variable (u : Sound g pk k)
include ok u in
theorem whose_st (i x) : whose pk (D.st (D.F.st g (pk i) (k i) x)) = some i := by rw [whose, ok.back]; exact holder_self u.apart i
include hγ ok u in
theorem witsAny_st (i x) : witsAny γ pk k (D.st (D.F.st g (pk i) (k i) x)) = pure (some (D.F.wt g (pk i) (k i) x, D.say)) := by
  rw [witsAny, whose_st ok u]; exact wits_st hγ ok (u.made i) (u.good i) x
theorem fixed_stmt (p : D.F.PK) (y x) : fixed g (D.F.stmt p x (D.F.v g p y x)) = .pure (D.F.st g p y x) := by
  simp only [Frame.stmt, fixed_seq, Frame.fixed_read, PMF.pure_bind, fixed_left, Vole.fixed_eq_val _ (D.F.plain.2.1 p x),
    Vole.fixed_eq_val _ (D.F.plain.2.2.1 p x _), fixed_pure]; rfl
include hγ ok u in
/-- The owners with the provers' keys c. -/
theorem real_any (B : Prog _ (Two (Two RG V) (D.crowd m).Reply) α) (c : Option (Fin m) → D.C) :
    let s i := D.join (k i) (c (some i)); fixed g (Prod.fst <$> B.serve (D.crowd m).bare.host (pk, fun i => (s i, s i))) =
    fixed g ((B.via (fronts pk k (datas g pk))).via (proving (witsAny γ pk k) fun x => D.prover (c (whose pk x.1)) x)) := by
  intro s
  erw [serve_at (f := fun x => Prod.fst <$> (D.crowd m).bare.host x (pk, fun i => (s i, s i))), Functor.map_map, id_map', via_via]
  · refine fixed_via_congr ?_ _
    have o {β} (p : Prog G RG β) := other_via (f := proving (witsAny γ pk k) fun x => D.prover (c (whose pk x.1)) x) (fun _ => rfl) p
    rintro ((x | x) | e | (⟨i, x, _⟩ | _) | p)
    · rfl
    · rfl
    · simp only [System.bare, fronts, front, Functor.map_map, via_map, o, ok.key, left, s]
    · have e (t w) : fixed g (own (D.prove (D.join (k i) (c (some i))) t w)) = fixed g (own (D.prover (c (some i)) (D.st t, D.say) w)) :=
        ((ok.prove _ _ t w).via _).fixed_eq g
      simp only [System.bare, fronts, front, datas, s, Functor.map_map, via_map, via_bind, via_call, o, ok.key, e, fixed_map, fixed_seq, Frame.fixed_value,
        PMF.pure_bind, fixed_stmt, Frame.fixed_claim, Frame.fixed_wt, proving, witsAny_st hγ ok u, fixed_pure, PMF.map_bind, PMF.pure_map]
      simp only [left, via_pure, fixed_pure, PMF.pure_bind, Option.elim_some, whose_st ok u]; rfl
    · rfl
    · exact p.elim
  · rintro (x | e | (⟨i, x, _⟩ | _) | p)
    · rfl
    · simp only [System.bare, Functor.map_map]
    · simp only [System.bare, Functor.map_map, _root_.map_bind, map_pure]
      rw [show update (fun i => (s i, s i)) i (s i, s i) = fun i => (s i, s i) from update_eq_self i _]
    · rfl
    · exact p.elim
/-- The answers of the owners with tests, and their values. -/
def openedAny (k : Fin m → D.F.Key) (y : Fin m × Bits D.S.Label) : Option D.F.Key := opened (k y.1) y.2
def valueAny (g : (c : G ⊕ Z) → Two RG V c) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) (e : Fin m × D.F.In) := D.F.v g (pk e.1) (k e.1) e.2
include hγ in
theorem reply_wits (c) (h : ¬ c matches .said _) :
    fixed g ((witsAny γ pk k).answer c) = fixed g (reply call (fun δ => pure (openedAny k δ)) pk c) := by
  cases c with
  | other => rfl
  | hash => rfl
  | said => exact (h rfl).elim
  | test s δ =>
    simp only [Wits.answer, witsAny, reply, whose]
    cases holder pk (D.back s).pk
    exacts [rfl, answer_wits hγ (.test s δ) nofun]
theorem fixed_via_off {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {t : (x : Q') → A' x} {o : Q → Bool} {p : Prog Q A α} (c : Law.Calls o p 0)
    {f f' : (x : Q) → Prog Q' A' (A x)} (e : ∀ x, o x = false → fixed t (f x) = fixed t (f' x)) : fixed t (p.via f) = fixed t (p.via f') := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ l k ih => simp only [via_bind, via_sample, fixed_seq, fixed_sample]; exact bind_congr_support _ fun b hb => ih b (c b hb)
  | hc x k ih =>
    have : o x = false := by have := c.1; revert this; cases o x <;> simp
    simp only [via_bind, via_call, fixed_seq, e x this]
    exact congrArg _ (funext fun r => ih r (Law.calls_mono (c.2 r) (Nat.sub_le ..)))
theorem reads_off {Q : Type} {A : Q → Type} {a o : Q → Bool} {p : Prog Q A α} {j} (h : Reads a o p j) : Law.Calls (!a ·) p 0 := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact h.elim
  | ask x f ih => exact ⟨by simp [h.1], fun r => Law.calls_mono (ih r (h.2.2 r)) (Nat.zero_le _)⟩
include hγ ok u in
/-- One call, served by the simulator with witnesses or with the owners' tests. -/
theorem Mimic.told_step (x : X.Ok) (c l) : fixed g (((fronts pk k (datas g pk) c).serve X.host l).via (witsAny γ pk k).answer) =
    (fixed g (X.canon (openedAny k) (valueAny g pk k) c (pk, datas g pk, l))).map (fun r => (r.1, r.2.2.2)) ∧
    Leaves (fun r => r.2.1 = pk ∧ r.2.2.1 = datas g pk) (X.canon (openedAny k) (valueAny g pk k) c (pk, datas g pk, l)) := by
  have o {β} (p : Prog G RG β) (l) : ((D.other p).serve X.host l).via (witsAny γ pk k).answer = (·, l) <$> left p := by
    rw [other, serve_via, serve_at (f := fun c => call (Probe.other c)) (fun _ => serve_call ..), via_map, via_via]; rfl
  rcases c with (c | z) | e | (⟨i, y, _⟩ | _) | p
  · exact ⟨by exact (PMF.pure_map (fun r => (r.1, r.2.2.2)) (g (.inl c), pk, datas g pk, l)).symm, fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨?_, Hop.leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
    simp only [fronts, serve_call, host, via_map, fixed_map, canon, answers, oracle, PMF.map_comp]
    exact congrArg _ (fixed_via_off (reads_off (x.query l z).1) fun c h => reply_wits hγ c (by cases c <;> simp_all))
  · refine ⟨?_, ⟨rfl, rfl⟩⟩
    simp only [fronts, front, serve_map, via_map, o, fixed_map, Frame.fixed_value, PMF.pure_map, canon, answers, fixed_pure]; rfl
  · refine ⟨?_, Hop.leaves_map _ fun _ => ⟨rfl, rfl⟩⟩
    have : fixed g ((X.prove (D.st (D.F.st g (pk i) (k i) y)) l).via (witsAny γ pk k).answer) =
        fixed g ((X.prove (D.st (D.F.st g (pk i) (k i) y)) l).via (reply call (fun δ => pure (openedAny k δ)) pk)) :=
      fixed_via_off (x.prove _ l) fun
        | .hash _, _ => rfl
        | .said s, h => by
          obtain rfl : s = _ := by simpa using h
          rw [Wits.answer, witsAny_st hγ ok u]; rfl
    simp only [fronts, front, datas, valueAny, serve_seq, serve_map, serve_call, via_bind, via_map, o, bind_map_left, fixed_seq, fixed_map,
      Frame.fixed_value, PMF.pure_bind, Frame.fixed_claim, host, this, canon, answers, proof, pure_bind, Option.getD_some, via_self, PMF.map_comp]
    rfl
  · exact ⟨by exact (PMF.pure_map (fun r => (r.1, r.2.2.2)) (none, pk, datas g pk, l)).symm, rfl, rfl⟩
  · exact p.elim
include hγ ok u in
/-- The simulator with the owners' tests is the teller's run. -/
theorem Mimic.told_eq (x : X.Ok) (B : (D.crowd m).Player α) : fixed g ((X.run ((B pk).via (fronts pk k (datas g pk)))).via (witsAny γ pk k).answer) =
    fixed g (X.play (openedAny k) (valueAny g pk k) B pk (datas g pk)) := by
  rw [play, run, via_map, serve_via, via_serve]
  refine (fixed_seq ..).trans (.trans ?_ (fixed_seq ..).symm)
  refine Qrom.Normal.run_eq (fun l s => s = (pk, datas g pk, l)) ?_ (fun _ _ _ _ => rfl) _ rfl
  rintro c l _ rfl φ φ' H
  obtain ⟨a, b⟩ := X.told_step hγ ok u x c l
  rw [a, PMF.bind_map]
  exact bind_congr_support _ fun r hr => H _ _ _ (Prod.ext (fixed_leaves g b r hr).1 (Prod.ext (fixed_leaves g b r hr).2 rfl))
theorem fixed_peeks (C : Prog _ (Two (Two RG V) (D.F.keyed.testedAny m).Reply) α) (y) :
    C.serve (D.F.keyed.testedAny m).bare.host y = (·, y) <$> C.via fun c => Prod.fst <$> (D.F.keyed.testedAny m).bare.host c y :=
  serve_at (by rintro (c | x | a | p) <;> first | rfl | exact a.elim | simp only [System.bare, Functor.map_map]) C
theorem Mimic.tested_eq (B : (D.crowd m).Player Prop) : fixed g ((D.F.keyed.testedAny m).bare.run ((X.teller m).run B) ()) =
    (fixed g (D.F.keyed.crowd m).keygen).bind fun y => fixed g (X.play (openedAny y.2) (valueAny g y.1 y.2) B y.1 (datas g y.1)) := by
  refine (fixed_seq ..).trans ((congrArg (PMF.bind · _) (fixed_map ..)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => ?_))))
  have e := (congrArg (· >>= fun r => pure r.1) (fixed_peeks ((X.teller m).run B y.1) y)).trans ((bind_map_left ..).trans (bind_pure _))
  refine (congrArg (fixed _) e).trans (X.teller_eq B (fun _ => rfl) (fun δ => ?_) (fun x => ?_) _)
  · simp only [System.bare, fixed_map, fixed_pure, PMF.pure_map, openedAny, opened]; congr
  simp only [System.bare, fixed_map, Frame.fixed_value, PMF.pure_map, valueAny]
end Told
end Vrf.Symmetric

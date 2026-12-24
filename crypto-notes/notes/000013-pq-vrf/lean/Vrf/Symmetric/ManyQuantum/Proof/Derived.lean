import Vrf.Symmetric.ManyQuantum.Proof.Lean
import Vrf.Symmetric.Crate.Proof.IdealLands
import Vrf.Symmetric.Crate.Proof.Top
import Vrf.Symmetric.ManyIdeal.Proof.Ascon
/-! # The counts of the finder and of the predictor, and the bound for lean.py's form -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric
open Classical Function Quantum
open Vole hiding all
open Vrf.Core hiding Played
open Qrom hiding fixed_map
open Common hiding right
open Nizk (World Ask rom)
variable {G Z Y M α β : Type} {RG : G → Type} {V : Z → Type} {RM : M → Type} {m : ℕ}
theorem played_around {I J U Q σ : Type} {R : Q → Type} [Nonempty β] [∀ x, Nonempty (R x)] {p : I → Prog Q R α} {a o : Q → Bool} {a' o' : G → Bool}
    {q d h n n₁ w : ℕ} (hp : Played a o 1 q d h p) (hn : ∀ i, Law.Calls (!a ·) (p i) n) (first : J → Prog G RG U) (i : U → I)
    (H : U → (x : Q) → σ → Prog G RG (R x × σ)) (s₀ : σ) (last : U → α × σ → β) (h₁ : ∀ j, Law.Calls o' (first j) n₁)
    (h₂ : ∀ y x s, a x → ∃ f, Reads a' o' f (if o x then 1 else 0) ∧ H y x s = (·, s) <$> f) (h₃ : ∀ y x s, ¬ a x → Law.Calls o' (H y x s) w) :
    Played a' o' 1 q d (n₁ + w * n + h) fun j => first j >>= fun y => last y <$> (p (i y)).serve (H y) s₀ := by
  have := playing.2.1 _ J _ _ _ β _ _ p ⟨U × σ, fun j => (fun y => (i y, y, s₀)) <$> first j,
    fun c s => (fun r => (r.1, s.1, r.2)) <$> H s.1 c s.2, fun a s => pure (last s.1 (a, s.2))⟩ _ _ a' o' 1 q d h 1 n₁ (w * n) 0 hp
    (fun c s hc => by obtain ⟨f, a, b⟩ := h₂ s.1 c s.2 hc; exact ⟨f, a, by simp only [b, Functor.map_map]⟩)
    (fun _ => AsconVrf.spends_of (lawCalls_map _ (h₁ _)) fun y => own_of_calls (a := a) (fun c s hc => lawCalls_map _ (h₃ _ _ _ hc)) (hn _) _) fun _ _ => trivial
  simp only [mul_one, one_mul, add_zero] at this
  refine ((playing.1 ..).2.2.2.2 _ this).2.1 _ id _ fun j _ _ _ => congrArg (lawWith _ · _) ?_
  simp only [Code.run, bind_map_left, AsconVrf.serve_with, id, bind_pure_comp, Functor.map_map]
namespace Told.Named
variable {D : Told RG V} (N : D.Named) (salted : Z → Option D.R.St) [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X]
  [∀ g, Nonempty (RG g)] [∀ z, Nonempty (V z)] [∀ x, Nonempty (RM x)] {q d h n c : ℕ} {ν : (z : Z) → PMF (V z)}
abbrev wide : (G ⊕ Z) ⊕ D.Entry m ⊕ D.Guess m → Bool | .inr (.inl _) => false | _ => true
theorem inner (c) : Nonempty (N.Inner m c) := by
  rcases c with (c | c) | c | c
  exacts [inferInstance, inferInstance, ⟨(D.y₀, none)⟩, inferInstance]
theorem front_reads (pk : Fin m → D.F.PK) (t : _ → Y) {Q : Type} {A : Q → Type} {a p : Q → Bool} {y z} (ι : (c : _) → Prog Q A (N.Inner m c))
    (hy : ∀ c, Reads a p (ι (.inl c)) y) (hz : ∀ e, Law.Calls p (ι (.inr (.inl e))) z) (c L) :
    (Sum.isLeft c → ∃ r, Reads a p r y ∧ (N.front pk t c L).via ι = (·, L) <$> r) ∧
    (¬ Sum.isLeft c → Law.Calls p ((N.front pk t c L).via ι) z ∧ N.guess salted pk L c = none) := by
  rcases c with (c | c) | e | (⟨i, x, _⟩ | _) | e
  exacts [⟨fun _ => ⟨_, hy c, by rw [front, via_map, via_call]⟩, (· rfl |>.elim)⟩, ⟨fun _ => ⟨pure _, trivial, rfl⟩, (· rfl |>.elim)⟩,
    ⟨nofun, fun _ => ⟨trivial, rfl⟩⟩, ⟨nofun, fun _ => ⟨by rw [front, via_map, via_call]; exact lawCalls_map _ (hz _), rfl⟩⟩,
    ⟨nofun, fun _ => ⟨trivial, rfl⟩⟩, e.elim]
theorem spied_budget {A : N.Foe Y m} (hA : A.Caps Sum.isLeft 1 q d h) (hn : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n) {p : _ → Bool} {y z : ℕ}
    (y1 : y ≤ 1) (hx : ∀ g, p (.inr (.inr g)) = false) (hy : ∀ c, (p (.inl c)).toNat ≤ y) (hz : ∀ e, (p (.inr (.inl e))).toNat ≤ z) (pk t) :
    Qrom.Budget wide p 1 (watching (N.front pk t) (N.guess salted pk) (fun g => call (R := N.Inner m) (.inr (.inr g))) (A.tree pk) [])
      (y * q) (y * d) (y * h + z * n) := by
  have f := N.front_reads salted pk t (a := wide) (p := p) call (fun c => by exact ⟨rfl, hy c, fun _ => trivial⟩) fun e => by exact ⟨hz e, fun _ => trivial⟩
  simp only [via_self] at f
  simpa using budget_watching (check := fun g => call (R := N.Inner m) (.inr (.inr g))) (x := 0) zero_le_one y1
    (fun g => by exact ⟨rfl, by simp [hx], fun _ => trivial⟩) (fun c L => (f c L).1) (fun c L => (f c L).2) (hA.2 pk)
    (by convert hn pk using 2 with c; cases c <;> rfl) []
variable [Fintype Y] [Nonempty Y] [Fintype (D.Point ⊕ D.Entry m)]
theorem world_reads (u : N.Ok ν c) {Q : Type} {A : Q → Type} {a o : Q → Bool} {f : (c : G ⊕ Z) → Prog Q A (Two RG V c)} {s : G ⊕ Z → Bool}
    (hf : ∀ c, Reads a o (f c) (s c).toNat) (pk : Fin m → D.F.PK) (b x) {j} (hs : Law.Calls s (N.worldAny pk b x) j) : Reads a o ((N.worldAny pk b x).via f) j :=
  reads_of (a := all) (Reads.of_plain (m := all) (N.plain_worldAny u ..) fun _ _ => rfl).noDraw hs hf
theorem world_right (pk : Fin m → D.F.PK) (b x) : Law.Calls Sum.isRight (N.worldAny pk b x) (Sum.isRight x).toNat := by
  cases x
  exacts [⟨le_rfl, fun _ => trivial⟩, N.calls_any (a := 0) (b := 1) (fun _ _ => calls_none _ fun _ => rfl) (fun _ => le_rfl) ..]
theorem plays_searching (u : N.Ok ν c) {A : N.Foe Y m} (hA : A.Caps Sum.isLeft 1 q d h) (hn : ∀ k, Law.Calls Sum.isRight (A.tree k).skel n) (g₀ pk k j) :
    Vole.Plays 1 q d h n (N.searching salted g₀ pk k j A) := by
  have := N.inner (m := m)
  have opn (t) : Law.Calls (!wide ·) (N.spied salted pk t A) n := Cipher.calls_of_budget (by
    simpa using N.spied_budget salted hA hn (p := (!wide ·)) (y := 0) (z := 1) zero_le_one (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) pk t) _
  let p : (G ⊕ Z) ⊕ D.Entry m ⊕ D.Guess m → Bool := Sum.elim Sum.isRight fun _ => false
  have played : Played wide p 1 q d h fun t => N.spied salted pk t A := (playing.1 ..).2.1 ⟨Cipher.flagged A.S, _, fun t => watching (N.front pk t)
    (N.guess salted pk) (fun g => call (R := N.Inner m) (.inr (.inr g))) (A.tree pk) []⟩ ((Unrolled.mass_beside _ 0 A.start).trans hA.1) fun t => by
      simpa using N.spied_budget salted hA hn (p := p) (y := 1) (z := 0) le_rfl (fun _ => rfl) (fun _ => Bool.toNat_le _) (fun _ => le_rfl) pk t
  refine plays_of ?_ fun t _ => lawCalls_map _ (Nizk.calls_serve_le (fun c L => ?_) (opn t) _)
  · have := AsconVrf.Many.at_each (played_around (J := Unit) (a' := oraC) (o' := hashC) (n₁ := 0) (w := 0) played opn (fun _ => sample (unif _)) id
      (fun _ => N.desk g₀ pk k) [] (fun _ r => Wins g₀ pk k j r.1 r.2) (fun _ _ _ => trivial) ?_ ?_) ()
    · simp only [zero_mul, zero_add] at this
      exact this
    · rintro _ (x | e | g) L hx
      exacts [⟨_, (N.world_reads u (s := Sum.isRight) (by rintro (_ | _) <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩) pk _ x (N.world_right ..)).mono
        (by cases x <;> exact le_rfl), rfl⟩, (nomatch hx), ⟨pure _, trivial, rfl⟩]
    · rintro _ (x | e | g) L hx
      exacts [(hx rfl).elim, ⟨le_rfl, fun _ => trivial⟩, (hx rfl).elim]
  · rcases c with x | e | g
    exacts [lawCalls_map _ (Nizk.calls_via_zero (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) _), ⟨le_rfl, fun _ => trivial⟩, trivial]
variable {A : N.Caller Y m RM} (hA : A.Caps (Sum.elim Sum.isLeft all) 1 q d h) (hn : ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n)
include hA hn
theorem watched_budget {p : ((G ⊕ Z) ⊕ D.Entry m ⊕ D.Guess m) ⊕ M → Bool} {x z : ℕ} (x1 : x ≤ 1) (hx : ∀ c, Sum.elim wide all c = true → (p c).toNat ≤ x) (hz : ∀ e, (p (.inl (.inr (.inl e)))).toNat ≤ z) (pk t) :
    Qrom.Budget (Sum.elim wide all) p 1 (watching (RG := Two (N.Inner m) RM) (onward (N.front pk t)) (fun L => Sum.elim (N.guess salted pk L) fun _ => none)
      (fun g => left (call (R := N.Inner m) (.inr (.inr g)))) (A.tree pk) []) ((2 * x + x) * q) ((2 * x + x) * d) ((x + x) * h + z * n) := by
  have f := N.front_reads salted pk t (A := Two (N.Inner m) RM) (a := Sum.elim wide all) (p := p) (fun c => left (call c)) (y := x) (z := z)
    (fun c => by exact ⟨rfl, hx _ rfl, fun _ => trivial⟩) fun e => by exact ⟨hz e, fun _ => trivial⟩
  refine budget_watching (check := fun g => left (call (R := N.Inner m) (.inr (.inr g)))) x1 x1 (fun g => by exact ⟨rfl, hx _ rfl, fun _ => trivial⟩) ?_ ?_ (hA.2 pk)
    (by convert hn pk using 2 with c; rcases c with (c | c) | c <;> rfl) []
  · rintro (c | c) L hc; exacts [(f c L).1 hc, ⟨right (call c), ⟨rfl, hx _ rfl, fun _ => trivial⟩, rfl⟩]
  · rintro (c | c) L hc; exacts [(f c L).2 hc, (hc rfl).elim]
theorem watched_opens (pk t) : Law.Calls (!Sum.elim wide all ·) (N.watched salted pk t A) n := Cipher.calls_of_budget (by
  simpa using N.watched_budget salted hA hn (p := (!Sum.elim wide all ·)) (x := 0) (z := 1) zero_le_one (fun c e => by simp [e]) (fun _ => le_rfl) pk t) _
variable {X : D.Mimic} (x : X.Ok) (u : N.Ok ν c)
include x u
/-- The counts for a mark o, which charges s for the oracles, r for a key and w for a request. -/
theorem predictor_played {o : _ → Bool} {s : G → Bool} {r w a b : ℕ} (hs : ∀ g, o (.inl (.inl (.inl g))) = s g) (hz : ∀ z, o (.inl (.inl (.inr z))) = false)
    (ht : ∀ δ, (o (.inl (.inr (.peek (.inl δ))))).toNat ≤ b) (ho : ∀ e, (o (.inl (.inr (.output e)))).toNat ≤ a)
    (hr : ∀ pk, Law.Calls (Sum.elim s fun _ => false) (D.F.read pk) r) (hw : ∀ pk c x y, Law.Calls s (D.F.claim pk c x y) w)
    (h0 : ∀ t k, Law.Calls s (D.F.witness t k) 0) (b1 : b ≤ 1) (hf : ∀ d t, Law.Calls s (D.F.flips (fun _ => pure d) t) (1 - b)) :
    Played (Sum.elim (D.F.keyed.probedAny m).mark all) o 1 (3 * q) (3 * d) (m * r + (a + w) * n + 2 * h) (N.predictor salted X A) := by
  have : ∀ c, Nonempty (Two (N.Inner m) RM c) := fun | .inl c => N.inner c | .inr _ => inferInstance
  have played : Played (Sum.elim wide all) (Sum.elim wide all) 1 (3 * q) (3 * d) (2 * h) fun y : (Fin m → D.F.PK) × (D.Point ⊕ D.Entry m → Y) => N.watched salted y.1 y.2 A :=
    (playing.1 ((Fin m → D.F.PK) × (D.Point ⊕ D.Entry m → Y)) _ _ _ (Sum.elim wide all) (Sum.elim wide all) 1 (3 * q) (3 * d) (2 * h)).2.1
      ⟨Cipher.flagged A.S, Unrolled.beside Cipher.unflag 0 A.start, fun y => watching (RG := Two (N.Inner m) RM) (onward (N.front y.1 y.2))
      (fun L => Sum.elim (N.guess salted y.1 L) fun _ => none) (fun g => left (call (R := N.Inner m) (.inr (.inr g)))) (A.tree y.1) []⟩
      ((Unrolled.mass_beside Cipher.unflag 0 A.start).trans hA.1) fun y => by
        have := N.watched_budget salted hA hn (p := Sum.elim wide all) (x := 1) (z := 0) le_rfl (fun _ _ => Bool.toNat_le _) (fun _ => le_rfl) y.1 y.2
        simp only [zero_mul, add_zero] at this; exact this
  have := played_around (a' := Sum.elim (D.F.keyed.probedAny m).mark all) (o' := o) (n₁ := m * r) (w := a + w) played (fun y => N.watched_opens salted hA hn ..)
    (fun pk => do let d ← left (left (reads pk)); let t ← sample (unif _); pure ((pk, t), d)) (·.1) (fun y => onward (N.back y.1.1 X y.2)) X.start
    (fun _ r => r.1) (fun pk => lawCalls_bind (b := 0) (AsconVrf.calls_left (AsconVrf.calls_left (calls_each_mul fun _ => by
      convert hr _ using 1; funext c; cases c; exacts [hs _, hz _]))) fun _ _ _ => trivial) ?_ ?_
  · exact ((playing.1 ..).2.2.2.2 _ this).2.1 _ id _ fun j _ _ _ => congrArg (lawWith _ · _) (by
      simp only [predictor, id, LawfulMonad.bind_assoc, pure_bind])
  · rintro y ((c | e | g) | c) l hc
    · refine ⟨_, AsconVrf.reads_left (j := 1) ?_, via_map ..⟩
      have rd (c : G ⊕ Z) : Reads ((Sum.elim (D.F.keyed.probedAny m).mark all : _ ⊕ M → Bool) ∘ .inl) (o ∘ .inl) (X.oracle (fun c => left (call c))
          (fun δ => right (call (R := (D.F.keyed.probedAny m).Reply) (.peek (.inl δ)))) y.1.1 c l) (Sum.elim s (fun _ => decide (b = 1)) c).toNat := by
        rcases c with g | z
        · exact ⟨rfl, (congrArg _ (hs g)).le, fun _ => trivial⟩
        · exact (x.reads (n := s) (u := 0) (v := b) (fun z => by exact ⟨rfl, (congrArg _ (hz z)).le, fun _ => trivial⟩) (fun δ => by exact ⟨rfl, ht δ, fun _ => trivial⟩)
            (fun g => by exact ⟨rfl, (congrArg _ (hs g)).le, fun _ => trivial⟩) h0 ..).mono (by interval_cases b <;> simp)
      refine N.world_reads u rd _ _ c ?_
      rcases c with g | z
      · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
      · exact Law.calls_mono (N.calls_any (o := Sum.elim s fun _ => decide (b = 1)) (a := 1 - b) (b := b) hf (fun _ => by interval_cases b <;> simp) ..) (by omega)
    exacts [(nomatch hc), ⟨left (right (call (R := (D.F.keyed.probedAny m).Reply) (.peek (.inr g)))), ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, rfl⟩,
      ⟨right (call c), ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, rfl⟩]
  · rintro y ((c | e | g) | c) l hc <;> try exact (hc rfl).elim
    exact AsconVrf.calls_left (Hop.calls_add (p := right (call _)) ⟨ho e, fun _ => trivial⟩ fun _ => Law.calls_map.2
      (x.calls (fun z => by exact ⟨(congrArg _ (hz z)).le, fun _ => trivial⟩) (fun g => by exact ⟨(congrArg _ (hs g)).le, fun _ => trivial⟩) (hw ..) _))
theorem predictor_asks (pk) : Law.Calls (onOracle asks) (N.predictor salted X A pk) n := by
  refine lawCalls_mono (lawCalls_bind (a := 0) (b := n) (AsconVrf.calls_left (AsconVrf.calls_left (calls_none _ fun _ => rfl))) fun b t _ =>
    lawCalls_map _ (Nizk.calls_serve_le (fun c l => ?_) (N.watched_opens salted hA hn pk t) _)) (by omega)
  rcases c with (c | e | g) | c
  · refine AsconVrf.calls_left (lawCalls_map _ (Nizk.calls_via_zero (fun | .inl _ => ⟨le_rfl, fun _ => trivial⟩ | .inr z => ?_) _))
    exact (x.reads (a := all) (n := fun _ => false) (u := 0) (v := 0) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩)
      (fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun _ _ => calls_none _ fun _ => rfl) ..).calls
  · exact AsconVrf.calls_left ⟨le_rfl, fun _ => Law.calls_map.2 (x.calls (n := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (calls_none _ fun _ => rfl) _)⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
omit hn x u
theorem same_plain (π : (c : M) → RM c) (pk) : Same ((N.predictor salted X A pk).via (solving π))
    (N.plain salted X ⟨A.S, A.start, fun k => solve π (A.tree k)⟩ pk) := by
  simp only [predictor, plain, via_bind, via_map, left_solving, via_sample, serve_onward]
  refine same_then _ fun D => same_then _ fun t _ m s => ?_
  rw [lawWith_map, lawWith_map, lawWith_serve, lawWith_serve]
  exact congrArg (fun x => PMF.map _ (PMF.map _ x)) (watching_solve π (hA.2 pk) [] _ _ _ _)
end Told.Named
namespace AsconVrf.Many
theorem probed_ascon {In Z A Pk : Type} {V : Z → Type} [Fintype A] [Nonempty A] {Seen : Pk → Type} (E : Env _ (Two (Ans direct In) V)) (m see g B) :
    let S := Ideal.probedBy (A := A) (Seen := Seen) ((keyedOn (V := V) direct In (·.elim)).crowd m) see
    let S' := Ideal.probedBy ((hashFrame In V).keyed.crowd m) see
    S.chance (beside E (.fixed (both Ascon.P))) (S.predicts g) B = S'.chance E (S'.predicts g) fun pk => computed direct In (B pk) := by
  intro S S'
  have law {α : Type} (p : Prog _ (OnP (V := V) direct In) α) : (beside E (.fixed (both Ascon.P))).law p = _ := law_ascon E p
  have key : _ = (hashFrame In V).keyed.keygen := keygen_ascon direct (·.elim) (·.elim) (fun _ => trivial) fun _ => trivial
  have start : S.start.via (Ideal.drop (both Ascon.P)) = S'.start := by simp only [S, S', via_bind, via_map, via_each, via_sample, via_pure, key]
  simp only [System.chance, Env.Pr, law, System.game, Quantum.Code.run, via_bind, via_map, start, Common.via_serve, computed, serve_via]
  refine congrArg (fun p => (E.law p True).toReal) (congrArg _ (funext fun y => congrArg₂ _ (congrArg (Prog.serve · _ _) ?_) ?_))
  · funext x s
    rcases x with (_ | _) | _ | a | _ | _ <;> first | rfl | exact a.elim
  · funext r
    have F (x) : System.Fresh (S := S) r.2.2.2 x = System.Fresh (S := S') r.2.2.2 x := by simp [System.Fresh, System.Opened, S, S']
    simp only [System.predicts, F]
    induction r.1.take g with
    | nil => rfl
    | cons a w ih => simp only [anyOf, List.foldr, via_bind, via_map, via_pure] at ih ⊢; rw [ih]; rfl
theorem derived (F : Flawed) (D : AnewStep) (P : DerivedPaths) : Derived := fun In _ G c z r m A q d h n hA hn M => by
  intro L hG fin h0 h1 h2 N S E p x e
  let A' : N.Foe Cipher.Dg m := ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩
  have hA' : A'.Caps Sum.isLeft 1 q d h := ⟨hA.1, fun k => caps_solve _ (hA.2 k)⟩
  have u := named_ok In G c z (.derived r)
  have := N.derived_le (saltOf In G c z r) (x := x) (e := e) tabled_law ((forms In G c z _ .hashed (digests (S := L.S) _ _) id rfl).2.1 trivial) u
    (anew_ok In G c z r) (salts In G c z r) hA' (by positivity) (by have : 0 ≤ L.faker.stuck := ENNReal.toReal_nonneg; positivity)
    (fun γ wit κ hw => (late In G c z r D P hG fin h0 h1 h2 q d h n γ wit κ hw).some) (anew_tidy In G c z r)
    fun _ _ _ => N.plays_searching _ u hA' (fun k => calls_solve _ (hn k)) ..
  have same (pk) : Same (computed direct In (predictorOn A pk)) (N.plain (saltOf In G c z r) (anew In G c z r) A' pk) := by
    refine Eq.mpr (congrArg (Same · _) ?_) (N.same_plain _ hA (both Ascon.P) pk)
    rw [predictorOn, computed, via_via]; congr 1; funext c; rcases c with (c | c) | c <;> rfl
  let S' := (hashFrame In (Hashes In G c z (.derived r) .hashed)).keyed.probedAny m
  have ep : p = S'.chance E (S'.predicts (q + 1)) (N.plain (saltOf In G c z r) (anew In G c z r) A') := (probed_ascon E m _ (q + 1) (predictorOn A)).trans (by
    simp only [System.chance, System.game, Quantum.Code.run, Env.Pr, Env.law, lawWith_seq, lawWith_serve, same _ _ _ _]; rfl)
  refine ⟨rfl, by unfold Told.Named.honestly; exact scheme_still (m := 1) _ _ ⟨fun _ _ _ => ⟨rfl, one_pos, fun _ => trivial⟩, fun _ p => p.elim⟩, this.trans ?_⟩
  rw [add_assoc, ep]
  exact add_le_add le_rfl ((F In m).2 ..)
theorem derivedLifts : DerivedLifts := fun In _ G c z r m A q d h n hA hn => by
  beta_reduce; intro S
  let N := named In G c z (.derived r)
  have u := named_ok In G c z (.derived r)
  let at' : ((Hash In ⊕ Pt (rel In G.K) (form In G c z (.derived r) .hashed).X) ⊕ ((whole In G c z (.derived r)).F.keyed.probedAny m).Ask) ⊕ Bool × Block → Calls In _ ⊕ S.Ask :=
    fun | .inl (.inl c) => .inl (.inl c) | .inr a => .inl (.inr a) | .inl (.inr x) => .inr x
  have lift {o k} (c : Played (Sum.elim ((whole In G c z (.derived r)).F.keyed.probedAny m).mark all) (o ∘ at') 1 (3 * q) (3 * d) k
      (N.predictor (saltOf In G c z r) (anew In G c z r) A)) : Played S.mark o 1 (3 * q) (3 * d) k (predictorOn A) :=
    played_via c (by rintro ((x | x | x | x) | x) hx <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | cases hx)
      (by rintro ((x | x) | x) <;> exact ⟨le_rfl, fun _ => trivial⟩)
  refine ⟨lift (more (N.predictor_played _ hA hn (anew_ok ..) u (s := fun _ => false) (r := 0) (w := 0) (a := 0) (b := 1) (fun _ => rfl) (fun _ => rfl)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => calls_none _ (by rintro (_ | _) <;> rfl)) (fun _ _ _ _ => calls_none _ fun _ => rfl)
      (fun _ _ => trivial) le_rfl fun _ _ => calls_none _ fun _ => rfl) (by omega)), fun pk => ⟨at_each (lift (more (N.predictor_played _ hA hn (anew_ok ..) u
      (s := points) (r := 1) (w := 1) (a := 1) (b := 0) (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) read_points
      (fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) zero_le_one fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (by omega))) pk, ?_⟩⟩
  exact Nizk.calls_via_one (by rintro ((_ | _ | _ | _) | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) (N.predictor_asks _ hA hn (anew_ok ..) u pk)
theorem work_twelve {q D H q' D' c : ℝ} (q0 : 0 ≤ q) (hD : 2 ≤ D) (H0 : 0 ≤ H) (h₁ : q' * D' ≤ 9 * (q * D)) (h₂ : c ≤ 4 * H + q) :
    work q' D' c ≤ 12 * work q D H := by
  have a0 := Real.sqrt_nonneg H; have b0 := Real.sqrt_nonneg (q * D)
  have ea := Real.sq_sqrt H0; have eb := Real.sq_sqrt (show 0 ≤ q * D by positivity)
  have x : √c ≤ 2 * √H + 0.7072 * √(q * D) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg a0 b0]⟩
  have y : √(q' * D') ≤ 3 * √(q * D) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  unfold Core.work
  calc _ ≤ (3.36 * (√H + 2 * √(q * D))) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ _ := by nlinarith [sq_nonneg (√H + 2 * √(q * D))]
theorem below_half {c W p i h n u s : ℝ} (c1 : 1 ≤ c) (c2 : c ≤ 2 ^ 28) (W0 : 0 ≤ W) (hW : c * W ≤ 2 ^ 119) (hi : i ≤ 2 ^ 284) (h0 : 0 ≤ h) (hh : h ≤ W)
    (n0 : 0 ≤ n) (hn : n ≤ 2 ^ 64) (u0 : 0 ≤ u) (hu : u ≤ W) (hs : s ≤ 1 / 2 ^ 128)
    (hp : p ≤ (√(99 * W / 2 ^ 128) + √((W / 2 ^ 134) ^ 4 + 1 / 2 ^ 61)) ^ 2 + i / 2 ^ 320) :
    √c * (√(p + (14 * (h * n / 2 ^ 256 + n ^ 2 / 2 ^ 256) + 2 * n * s)) + 28 * √(u * n / 2 ^ 256)) ≤ 1 / 2 := by
  have w : W ≤ 2 ^ 119 := by nlinarith
  have f : (W / 2 ^ 134) ^ 4 ≤ 1 / 2 ^ 60 := (pow_le_pow_left₀ (by positivity) (show W / 2 ^ 134 ≤ 1 / 2 ^ 15 by linarith) 4).trans (by norm_num)
  have ea := Real.sq_sqrt (show 0 ≤ 99 * W / 2 ^ 128 by positivity)
  have eb := Real.sq_sqrt (show 0 ≤ (W / 2 ^ 134) ^ 4 + 1 / 2 ^ 61 by positivity)
  generalize √(99 * W / 2 ^ 128) = a at hp ea
  generalize √((W / 2 ^ 134) ^ 4 + 1 / 2 ^ 61) = b at hp eb
  have ab : (a + b) ^ 2 ≤ 11 / 10 * a ^ 2 + 11 * b ^ 2 := by nlinarith [sq_nonneg (a - 10 * b)]
  have k : i / 2 ^ 320 ≤ 1 / 2 ^ 36 := by
    rw [show (2 : ℝ) ^ 320 = 2 ^ 284 * 2 ^ 36 from pow_add 2 284 36, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hi) (by positivity)
  have e₁ : h * n ≤ 2 ^ 119 * 2 ^ 64 := mul_le_mul (hh.trans w) hn n0 (by positivity)
  have e₂ : n ^ 2 ≤ (2 ^ 64) ^ 2 := by gcongr
  have e₃ : n * s ≤ 2 ^ 64 * (1 / 2 ^ 128) := (mul_le_mul_of_nonneg_left hs n0).trans (by gcongr)
  have one : p + (14 * (h * n / 2 ^ 256 + n ^ 2 / 2 ^ 256) + 2 * n * s) ≤ 109 * W / 2 ^ 128 + 1 / 2 ^ 35 := by
    generalize i / 2 ^ 320 = j at hp k
    generalize (W / 2 ^ 134) ^ 4 = y at f eb
    linarith
  have r₁ : √c * √(p + (14 * (h * n / 2 ^ 256 + n ^ 2 / 2 ^ 256) + 2 * n * s)) ≤ 47 / 100 := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [mul_le_mul_of_nonneg_left one (show 0 ≤ c by linarith)]⟩
  have r₂ : √c * √(u * n / 2 ^ 256) ≤ 1 / 1000 := by
    rw [← Real.sqrt_mul (by linarith)]
    have : c * u * n ≤ 2 ^ 119 * 2 ^ 64 := mul_le_mul ((mul_le_mul_of_nonneg_left hu (by linarith)).trans hW) hn n0 (by positivity)
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [show c * (u * n / 2 ^ 256) = c * u * n / 2 ^ 256 by ring]⟩
  linarith [mul_add (√c) √(p + (14 * (h * n / 2 ^ 256 + n ^ 2 / 2 ^ 256) + 2 * n * s)) (28 * √(u * n / 2 ^ 256)), mul_left_comm (√c) 28 √(u * n / 2 ^ 256)]
theorem derivedIdeal (H : PredictingAny128) (hN : Thin) : DerivedIdeal := fun In _ G c z r m A q d h n hA hn => by
  beta_reduce; intro S W hm hW p
  obtain ⟨a, b⟩ := derivedLifts In G c z r m A q d h n hA hn
  have q0 := (Nat.cast_nonneg q : (0 : ℝ) ≤ q); have d0 := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); have m0 := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); have h0 := (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  have D₁ : (d : ℝ) ≤ max (d : ℝ) (n + 2 : ℕ) := le_max_left ..
  have D₂ : (n : ℝ) + 2 ≤ max (d : ℝ) (n + 2 : ℕ) := by exact_mod_cast le_max_right (d : ℝ) (n + 2 : ℕ)
  have D₃ : max ((3 * d : ℕ) : ℝ) (n + 2) ≤ 3 * max (d : ℝ) (n + 2 : ℕ) := max_le (by push_cast at D₁ ⊢; linarith) (by linarith)
  have W0 : 0 ≤ W := sq_nonneg _
  suffices hp : p ≤ (√(99 * W / 2 ^ 128) + √((W / 2 ^ 134) ^ 4 + 1 / 2 ^ 61)) ^ 2 + m * Fintype.card In / 2 ^ 320 by
    have r₁ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (h + n + m + 1)); have r₂ := Real.sq_sqrt (show 0 ≤ q * max (d : ℝ) (n + 2 : ℕ) by positivity)
    have r₃ := mul_nonneg (Real.sqrt_nonneg (h + n + m + 1 : ℕ)) (Real.sqrt_nonneg (q * max (d : ℝ) (n + 2 : ℕ)))
    have r₄ := mul_le_mul_of_nonneg_left D₁ q0
    have w : (h + n + m + 1 : ℕ) + 4 * (q * max (d : ℝ) (n + 2 : ℕ)) ≤ W := by unfold W Core.work; nlinarith
    have := mul_nonneg q0 d0
    push_cast at w r₄
    exact ⟨hp, fun s hs hi c2 c3 => below_half (i := m * Fintype.card In) (by linarith) (by exact_mod_cast c2) W0 c3 (by exact_mod_cast hi) h0 (by linarith) n0
      (by exact_mod_cast (by omega : n ≤ 2 ^ 64)) this (by linarith) hs hp⟩
  refine (H _ _ _ _ direct In (·.elim) (.random Pt.law) (·.elim) (fun _ => trivial) (fun _ => trivial) (Proof.whole_random _) m _ _ _ _ (predictorOn A)
    1 _ _ _ _ _ _ n (q + 1) (12 * W) (fun p => ?_) a (fun pk => (b pk).1) (fun pk => (b pk).2) hm
    (work_twelve q0 (by linarith) (by positivity) (by have := mul_le_mul_of_nonneg_left D₃ q0; push_cast at this ⊢; linarith) (by push_cast; linarith))
    (work_twelve q0 (by linarith) (by positivity) (by have := mul_le_mul_of_nonneg_left D₁ q0; push_cast at this ⊢; linarith) (by push_cast; linarith))
    (by linarith) ((hN In).1 ..)).trans (add_le_add_left (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) _))) 2) _)
  refine le_trans (le_of_eq ?_) (offset_share p.2)
  rw [Select.mass_eq, Select.mass_eq, ← Ideal.Many.mean_coord (α := Keys.Key) p.1, mean_unif_prod]
  simp [Keyed.sees, eq_comm]
end AsconVrf.Many
end Vrf.Symmetric

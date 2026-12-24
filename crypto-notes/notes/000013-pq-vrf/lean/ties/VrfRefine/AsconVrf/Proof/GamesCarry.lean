import VrfRefine.AsconVrf.Proof.GamesFits
import VrfRefine.AsconVrf.Proof.GamesMean
import Vrf.Symmetric.AnyKey.Main
/-! # From the calls to the games, and to the bounds -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std ascon_vrf Vrf Vrf.Core Vrf.Core.Proof Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Prog Env)

theorem twin_same {Q R} (E : Env Q R) (S : System Q R) (start output act done opens peek) (hd : done = S.done) (ho : opens = S.opens) :
    let T := twin S start output act done opens peek; let T' := S.recode start output act peek
    (∀ A, T'.real E A = T.real E A) ∧ (∀ μ A, T'.pseudorandom E μ A = T.pseudorandom E μ A) ∧
      ∀ n A, T'.chance E (T'.predicts n) A = T.chance E (T.predicts n) A := by
  subst hd ho; exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
/-- The games on users, for any scheme on these oracles. -/
theorem users {s} (S : Scheme Raw (Ans s)) (g : Tables s → _) (e : Tables s → S.PK → S.SK → S.In → _)
    (q : Tables s → S.PK → S.SK → S.In → S.Aux → _) (v : Tables s → S.PK → S.In → S.Proof → _)
    (h : ∀ H, Agree (.fixed H) S.keygen (g H) ∧ (∀ pk k x, Agree (.fixed H) (S.eval pk k x) (e H pk k x)) ∧
      (∀ pk k x a, Agree (.fixed H) (S.prove pk k x a) (q H pk k x a)) ∧ ∀ pk x π, Agree (.fixed H) (S.verify pk x π) (v H pk x π)) :
    let E := world s; let C H := S.recode (g H) (e H) (q H) (v H)
    (∀ T A, avg (fun H => (C H).wrong (.fixed H) T A) = S.wrong E T A) ∧
    (∀ A, avg (fun H => (C H).forks (.fixed H) A) = S.forks E A) ∧
    (∀ A, avg (fun H => (C H).collides (.fixed H) A) = S.collides E A) ∧
    (∀ T A, avg (fun H => (C H).hits (.fixed H) T A) = S.hits E T A) ∧
    (∀ w A, avg (fun H => (C H).displays (.fixed H) w A) = S.displays E w A) ∧
    (∀ m N χ w (A : S.Owner m N), avg (fun H => (C H).steers (.fixed H) χ w A) = S.steers E χ w A ∧
      ∀ μ, avg (fun H => (C H).allowed (.fixed H) χ w A μ) = S.allowed E χ w A μ) ∧
    (∀ (Y : Type) (list : S.Out → Finset Y), (∀ A, avg (fun H => (C H).splits (.fixed H) list A) = S.splits E list A) ∧
      ∀ (M : S.Menu Y) A, avg (fun H => (C H).escapes (.fixed H) list ⟨M.at', M.plain⟩ A) = S.escapes E list M A) ∧
    (∀ x a, avg (fun H => (C H).gapAt (.fixed H) x a) = S.gapAt E x a) ∧
    ∀ U : S.Users, let T := S.system U; let T' H := (C H).system U
      (∀ A, avg (fun H => (T' H).real (.fixed H) A) = T.real E A) ∧
      (∀ (M : T.Sim) μ A, |avg (fun H => (T' H).real (.fixed H) A) - E.Pr ((M.game μ).run A ())| = M.delta E μ A) ∧
      (∀ μ A, avg (fun H => (T' H).pseudorandom (.fixed H) μ A) = T.pseudorandom E μ A) ∧
      (∀ n A, avg (fun H => (T' H).chance (.fixed H) ((T' H).predicts n) A) = T.chance E (T.predicts n) A) ∧
      (∀ due A, avg (fun H => (T' H).chance (.fixed H) (Scheme.gaps (S := C H) U due) A) = T.chance E (Scheme.gaps U due) A) ∧
      (∀ A, avg (fun H => (T' H).chance (.fixed H) (Scheme.errs (S := C H) U) A) = T.chance E (Scheme.errs U) A) ∧
      (∀ A, avg (fun H => (T' H).chance (.fixed H) (Scheme.lies (S := C H) U) A) = T.chance E (Scheme.lies U) A) ∧
      ∀ A, avg (fun H => (T' H).chance (.fixed H) (Scheme.mauls (S := C H) U) A) = T.chance E (Scheme.mauls U) A := by
  have V H := Core.Proof.recodeVerifier _ Unit _ (.fixed H) S.toVerifier _ (h H).2.2.2
  have L Y H := (Core.Proof.recodeVerifier _ Y _ (.fixed H) S.toVerifier _ (h H).2.2.2).2.2.2.2.2.2
  have W H := Core.Proof.recodeScheme _ _ (.fixed H) S _ _ _ _ (h H).1 (h H).2.1 (h H).2.2.1 (h H).2.2.2
  have Z H (U : S.Users) := let T' := (S.recode (g H) (e H) (q H) (v H)).system U
    twin_same (.fixed H) (S.system U) T'.start T'.output T'.act T'.done T'.opens T'.peek (by funext a r; cases a <;> rfl) rfl
  have r (U : S.Users) A : avg (fun H => ((S.recode (g H) (e H) (q H) (v H)).system U).real (.fixed H) A) = (S.system U).real (world s) A :=
    avg_of fun H => (((W H).2 U).2.1.2.2.1 A).trans ((Z H U).1 A)
  exact ⟨fun T A => avg_of fun H => (V H).1 T A, fun A => avg_of fun H => (V H).2.1 A, fun A => avg_of fun H => (V H).2.2.1 A,
    fun T A => avg_of fun H => (V H).2.2.2.1 T A, fun w A => avg_of fun H => (V H).2.2.2.2.1 w A,
    fun m N χ w A => ⟨avg_of fun H => ((V H).2.2.2.2.2.1 m N χ w A).1, fun μ => avg_of fun H => ((V H).2.2.2.2.2.1 m N χ w A).2 μ⟩,
    fun Y list => ⟨fun A => avg_of fun H => (L Y H list).1 A, fun M A => avg_of fun H => (L Y H list).2 M A⟩,
    fun x a => avg_of fun H => (W H).1 x a, fun U =>
    ⟨r U, fun M μ A => congrArg (|· - _|) (r U A),
    fun μ A => avg_of₂ fun H => (((W H).2 U).2.1.2.2.2.1 μ A).trans ((Z H U).2.1 μ A),
    fun n A => avg_of fun H => (((W H).2 U).2.1.2.1 n A).trans ((Z H U).2.2 n A),
    fun due A => avg_of fun H => ((W H).2 U).2.2.1 due A, fun A => avg_of fun H => ((W H).2 U).2.2.2.1 A,
    fun A => avg_of fun H => ((W H).2 U).2.2.2.2.1 A, fun A => avg_of fun H => ((W H).2 U).2.2.2.2.2 A⟩⟩
theorem carries_of (h : Fits) : Carries := fun p X c =>
  have ⟨a, b, c, d, e, f, l, g, u⟩ := users (model (size p)) _ _ _ _ fun H => (c H).elim fun i => @h (X H) p H i
  ⟨a, b, c, d, e, f, l, fun x => g x (), u⟩
theorem unique_of (h : Carries) : Unique := fun p X c e =>
  have ⟨c1, c2, _, c4, _, c6, _⟩ := h p X c
  have B := (AnyKey.onBytes (size p) _ text text_injective).2.2.1
  ⟨fun m A u l => (c1 _ A).trans_le (B.wrong e m A u l), fun A u => (c2 A).trans_le (B.forks e A u),
    fun t A r u r0 hr => (c4 t A).trans_le (B.hits e t A r u r0 hr), fun m N χ w A ε u ε0 hε =>
      (c6 m N χ w A).1.trans_le ((B.steers e m N χ w A ε u ε0 hε).trans_eq
        (congrArg (· + _ + _) ((c6 m N χ w A).2 uniform).symm))⟩
theorem complete_of (h : Carries) : Complete := fun p X c U due A =>
  (((h p X c).2.2.2.2.2.2.2.2 U).2.2.2.2.1 due A).trans_le ((AnyKey.onBytes (size p) _ text text_injective).2.2.2.gaps U due A)
theorem hides_of (h : Carries) : Hides := fun p X c ν A q n hq hn => by
  have a := ((h p X c).2.2.2.2.2.2.2.2 ((AsconVrf.crate (Slice U8) (setting (size p))).lasting 1 false true)).2.2.1 (fun _ => uniform) A
  have b := fun hν => @AnyKey.secretOnBytes (size p) _ inputs.2 text ν text_injective hν A q n hq hn
  obtain ⟨e, c, r⟩ := (written _ _ _ _ _ _ _ _ _ _ _ _ (faithful (size p) text_injective) (tabled_typed _) (tabled_world _)).2.2
    ((AsconVrf.crate (Slice U8) (setting (size p))).lasting 1 false true) (fun _ => Common.unif Cipher.Dg) A
  have f := fun ε hε => @AsconVrf.crateFigure _ inputs.2 (setting (size p)) (inferInstanceAs (Finite (Fin _ → Fin 256))) ν ε
    (setting_crate _) (setting_wired _) hε _ q n ⟨fun k => lawCalls_less (c q hq k) fun | .inl (.inl _), _ => rfl, fun k => by
      refine lawCalls_less (r Sum.isLeft n (fun k => lawCalls_less (hn k) ?_) k) ?_ <;> exact fun | .inr (.inl _), _ => rfl⟩
  refine ⟨fun hν => a.trans_le ?_, fun ε hε => ⟨fun l => (a.trans e).trans_le ?_, fun l pk hl => ?_⟩⟩
  · exact b hν
  · exact (f ε hε).1 l
  · refine (f ε hε).2 l q pk (fun k => ?_) fun k => lawCalls_less (c q hq k) fun | .inl (.inr _), _ => rfl
    refine lawCalls_less (r Sum.isRight l (fun k => lawCalls_less (hl k) ?_) k) ?_ <;> exact fun | .inr (.inr _), _ => rfl
end VrfRefine.AsconVrf

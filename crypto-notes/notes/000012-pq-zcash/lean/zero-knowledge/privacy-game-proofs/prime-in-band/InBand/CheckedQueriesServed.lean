import InBand.CheckedPrivacy
/-! # In the play on terms, admitted queries of served shape are answered -/
namespace PrivacyGame.PrimeChecked
/-- A runs on; the output says whether some answer was bad -/
def watch {G : Sig} (E : Nat) (bad : Pub G → Query G → Ans G → Bool) : Adv G → Pub G → Adv G
  | .out _, _ => .out false
  | .call c k, C => .call c fun r => watch E bad (k r) C
  | .query q k, C => .query q fun a => if bad C q a then .out true else watch E bad (k a) (C.after E q a)
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {P : Par} {U : Nat} {ω : K Tag Nat → Nat} {s : Bool}
/-- a seen Addr, Wake, Ask, Pay or Redo, whose plan on side s has a served shape, is shown fail -/
def unserved (P : Par) (s : Bool) (C : Pub (sig U)) : Query (sig U) → Ans (sig U) → Bool
  | .seen i β, .fail => ∀ y ∈ C.vers false (.seen i β), ∀ p ∈ (add P C (.seen i β)).pays.lookup y.u, Shape P (C.K s) (p s)
  | _, _ => false
def Nev (ω : K Tag Nat → Nat) {α} (m : M α) (Q : α → Prop) : Prop :=
  ∀ k, (∀ a, Q a → (k a).run ω = false) → (m k).run ω = false
theorem Nev.pure {α} {a : α} {Q} (h : Q a) : Nev ω (pure a) Q := fun _ g => g a h
theorem Nev.bind {α β} {m : M α} {f : α → M β} {Q} (a : Nev ω m fun _ => True) (b : ∀ x, Nev ω (f x) Q) :
    Nev ω (m >>= f) Q := fun k g => a _ fun x _ => b x k g
theorem Nev.each {α β} {f : α → M β} (h : ∀ a, Nev ω (f a) fun _ => True) : ∀ l, Nev ω (each f l) fun _ => True
  | [] => .pure trivial | a :: l => (h a).bind fun _ => (Nev.each h l).bind fun _ => .pure trivial
theorem Nev.got {α} (x : Option α) : Nev ω (got false x) fun _ => True := by cases x; exacts [fun _ _ => rfl, .pure trivial]
theorem Nev.need (c) : Nev ω (need false c) fun _ => True := by cases c; exacts [fun _ _ => rfl, .pure trivial]
theorem Nev.shw (x) : Nev ω (shw x) fun _ => True := fun _ g => g _ trivial
theorem Nev.dec (x) : Nev ω (dec x) fun _ => True := fun _ g => g _ trivial
theorem Nev.eqT (x y) : Nev ω (eqT x y) fun _ => True := fun _ g => g _ trivial
theorem Nev.ask (x y) : Nev ω (Play.ask x y : M Nat) fun _ => True := fun _ g => g _ trivial
local macro "nev" : tactic => `(tactic| repeat' first
  | with_reducible exact Nev.shw _ | with_reducible exact Nev.dec _ | with_reducible exact Nev.eqT _ _
  | with_reducible exact Nev.got _ | with_reducible exact Nev.need _ | with_reducible assumption
  | with_reducible refine Nev.pure ?_ | with_reducible refine Nev.bind ?_ fun _ => ?_
  | with_reducible refine Nev.each (fun _ => ?_) _ | split | trivial | exact Nev.each (fun _ => Nev.ask _ _) _
  | refine (Nev.ask _ _).bind fun _ => ?_)
theorem Nev.name : ∀ l (h : Hon U), Nev ω (nameT s false l h) fun _ => True
  | [], _ => .pure trivial
  | x :: l, h => by simp only [nameT]; nev; exact Nev.name l _
theorem Nev.step (F) (C : Pub (sig U)) (h a q) : Nev ω (stepT P s false F C h a q) fun r => unserved P s C q r.1 = false := by
  have ex : ∀ i, Nev ω (execT P s false C h i) fun _ => True := fun i => by
    cases i <;> simp only [execT, freeT, needAll, Option.elim] <;> nev <;> simp only [unspentT, memT] <;> nev
  have rv : ∀ ℓ vs out xs tst h a, Nev ω (revealT P s false C q ℓ vs out xs tst h a) fun r => unserved P s C q r.1 = false := by
    intro ℓ vs out xs tst h a
    have := Nev.name (ω := ω) (s := s) (C.news q) h
    unfold revealT restT cellT showT openT; nev
    · cases q <;> rfl
    · cases q <;> first | rfl | exact decide_eq_false ‹_›
  cases q with
  | seen i β =>
    refine (ex _).bind fun h => ?_
    cases i s <;> simp only [seenT] <;> first | exact rv _ _ _ _ _ _ _ | nev
  | unseen d i => have := ex i; simp only [stepT]; nev
  | build => simp only [stepT]; nev <;> exact rv _ _ _ _ _ _ _
  | give =>
    refine (Nev.ask _ _).bind fun _ => Nev.bind ?_ fun g => (Nev.ask _ _).bind fun _ => ?_
    · simp only [readT, needAll]; nev; unfold honestT memT; nev
    · cases g.bind _ <;> simp only [Option.elim, giveT, enter, needAll] <;> nev <;> unfold otherT <;> nev
  | _ => simp only [stepT, enter, needAll, soleT, memT]; nev <;> simp only [otherT, dateT, memT, Option.elim] <;> nev
theorem never (A : Adv (sig U)) : ∀ F C h a,
    (gameT P s false (watch P.E (unserved P s) A C) F C h a).run ω = false := by
  induction A with
  | out => intros; rfl
  | call c k ih =>
    intro F C h a
    have : Nev ω (callT P C.L a.B c) fun _ => True := by cases c <;> simp only [callT] <;> nev
    cases c <;> try exact this _ fun _ _ => ih ..
    refine (show ∀ v, Nev ω (decT s false C h a v _) fun _ => True from fun v => ?_) _ _ fun _ _ => ih ..
    simp only [decT, needAll]; nev
    · unfold honestT memT; nev
    · unfold lockT; nev; cases Option.bind _ _; exacts [.pure trivial, .eqT _ _]
  | query q k ih =>
    intro F C h a
    simp only [watch, gameT]; split
    · exact Nev.step F C h a q _ fun r e => by rw [e]; exact ih ..
    · rw [show unserved P s C q .refused = false by cases q <;> rfl]; exact ih ..
end PrivacyGame.PrimeChecked

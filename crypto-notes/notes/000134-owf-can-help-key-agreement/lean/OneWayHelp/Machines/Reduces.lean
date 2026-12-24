import OneWayHelp.Machines.Random

/-!
# Reductions that can be composed

Semi-black-box reductions do not compose, because the adversary's oracle changes on the way. An actual reduction asks
only that the adversary can be run. In that form it composes, and it is both fully black-box and semi-black-box.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-- Whatever offers `x`, and can run an adversary against `C x`, offers an adversary against `x`. One machine serves for
all the success probabilities `n⁻ᵈ` with `d ∈ D`. -/
def Reduces (P Q : Primitive) (C : Q.Candidate → P.Candidate) (D : Set ℕ) : Prop :=
  ∀ ⦃Ω X Y : Type⦄ [Coded X] [Coded Y] ⦃O : Ω → X → Y⦄ (x : Ω → Q.Candidate) (A : Ω → ∀ n, Law (P.Adversary n)),
    Offers (fun _ => .nil) x O → (OffersRandom (fun p : Ω × ℕ => enc p.2) (fun p => A p.1 p.2) fun p => O p.1) →
    ∃ S : Ω → ∀ n, Law (Q.Adversary n), (OffersRandom (fun p : Ω × ℕ => enc p.2) (fun p => S p.1 p.2) fun p => O p.1) ∧
      ∀ ω, ∀ d ∈ D, Q.Implements (x ω) → P.Breaks (C (x ω)) (A ω) d → ∃ d', Q.Breaks (x ω) (S ω) d'

variable {P Q Q' R : Primitive} {C : Q.Candidate → P.Candidate} {D : Set ℕ}

theorem Reduces.single (h : Reduces P Q C .univ) (d : ℕ) : Reduces P Q C {d} := fun _ _ _ _ _ _ x A hx hA =>
  (h x A hx hA).imp fun _ => And.imp_right fun works ω d _ => works ω d trivial

/-- One of two ingredients may be replaced by a primitive from which it can be built. -/
theorem Reduces.replace {C : (Q.joint R).Candidate → P.Candidate} {F : Q'.Candidate → Q.Candidate}
    (h : Reduces P (Q.joint R) C D) (h' : Reduces Q Q' F .univ) (hF : IsConstruction Q Q' F) :
    Reduces P (Q'.joint R) (fun x => C (F x.1, x.2)) D := by
  intro Ω X Y _ _ O x A hx hA
  obtain ⟨S, hS, outer⟩ := h (fun ω => (F (x ω).1, (x ω).2)) A ((hF.1.offers hx.fst).pair hx.snd) hA
  obtain ⟨S', hS', inner⟩ := h' (fun ω => (x ω).1) (fun ω n => (S ω n).map Prod.fst) hx.fst hS.fst
  refine ⟨fun ω n => (S' ω n).prod ((S ω n).map Prod.snd), hS'.prod hS.snd, fun ω d mem valid breaks => ?_⟩
  simp only [Primitive.joint, Law.prod_map_fst, Law.prod_map_snd]
  obtain ⟨d', first | second⟩ := outer ω d mem ⟨hF.2 _ valid.1, valid.2⟩ breaks
  · exact (inner ω d' trivial valid.1 first).imp fun _ => .inl
  · exact ⟨d', .inr second⟩

/-- The adversary is a machine. -/
theorem preservesSecurity_of_reduces (h : ∀ d, Reduces P Q C {d}) (short : ShortAnswers Q.Candidate fun r => r)
    (presentable : Presentable Q.Adversary) (x : Q.Candidate) (valid : Q.Implements x) :
    PreservesSecurityOf P Q C x := by
  intro secure A hA d breaks
  obtain ⟨S, hS, works⟩ := h d (fun x => x) A (short.offers _ _)
    (hA.offersRandom (i := Prod.snd) (short.offers _ Prod.fst) PTree.self)
  exact (works x d rfl valid breaks).elim (secure S (short.blackBoxPPT presentable hS))

/-- The adversary is an oracle, whose answers may be trimmed if this does it no harm. -/
theorem Reduces.exists_machine (h : Reduces P Q C D) (short : ShortAnswers Q.Candidate fun r => r)
    (presentable : Presentable Q.Adversary) {cut : Answer (∀ n, P.Adversary n) → Answer (∀ n, P.Adversary n)}
    (short' : ShortAnswers (∀ n, P.Adversary n) cut) (trim : (∀ n, P.Adversary n) → ∀ n, P.Adversary n)
    (cuts : ∀ A q, ask (trim A) q = cut (ask A q))
    (harmless : ∀ x A d, P.Breaks (C x) (fun n => .pure (A n)) d → P.Breaks (C x) (fun n => .pure (trim A n)) d) :
    ∃ S : Q.Candidate × (∀ n, P.Adversary n) → ∀ n, Law (Q.Adversary n), BlackBoxPPT S ∧
      ∀ d ∈ D, ∀ x A, Q.Implements x → P.Breaks (C x) (fun n => .pure (A n)) d → ∃ d', Q.Breaks x (S (x, A)) d' := by
  have both := (short.prod short').offers_cut (fun _ => .nil) (fun ω => ω) (fun ω => (ω.1, trim ω.2))
    fun ω => Sum.rec (fun _ => rfl) fun q => congrArg Sum.inr (cuts ω.2 q)
  obtain ⟨S, hS, works⟩ := h (fun ω : Q.Candidate × ∀ n, P.Adversary n => ω.1) (fun ω n => .pure (trim ω.2 n))
    both.fst
    (.pure ((both.snd.pull (e' := fun p : _ × ℕ => enc p.2) Prod.fst (.const _)).apply (i := Prod.snd) PTree.self))
  exact ⟨S, (short.prod short').blackBoxPPT presentable hS,
    fun d mem x A valid breaks => works (x, A) d mem valid (harmless x A d breaks)⟩

end OneWayHelp

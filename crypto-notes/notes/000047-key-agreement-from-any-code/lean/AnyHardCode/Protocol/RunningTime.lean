import AnyHardCode.Basic.Draw
import AnyHardCode.Protocol.FairCoins
import AnyHardCode.Protocol.Secrecy

/-! # The parties and the simulator run in polynomial time -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {m K : α → ℕ} {D M Q R A B : α → Type} [∀ a, Coded (D a)] [∀ a, Coded (M a)]
  [∀ a, Coded (Q a)] [∀ a, Coded (R a)] [∀ a, Coded (A a)] [∀ a, Coded (B a)] {ι : Type} [Finite ι] [Coded ι]

/-- The staircases are short, and so are their data, and their procedures take polynomial time. -/
protected structure Staircase.Efficient (e : α → Tree) (S : ∀ a, Staircase (m a) (D a) (M a) (Q a) (R a)) : Prop where
  length : PTime e m
  data : Bounded e D
  memo : Bounded e M
  request : Bounded e Q
  answer : Bounded e R
  top : PApprox (ext e fun _ => F2) fun p => (S p.1).top p.2
  ask : PApprox (ext e fun _ => ℕ × F2) fun p => (S p.1).ask p.2.1 p.2.2
  relay : PApprox (ext e fun a => F2 × D a) fun p => (S p.1).relay p.2.1 p.2.2
  reply : PApprox (ext e fun a => F2 × Q a) fun p => (S p.1).reply p.2.1 p.2.2
  read : PApprox (ext e fun a => M a × R a) fun p => (S p.1).read p.2.1 p.2.2
  bottom : PTime (ext e D) fun p => (S p.1).bottom p.2

/-- The plans are short, and drawing and following them takes polynomial time. -/
protected structure Attempt.Efficient (e : α → Tree) (T : ∀ a, Attempt (m a) ι (A a) (B a)) : Prop where
  shortA : Bounded e A
  shortB : Bounded e B
  planA : PApprox e fun a => (T a).planA
  planB : PApprox e fun a => (T a).planB
  secret : PTime (ext e fun a => A a × ℕ × ι) fun p => (T p.1).secret p.2.1 p.2.2.1 p.2.2.2
  move : PTime (ext e fun a => B a × ℕ × ι) fun p => (T p.1).move p.2.1 p.2.2.1 p.2.2.2
  announce : PTime (ext e fun _ => ι → F2) fun p => (T p.1).announce p.2
  keeps : PTime (ext e fun a => A a × (ι → F2)) fun p => (T p.1).keeps p.2.1 p.2.2
  bitA : PTime (ext e A) fun p => (T p.1).bitA p.2
  bitB : PTime (ext e fun a => B a × (ι → F2)) fun p => (T p.1).bitB p.2.1 p.2.2

namespace Run
variable {S : ∀ a, Staircase (m a) (D a) (M a) (Q a) (R a)} {T : ∀ a, Attempt (m a) ι (A a) (B a)}

/-! ## The parties -/

instance {K : ℕ} {B M : Type} [Coded B] [Coded M] : Coded (Memory K ι B M) :=
  .comap (fun x => (x.key, x.plans, x.memos, x.read)) <| by rintro ⟨⟩ ⟨⟩; simp

theorem bounded_memory (hK : PTime e K) (hB : Bounded e B) (hM : Bounded e M) : Bounded e fun a => Memory (K a) ι (B a) (M a) :=
  .of_codes (by polytime) (fun _ x => (x.key, x.plans, x.memos, x.read)) fun _ _ => rfl

theorem draw_request (hS : Staircase.Efficient e S) :
    PApprox (ext e fun a => ℕ × (ι → D a) × Move ι) fun p => request (S p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  cases hS
  polytime

theorem draw_speak (hS : Staircase.Efficient e S) (hT : Attempt.Efficient e T) (hK : PTime e K) :
    PApprox (ext e fun a => F2 × (Fin (K a) → B a) × ℕ × (Fin (K a) × ι → D a)) fun p =>
      speak (S p.1) (T p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have := draw_request (ι := ι) hS
  cases hS
  cases hT
  polytime

theorem draw_alice (hS : Staircase.Efficient e S) (hT : Attempt.Efficient e T) (hK : PTime e K) :
    PApprox (ext e fun a => (Fin (K a) → A a) × FromBob (m a) (K a) ι (Q a)) fun p => alice (S p.1) (T p.1) p.2.1 p.2.2 := by
  cases hS
  cases hT
  polytime

theorem draw_bob (hS : Staircase.Efficient e S) (hT : Attempt.Efficient e T) (hK : PTime e K) :
    PApprox (ext e fun a => Memory (K a) ι (B a) (M a) × FromAlice (m a) (K a) ι (D a) (R a)) fun p =>
      bob (S p.1) (T p.1) p.2.1 p.2.2 := by
  have := draw_speak hS hT hK
  cases hS
  cases hT
  polytime

theorem efficient_conversation (hS : Staircase.Efficient e S) (hT : Attempt.Efficient e T) (hK : PTime e K) :
    Conversation.Efficient e fun a => conversation (K a) (S a) (T a) := by
  have := draw_alice hS hT hK
  have := draw_bob hS hT hK
  have := bounded_memory (ι := ι) hK hT.shortB hS.memo
  cases hS
  cases hT
  constructor <;> (try dsimp only [conversation]) <;> polytime

/-! ## The simulator -/

instance {m : ℕ} : Coded (Attempt.View m ι) :=
  .comap (fun v => (v.kind, v.secret, v.announced, v.kept)) <| by rintro ⟨⟩ ⟨⟩; simp

theorem draw_round (hS : Staircase.Efficient e S) (hK : PTime e K) :
    PApprox (ext e fun a => (Fin (K a) → Attempt.View (m a) ι) × Fin (m a)) fun p => round (S p.1) p.2.1 p.2.2 := by
  cases hS
  polytime

theorem draw_flatten {X : α → Type} [∀ a, Coded (X a)] {μ : ∀ a, Fin (m a) → Law (List (X a))} {last : ∀ a, List (X a)}
    (hm : PTime e m) (hμ : PApprox (ext e fun a => Fin (m a)) fun p => μ p.1 p.2) (hl : PTime e last) :
    PApprox e fun a => (Law.pi (μ a)).map fun l => (List.ofFn l).flatten ++ last a := by
  polytime

theorem draw_fromRound (hS : Staircase.Efficient e S) (hK : PTime e K) :
    PApprox (ext e fun a => (Fin (K a) → Attempt.View (m a) ι) × (Fin (K a) → Option F2)) fun p =>
      fromRound (S p.1) p.2.1 p.2.2 0 := by
  simp only [fromRound_zero]
  refine draw_flatten hS.length.weaken ?_ ?_ <;> polytime [draw_round (ι := ι) hS hK]

theorem ptime_view (hm : PTime e m) (hT : Attempt.Efficient e T) :
    (PTime (ext e fun a => A a × B a) fun p => (T p.1).view p.2) ∧
      PTime (ext e fun a => F2 × A a × B a) fun p => (T p.1).encrypt p.2.1 p.2.2 := by
  cases hT
  have kinds : PTime (ext e fun a => (A a × B a) × ℕ × ι) fun p => (T p.1).kinds p.2.1 p.2.2.1 p.2.2.2 := by polytime
  constructor <;> polytime

theorem ptime_decrypt (hT : Attempt.Efficient e T) (hK : PTime e K) :
    PTime (ext e fun a => (Fin (K a) → A a) × (Fin (K a) → Option F2)) fun p => (T p.1).decrypt p.2.1 p.2.2 := by
  polytime [hT.bitA]

theorem draw_session (hS : Staircase.Efficient e S) (hT : Attempt.Efficient e T) (hK : PTime e K) {X : α → Type}
    [∀ a, Coded (X a)] (tops : ∀ a, X a → (Fin (K a) × ι → F2) → Law (Fin (K a) × ι → D a))
    (first : PApprox (ext e fun a => X a × (Fin (K a) × ι → F2)) fun p => tops p.1 p.2.1 p.2.2) :
    PApprox (ext e X) fun p => session (S p.1) (T p.1) (tops p.1 p.2) := by
  obtain ⟨view, encrypt⟩ := ptime_view hS.length hT
  simp only [session, Law.bind_eq, Law.pure_eq, Function.comp_def]
  polytime [draw_fromRound (ι := ι) hS hK, ptime_decrypt hT hK, hT.planA, hT.planB, hT.secret]

variable [DecidableEq ι]

theorem efficient_simulate (hS : Staircase.Efficient e S) (hT : Attempt.Efficient e T) (hK : PTime e K) :
    PApprox (ext e D) fun p => simulate (K p.1) (S p.1) (T p.1) p.2 := by
  have play : PApprox (ext e fun a => ℕ × D a) fun p =>
      game (S p.1) (T p.1) fun v : Fin (K p.1) × ι → F2 => plant (S p.1).top v p.2.1 p.2.2 :=
    (draw_session hS hT hK (X := fun a => ℕ × D a) (fun a x v => plant (S a).top v x.1 x.2) (by polytime [hS.top])).map
      (by polytime)
  polytime

end Run
end AnyHardCode

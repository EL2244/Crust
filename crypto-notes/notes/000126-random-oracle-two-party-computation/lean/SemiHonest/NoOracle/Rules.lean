import Shared.Probability.Basic
import Shared.Cryptography.Ideal.Basic
import SemiHonest.Definitions

/-!
# A protocol from sampling rules

A protocol without an oracle is most easily described by the distribution of each message and of each output, given the
party's input and the messages so far. This file turns such rules into a `Protocol`. The tape of a party holds one sample,
drawn in advance, for every situation that the party might face.
-/

noncomputable section
namespace SemiHonest
open Classical Cryptography

variable {X Y M O OA OB α : Type}

/-- The first `n` messages, when Alice draws hers from `sayA` and Bob draws his from `sayB`. -/
def talk (sayA sayB : List M → Law M) : ℕ → Law (List M)
  | 0 => .pure []
  | n + 1 => (talk sayA sayB n).bind fun t => (if n % 2 = 0 then sayA t else sayB t).map fun m => t ++ [m]

namespace Rules

/-- The first `n` messages between two deterministic parties. -/
def play (a b : List M → M) : ℕ → List M
  | 0 => []
  | n + 1 => play a b n ++ [if n % 2 = 0 then a (play a b n) else b (play a b n)]

@[simp] theorem length_play (a b : List M → M) (n : ℕ) : (play a b n).length = n := by
  induction n <;> simp [play, *]

theorem play_congr {a b a' b' : List M → M} {n : ℕ} (h : ∀ t : List M, t.length < n → a' t = a t ∧ b' t = b t) :
    play a' b' n = play a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last := h (play a b n) (by simp)
    rw [play, play, ih fun t lt => h t (by omega), last.1, last.2]

variable [Finite X] [Finite Y] [Finite M]

/-- One sample for each input and each list of `n` messages. -/
def samples (rule : X → List M → Law α) (n : ℕ) : Law (X → List M → α) :=
  (Law.pi fun j : X × (Fin n → M) => rule j.1 (List.ofFn j.2)).map fun g x t =>
    if h : t.length = n then g (x, fun i => t[i]) else (rule x t).nonempty.some

theorem ex_samples (rule : X → List M → Law α) {n : ℕ} (x : X) {t : List M} (h : t.length = n) (φ : α → ℝ) :
    ((samples rule n).ex fun g => φ (g x t)) = (rule x t).ex φ := by
  subst h
  simp only [samples, Law.ex_map, dite_eq_left]
  rw [Law.ex_pi_apply (fun j : X × (Fin t.length → M) => rule j.1 (List.ofFn j.2))]
  simp

/-- Samples for the first `n` rounds, drawn independently for each round. -/
def strategy (say : X → List M → Law M) : ℕ → Law (X → List M → M)
  | 0 => samples say 0
  | n + 1 => (strategy say n).bind fun a => (samples say n).map fun g x t => if t.length = n then g x t else a x t

/-- Sampling in advance does not change the conversation. -/
theorem ex_play (sayA : X → List M → Law M) (sayB : Y → List M → Law M) (x : X) (y : Y) (n : ℕ) (φ : List M → ℝ) :
    ((strategy sayA n).ex fun a => (strategy sayB n).ex fun b => φ (play (a x) (b y) n)) =
      (talk (sayA x) (sayB y) n).ex φ := by
  induction n generalizing φ with
  | zero => simp [play, talk]
  | succ n ih =>
    have earlier (a b g g' : List M → M) :
        play (fun t => if t.length = n then g t else a t) (fun t => if t.length = n then g' t else b t) n = play a b n :=
      play_congr fun t lt => by simp [lt.ne]
    simp only [strategy, talk, play, Law.ex_bind, Law.ex_map, earlier, length_play, ite_true]
    rw [← ih]
    refine Law.ex_congr _ fun a => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun b => ?_)
    split_ifs <;> simp only [Law.ex_const]
    · exact ex_samples sayA x (length_play ..) fun m => φ (play (a x) (b y) n ++ [m])
    · exact ex_samples sayB y (length_play ..) fun m => φ (play (a x) (b y) n ++ [m])

/-- A distribution, regarded as one on the finite type of its possible outcomes. -/
def onSupport (μ : Law α) : Law μ.support :=
  μ.map fun a => if h : a ∈ μ.support then ⟨a, h⟩ else ⟨_, μ.support_nonempty.choose_spec⟩

theorem onSupport_map_val (μ : Law α) : (onSupport μ).map Subtype.val = μ := by
  rw [onSupport, Law.map_map]
  exact (μ.map_congr_support fun a h => by rw [dite_eq_left h]).trans μ.map_id

/-- The party that follows the rules `say` and `out` in a protocol with `R` messages. -/
def party (R : ℕ) (say : X → List M → Law M) (out : X → List M → Law O) : Party Empty (Word 0) M X O where
  Tape := ((strategy say R).prod (samples out R)).support
  tape := onSupport _
  say x r t := .ret (r.val.1 x t)
  output x r t := .ret (r.val.2 x t)

end Rules

namespace Protocol
variable [Finite X] [Finite Y] [Finite M] (R : ℕ) (pos : 0 < R) (sayA : X → List M → Law M) (sayB : Y → List M → Law M)
  (outA : X → List M → Law OA) (outB : Y → List M → Law OB)

/-- The protocol without an oracle in which `R` messages are drawn from `sayA` and `sayB`, and then the outputs from `outA` and
`outB`. -/
@[reducible] def ofRules : Protocol X Y OA OB where
  Point := Empty
  width := 0
  Message := M
  messages := R
  messages_pos := pos
  alice := Rules.party R sayA outA
  bob := Rules.party R sayB outB

theorem noOracle_ofRules : (ofRules R pos sayA sayB outA outB).NoOracle := ⟨Empty.elim⟩

open Rules in
theorem execute_ofRules (x : X) (y : Y) :
    (((ofRules R pos sayA sayB outA outB).execute x y).map fun e => (e.transcript, e.outputs)) =
      (talk (sayA x) (sayB y) R).bind fun t => ((outA x t).prod (outB y t)).map fun o => (t, o) := by
  have plays (H r s n) : (ofRules R pos sayA sayB outA outB).history H x r y s n = play (r.val.1 x) (s.val.1 y) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history, play, ih]; rfl
  ext φ
  let ψ (a : (X → List M → M) × (X → List M → OA)) (b : (Y → List M → M) × (Y → List M → OB)) (t : List M) :=
    φ (t, a.2 x t, b.2 y t)
  calc _ = ((onSupport ((strategy sayA R).prod (samples outA R))).map Subtype.val).ex fun a =>
        ((onSupport ((strategy sayB R).prod (samples outB R))).map Subtype.val).ex fun b =>
          ψ a b (play (a.1 x) (b.1 y) R) := by
        refine Eq.trans (Law.ex_congr (unif _) fun H => ?_) (Law.ex_const _ _)
        simp only [plays]
        rfl
    _ = _ := by
        simp only [onSupport_map_val, Law.ex_bind, Law.ex_map, Law.ex_prod, ψ]
        rw [← ex_play]
        refine Law.ex_congr _ fun a => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun b => ?_)
        rw [← ex_samples outA x (length_play ..)]
        exact Law.ex_congr _ fun g => ex_samples outB y (length_play ..) fun o => φ (_, _, o)

end Protocol
end SemiHonest

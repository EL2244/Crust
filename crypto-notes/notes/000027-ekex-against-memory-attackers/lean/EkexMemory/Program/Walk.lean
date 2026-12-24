import EkexMemory.Definitions.Run
import EkexMemory.Dialogue.Play
import EKEX.Cost

/-! # Each party finds its own way down the strategy

The endings so far say what the next dialogue is about. Together with Bob's coins they say whether he asks. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX
variable {n : ℕ} {C D : Type}

/-- One coin for each probability, so that a party can toss them before it knows which it will need. -/
abbrev Dice : Type := Chance → Bool

def dice : Law Dice := Law.pi fun c => coin c.value

/-- A dialogue that is not held counts as closed. -/
def endings (d : Dialogues n D) (i : Fin n) : Ending := (d i).elim .closed (·.2)

namespace Strategy

/-- The topics of the dialogues that are held, if these are their endings. -/
def topics : {n : ℕ} → Strategy n → (Fin n → Ending) → Fin n → Option Topic
  | _ + 1, node Q _ c o₁ o₀, h => Fin.cons (some Q) ((child c o₁ o₀ (h 0)).topics fun i => h i.succ)
  | _, _, _ => fun _ => none

/-- Whether Bob asks in each of them. -/
def asks : {n : ℕ} → Strategy n → Evidence → (Fin n → Dice) → (Fin n → Ending) → Fin n → Bool
  | _ + 1, node Q ask c o₁ o₀, e, u, h =>
    Fin.cons (u 0 (ask e)) ((child c o₁ o₀ (h 0)).asks (e.after Q.v (u 0 (ask e)) (h 0)) (fun i => u i.succ) fun i => h i.succ)
  | _, _, _, _, _ => fun _ => false

/-- His decision at the end. -/
def decision (q : ℚ) : {n : ℕ} → Strategy n → Odds → Evidence → (Fin n → Bool) → (Fin n → Ending) → Law (Option Bool)
  | _ + 1, node Q ask c o₁ o₀, w, e, asked, h =>
    (child c o₁ o₀ (h 0)).decision q (w.after q Q ask (h 0)) (e.after Q.v (asked 0) (h 0)) (fun i => asked i.succ) fun i => h i.succ
  | _, leaf r, w, e, _, _ => (coin (w.keep r e)).map fun keep => if keep then e.guess else none
  | _, discard, _, _, _, _ => .pure none

/-- The dialogues, once all coins are fixed. -/
def walk : {n : ℕ} → Strategy n → Evidence → (Fin n → Dice) → (Fin n → Topic → Bool → D × Ending) → Dialogues n D
  | _ + 1, node Q ask c o₁ o₀, e, u, talk =>
    let d := talk 0 Q (u 0 (ask e))
    Fin.cons (some d) ((child c o₁ o₀ d.2).walk (e.after Q.v (u 0 (ask e)) d.2) (fun i => u i.succ) fun i => talk i.succ)
  | _, _, _, _, _ => fun _ => none

/-- Only the earlier endings matter. -/
theorem along_congr (S : Strategy n) {h h' : Fin n → Ending} {i : Fin n} (same : ∀ j < i, h j = h' j) :
    S.topics h i = S.topics h' i ∧ ∀ e u, S.asks e u h i = S.asks e u h' i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases S with
    | discard => simp [topics, asks]
    | node Q ask c o₁ o₀ =>
      cases i using Fin.cases with
      | zero => simp [topics, asks]
      | succ i =>
        have later := ih (child c o₁ o₀ (h' 0)) (i := i) fun j lt => same j.succ (Fin.succ_lt_succ_iff.2 lt)
        simp only [topics, asks, Fin.cons_succ, same 0 i.succ_pos, later, implies_true, and_self]

theorem walk_apply (S : Strategy n) (e u) (talk : Fin n → Topic → Bool → D × Ending) (i : Fin n) : S.walk e u talk i =
    (S.topics (endings (S.walk e u talk)) i).map fun Q => talk i Q (S.asks e u (endings (S.walk e u talk)) i) := by
  induction n generalizing e with
  | zero => exact i.elim0
  | succ n ih =>
    cases S with
    | discard => simp [topics, walk]
    | node Q ask c o₁ o₀ =>
      cases i using Fin.cases with
      | zero => simp [topics, asks, walk]
      | succ i =>
        simp only [topics, asks, walk, endings, Fin.cons_succ, Fin.cons_zero, Option.elim_some]
        exact ih ..

/-- **All coins but the last may be tossed in advance.** -/
theorem play_eq_walk (q : ℚ) (S : Strategy n) (μ : Fin n → Law C) (talk : Fin n → C → Topic → Bool → D × Ending) (w e) :
    S.play q (fun i Q asks => (μ i).map (talk i · Q asks)) w e = (Law.pi fun _ => dice).bind fun u => (Law.pi μ).bind fun c =>
      let d := S.walk e u fun i => talk i (c i)
      (S.decision q w e (S.asks e u (endings d)) (endings d)).map (d, ·) := by
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_bind, Law.ex_map]
  induction n generalizing w e with
  | zero => cases S <;> simp [ex_play_leaf, decision, walk, Law.ex_pure, Law.ex_map]
  | succ n ih =>
    cases S with
    | discard => simp [decision, walk, Law.ex_pure]
    | node Q ask c o₁ o₀ =>
      rw [ex_play_node, Law.pi_finCons, Law.pi_finCons μ, ← Law.ex_pi_apply (fun c : Chance => coin c.value) (ask e)]
      simp only [Law.ex_bind, Law.ex_map, ih]
      refine Law.ex_congr dice fun first => (Law.ex_comm ..).trans ?_
      simp only [decision, asks, walk, endings, Fin.cons_succ, Fin.cons_zero, Option.elim_some]
      rfl

/-! ## Circuits

There are only 4⁸ sequences of endings, so a circuit can treat each by itself. -/

deriving instance Fintype for Ending
instance : Nonempty Ending := ⟨.closed⟩
instance : Faithful Ending := faithful_writtenAs (by rintro (_ | (_ | _) | _) (_ | (_ | _) | _) <;> decide)
instance : Bits Topic := writtenAs fun Q => (Q.v, Q.γ, Q.φ)
instance : Nonempty Topic := ⟨⟨false, 0, 0⟩⟩

theorem card_endings : Fintype.card (Fin 8 → Ending) ≤ 2 ^ 16 := by rw [Fintype.card_fun]; decide

theorem circuit_topics (S : Strategy 8) : HasCirc (fun h => S.topics h) (2 ^ 30) :=
  (Circuit.cases (a := fun h => h) (f := fun _ h => S.topics h) (l := 2 ^ 14) Circuit.input card_endings (by circuit)
    fun _ => Circuit.const _).mono (by norm_num)

theorem circuit_asks_along (few : n ≤ 8) (S : Strategy n) (e h) : HasCirc (fun u => S.asks e u h) (4 ^ n * 100) := by
  induction n generalizing e with
  | zero => exact ((Circuit.const Fin.elim0).congr fun _ => funext (·.elim0)).mono (by omega)
  | succ n ih =>
    cases S with
    | discard => simp only [asks]; exact (Circuit.const _).mono (by omega)
    | node Q ask c o₁ o₀ =>
      have one : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by decide)
      have first : HasCirc (fun u : Fin (n + 1) → Dice => u 0 (ask e)) 0 := Circuit.entry (Circuit.entry Circuit.input 0) _
      have later (asked) := Circuit.after (ih (by omega) (child c o₁ o₀ (h 0)) (e.after Q.v asked (h 0)) fun i => h i.succ) _
        (Circuit.table (n := n) (fun (u : Fin (n + 1) → Dice) (i : Fin n) => u i.succ) (by simp) fun _ => Circuit.entry Circuit.input _)
      have either := Circuit.cases (n := 2) (l := 100) first (by simp) (by simp [len_fun, len_bool]; omega) later
      exact ((Circuit.after Circuit.cons _ (Circuit.pair first either)).mono (by omega)).congr fun _ => by rw [asks]; rfl

theorem circuit_asks (S : Strategy 8) (e) : HasCirc (fun x : _ × _ => S.asks e x.1 x.2) (2 ^ 40) :=
  (Circuit.cases (a := fun x : _ × _ => x.2) (f := fun x h => S.asks e x.1 h) (l := 100) Circuit.snd card_endings (by circuit)
    fun h => Circuit.after (S.circuit_asks_along le_rfl e h) _ Circuit.fst).mono (by norm_num)

theorem samples_decision (q) (S : Strategy 8) (w e) : Samples (fun x : _ × _ => S.decision q w e x.1 x.2) (2 ^ 60) :=
  have fixed (μ : Law (Option Bool)) : Samples (fun _ : (Fin 8 → Bool) × (Fin 8 → Ending) => μ) (2 ^ 30) := by circuit
  (Samples.cases (a := fun x : (Fin 8 → Bool) × (Fin 8 → Ending) => x) (K := fun _ x => S.decision q w e x.1 x.2) (n := 2 ^ 8 * 2 ^ 16) (l := 100)
    Circuit.input (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp) card_endings) (by circuit) fun _ => fixed _).mono (by norm_num)

end Strategy
end EkexMemory

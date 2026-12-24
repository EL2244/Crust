import EKEX.Sessions.Classical.Queries
import EKEX.Sessions.Classical.Reversible
import EKEX.Sessions.ViewCircuits

/-! # Counting Eve's guesses is a test about as large as Eve -/

noncomputable section
namespace EKEX.Setting
open Complexity
variable {In : Type} [Bits In] {n N s : ℕ} {P : Protocol} (C : Setting P In n) (G : EKEX.GateSet) (hW : P.runs ≤ 696)
  {queries : Hash → In × Keys n → Fin N → Block}

/-- The two counts of Eve's queries that match `x`, in binary. -/
def counts (queries : Hash → In × Keys n → Fin N → Block) (J : Finset (Fin P.runs)) (o : Fin P.runs) (H : Hash)
    (v : In × Keys n) (x : Fin P.runs → Bool) (digit : Bool × Fin 256) : Bool :=
  (matching J o x (List.ofFn fun i => stringIn hW (queries H v i)) digit.1).testBit digit.2

theorem sizedTest_counts (circuit : HashCirc queries s) (J : Finset (Fin P.runs)) (o : Fin P.runs) :
    SizedTest G (fun H d => .pure (counts hW queries J o H (C.read d) (C.string d))) (s + N * (2 * J.card + 12) + 2 ^ 74) 0 := by
  have all := IsProj.id (α := (C.Wire → Bool) × (Fin N → Block))
  have count := (IsProj.pi fun digit : Bool × Fin 256 =>
      (IsProj.apply digit.2).comp (IsProj.apply (δ := fun _ : Bool => Fin 256 → Bool) digit.1)).comp_circ <|
    (Tally.matches_on J o 256 N).comp_proj <|
      (IsProj.pi fun i : Fin N => (isProj_stringIn hW).comp ((IsProj.apply i).comp all.snd)).prodMk (C.isProj_string.comp all.fst)
  refine ⟨_, _, (((HashCirc.gates (C.isProj_read.hasCirc (s := 0))).andThen circuit).share (.gates count)).tests G, ?_, by simp⟩
  have wires : (Fintype.card C.Wire : ℝ) ≤ 2 ^ 61 := by exact_mod_cast C.card_wire hW
  rw [Fintype.card_prod Bool, Fintype.card_bool, Fintype.card_fin]
  push_cast
  linarith

theorem amplifiesCounts (short : len P.Messages ≤ 2 ^ 60) (circuit : HashCirc queries s) (y : Block) {k slack : ℕ} {U V : ℝ}
    (hU : s + N * (2 * k + 12) + 2 ^ 87 * (10 * slack + 6) ≤ U) (hV : 2 ^ 98 * (slack + 1) ≤ V) :
    (observers G).AmplifiesCounts (C.guesses hW queries y) k U V slack := by
  intro J o few α _ pre post input before after
  have two := len_answer
  have size₁ : len (P.Messages × (Fin P.runs → Bool)) ≤ 2 ^ 61 := by rw [len_prod, len_fun, len_bool, Fintype.card_fin]; omega
  have run := (C.sizedTest hW (fun H v x => .pure (counts hW queries J o H v x)) (C.sizedTest_counts G hW circuit J o) (.const y)).comp
    ((IsProj.id (α := α × (P.Messages × (Fin P.runs → Bool)) × Option Bool)).snd.fst.hasCirc (s := 0)) (by omega)
  have all := IsProj.id (α := (α × (P.Messages × (Fin P.runs → Bool)) × Option Bool) × (Bool × Fin 256 → Bool))
  have answer := (after.sizedTest (G := G) (by omega)).comp (((IsProj.pi fun v : Bool => IsProj.pi fun d : Fin 256 =>
    (IsProj.apply (v, d)).comp all.snd).prodMk all.fst.snd.snd).hasCirc (s := 0))
    (by simp only [len_prod, len_fun, len_bool, two, Fintype.card_bool, Fintype.card_fin]; omega)
  have fewer : (N : ℝ) * J.card ≤ N * k := mul_le_mul_of_nonneg_left (Nat.cast_le.2 few) N.cast_nonneg
  have whole := ((before.sizedTest (by rw [len_prod]; omega)).bind (run.bind answer)).amplifies
    (U := U) (V := V) input (by push_cast; linarith) (by push_cast; linarith)
  refine (congrArg (fun K => (observers G).Amplifies K U V) (funext fun x => ?_)).mp whole
  exact Law.bind_comm (unif Hash) (pre x) _

end EKEX.Setting

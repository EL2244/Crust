import NodeHiding.HidingDefinitions
/-! The proof system as an IOP.  Message 0 is empty: root and key belong to the
compiler.  After the trace has ended the messages are none. -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)

/-- prefixes on which the prover goes on, and those on which the trace goes on -/
def InLive (cs : List (Coin F)) : Prop := Live S (feed cs) cs.length
def InCut (cs : List (Coin F)) : Prop := Cut S (feed cs) cs.length

def iop [Finite K] [Finite F] :
    IOP (Fin 8 → K) (ℕ → ℕ → K) (Mask K F) (Option (Vw K F)) (Coin F) (Fin n0) (Fin 55 → K) where
  R := Sat S P
  n := 43
  rnd _ := 0
  coins _ _ := unif (Mask K F)
  msg _ W μ cs := if InCut S cs then some (prover S P W μ cs) else none
  leaf _ W μ _ t := S.col (colU S (put μ.1 W) (nat μ.2) t)
  opened _ _ cs t := cs.length = 42 ∧ InCut S cs ∧ ∃ j, ((feed cs 41).t.map fun e => e j) = some t
  ans _ ms cs t := if h : ∃ j, ((feed cs 41).t.map fun e => e j) = some t
    then S.col (ms.head?.join.elim 0 fun v => v.U h.choose) else 0
  honest := by
    rintro x W μ cs t - - ⟨l, g, h⟩
    have s := h.choose_spec
    rw [dif_pos h, if_pos g]
    generalize h.choose = j at s
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp s
    simp only [List.head?_cons, Option.join_some, Option.elim_some, prover, part, l, if_true, view, he]
end NodeHiding

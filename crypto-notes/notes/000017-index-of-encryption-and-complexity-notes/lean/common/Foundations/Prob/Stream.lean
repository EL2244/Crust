import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Hiding

/-! Iterating a generator with one bit of stretch on its state (Blum and Micali). -/

noncomputable section

namespace Pke

variable {K : Type} {G : K → K × F2} {j s s' T : ℕ} {ε : ℝ}

/-- The output bits of the first `j` steps. -/
def stream (G : K → K × F2) (j : ℕ) (k : K) : V j := fun i => (G ((fun k => (G k).1)^[i] k)).2

theorem stream_succ (k : K) : stream G (j + 1) k = Fin.cons (G k).2 (stream G j (G k).1) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

variable [Bits K]

private theorem isProj_cons : IsProj fun p : F2 × V j => (Fin.cons p.1 p.2 : V (j + 1)) := by fun_prop

/-- A circuit that extends the output of one step by `j` more steps. -/
private theorem hasCirc_cons_stream (h : HasCirc (stream G j) T) :
    HasCirc (fun p : K × F2 => (Fin.cons p.2 (stream G j p.1) : V (j + 1))) T :=
  isProj_cons.comp_circ (((IsProj.id.snd.hasCirc (s := 0)).prodMk (h.comp_proj IsProj.id.fst)).mono (by omega))

theorem hasCirc_stream (hc : HasCirc G T) : HasCirc (stream G j) (j * T) := by
  induction j with
  | zero => exact IsProj.hasCirc fun i => i.1.elim0
  | succ j ih => exact (((hasCirc_cons_stream ih).comp hc).congr stream_succ).mono (add_one_mul j T).ge

theorem Pseudorandom.stream [Finite K] [Nonempty K] (h : Pseudorandom s ε G) (hc : HasCirc G T) (hs : s' + j * T ≤ s) :
    Pseudorandom s' (j * ε) (stream G j) := by
  induction j with
  | zero => exact (Pseudorandom.of_law_eq (Subsingleton.elim _ _)).mono le_rfl (by simp)
  | succ j ih =>
    have le : s' + j * T ≤ s := le_trans (by rw [add_one_mul]; omega) hs
    have first := h.coins_circ (hasCirc_cons_stream (hasCirc_stream hc)) le
    have rest := ((Pseudorandom.id.pair fun _ => ih le).comp_key
      (law_bijective (Equiv.prodComm K F2).bijective)).map_proj isProj_cons
      (law_bijective (Fin.consEquiv fun _ => F2).bijective)
    rw [funext stream_succ]
    exact Indist.mono (first.trans rest) le_rfl (by push_cast; linarith)

end Pke

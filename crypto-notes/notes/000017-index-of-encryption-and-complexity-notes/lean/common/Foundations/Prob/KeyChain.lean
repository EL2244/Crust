import Foundations.Bits.Strings
import Foundations.Prob.Hiding

/-! Chains of independent keys, in which each next key is masked by the state that a generator outputs on the
key before it. Given these links, the output bits at all keys make up a Blum–Micali stream with a shift of
the state at every step. -/

noncomputable section

namespace Pke

variable {K : Type} [AddCommGroup K] {G : K → K × F2} {j s s' T : ℕ} {ε : ℝ}

/-- The output bits of `j` steps, where step `t` adds `Λ t` to the state. -/
def shiftedStream (G : K → K × F2) : (j : ℕ) → (Fin j → K) → K → V j
  | 0, _, _ => 0
  | j + 1, Λ, k => Fin.cons (G k).2 (shiftedStream G j (Fin.tail Λ) ((G k).1 + Λ 0))

/-- The links of a key chain: the state output on each key plus the next key. -/
def links (G : K → K × F2) (c : Fin (j + 1) → K) : Fin j → K := fun t => (G (c t.castSucc)).1 + c t.succ

/-- Two chains with the same first key and the same links are equal. -/
theorem eq_of_links_eq {c c' : Fin (j + 1) → K} (first : c 0 = c' 0) (h : links G c = links G c') : c = c' := by
  funext t
  induction t using Fin.induction with
  | zero => exact first
  | succ t ih => simpa only [links, ih, add_right_inj] using congrFun h t

variable [Bits K] [LinearBits K]

/-- Started at the first key and shifted by the links, the stream follows the chain. -/
theorem shiftedStream_links (c : Fin (j + 1) → K) :
    shiftedStream G j (links G c) (c 0) = fun t => (G (c t.castSucc)).2 := by
  induction j with
  | zero => exact Subsingleton.elim _ _
  | succ j ih =>
    have next : (G (c 0)).1 + links G c 0 = Fin.tail c 0 := LinearBits.add_add_cancel_left ..
    rw [shiftedStream, next, show Fin.tail (links G c) = links G (Fin.tail c) from rfl, ih]
    exact funext fun t => Fin.cases rfl (fun _ => rfl) t

theorem hasCirc_shiftedStream (hc : HasCirc G T) :
    HasCirc (fun p : (Fin j → K) × K => shiftedStream G j p.1 p.2) (j * (T + len K)) := by
  induction j with
  | zero => exact IsProj.hasCirc fun i => i.1.elim0
  | succ j ih =>
    let Q := ((Fin (j + 1) → K) × K) × K × F2
    have state : HasCirc (fun q : Q => q.2.1 + q.1.1 0) _ :=
      (IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop))
    have rest := ih.comp ((IsProj.hasCirc (s := 0) (f := fun q : Q => Fin.tail q.1.1) (by fun_prop)).prodMk state)
    have cons : IsProj fun p : F2 × V j => (Fin.cons p.1 p.2 : V (j + 1)) := by fun_prop
    have step := cons.comp_circ ((IsProj.hasCirc (s := 0) (f := fun q : Q => q.2.2) (by fun_prop)).prodMk rest)
    exact ((hc.comp_proj IsProj.id.snd).share step).mono (by rw [add_one_mul]; omega)

theorem Pseudorandom.shiftedStream [Finite K] (h : Pseudorandom s ε G) (hc : HasCirc G T)
    (hs : s' + j * (T + len K) ≤ s) (Λ : Fin j → K) : Pseudorandom s' (j * ε) (shiftedStream G j Λ) := by
  induction j with
  | zero => exact (Pseudorandom.of_law_eq (Subsingleton.elim _ _)).mono le_rfl (by simp)
  | succ j ih =>
    have le : s' + j * (T + len K) ≤ s := le_trans (by rw [add_one_mul]; omega) hs
    have cons : IsProj fun p : F2 × V j => (Fin.cons p.1 p.2 : V (j + 1)) := by fun_prop
    have circ := cons.comp_circ ((IsProj.id.snd.hasCirc (s := 0)).prodMk ((hasCirc_shiftedStream hc).comp_proj
      (f := fun p : K × F2 => (Fin.tail Λ, p.1)) (by fun_prop)))
    have first := (h.add_const (Λ 0, 0)).coins_circ circ (s' := s') (by omega)
    have rest := ((Pseudorandom.id.pair fun _ => ih le (Fin.tail Λ)).comp_key
      (law_bijective (Equiv.prodComm K F2).bijective)).map_proj cons
      (law_bijective (Fin.consEquiv fun _ => F2).bijective)
    simp only [Prod.snd_add, add_zero] at first
    exact Indist.mono (first.trans rest) le_rfl (by push_cast; linarith)

end Pke

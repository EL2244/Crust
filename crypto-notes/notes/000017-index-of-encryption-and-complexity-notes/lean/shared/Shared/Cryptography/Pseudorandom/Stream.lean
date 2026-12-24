import Shared.Cryptography.Pseudorandom.Basic

/-!
# Generators at one length

A generator that gains one bit gives any number of bits when it is iterated on its state (Blum and Micali). A generator
whose output is much longer than its seed is one-way.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {K Y : Type} {G : K → K × F2} {m S S' c : ℕ} {ε : ℝ}

/-- The output bits of the first `m` steps. -/
def stream (G : K → K × F2) (m : ℕ) (k : K) : Str m := fun i => (G ((fun k => (G k).1)^[i] k)).2

theorem stream_succ (k : K) : stream G (m + 1) k = Fin.cons (G k).2 (stream G m (G k).1) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

variable [Bits K]

private theorem isProj_cons : IsProj fun p : Str m × F2 => (Fin.cons p.2 p.1 : Str (m + 1)) := by fun_prop

/-- A circuit that extends the output of one step by `m` more steps. -/
private theorem hasCirc_cons_stream (h : HasCirc (stream G m) c) :
    HasCirc (fun p : K × F2 => (Fin.cons p.2 (stream G m p.1) : Str (m + 1))) c :=
  isProj_cons.comp_circ ((h.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))

theorem hasCirc_stream (circ : HasCirc G c) : HasCirc (stream G m) (m * c) := by
  induction m with
  | zero => exact IsProj.hasCirc fun i => i.1.elim0
  | succ m ih => exact (((hasCirc_cons_stream ih).comp circ).congr stream_succ).mono (add_one_mul m c).ge

variable [Finite K] [Nonempty K]

/-- **Stretching a generator.** -/
theorem Pseudorandom.stream (h : Pseudorandom (law G) S ε) (circ : HasCirc G c) (hS : S' + m * c ≤ S) :
    Pseudorandom (law (stream G m)) S' (m * ε) := by
  induction m with
  | zero => exact .of_eq (Subsingleton.elim _ _) (by simp)
  | succ m ih =>
    have le : S' + m * c ≤ S := le_trans (by rw [add_one_mul]; omega) hS
    have rest := ((ih le).prod (.of_eq (X := F2) law_id le_rfl)).map_proj isProj_cons
      (law_bijective ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => F2)).bijective)
    rw [← law_pair] at rest
    rw [funext stream_succ]
    exact (h.map rest (hasCirc_cons_stream (hasCirc_stream circ)) le).mono le_rfl (by push_cast; linarith)

/-- **A generator is one-way,** since few uniform strings have a preimage. -/
theorem Pseudorandom.oneWay [Bits Y] [Faithful Y] [Finite Y] [Nonempty Y] {G : K → Y} (h : Pseudorandom (law G) S ε)
    (circ : HasCirc G c) (hS : c + S' + 2 * len Y ≤ S) : OneWay G S' (ε + Nat.card K / Nat.card Y) := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite Y
  intro A hA
  have gap := (abs_le.1 (h _ (((circ.comp hA).eqTest (IsProj.id.hasCirc (s := 0))).mono hS))).2
  have rare : ((unif Y).pr fun y => G (A y) = y) ≤ Nat.card K / Nat.card Y := by
    rw [pr_unif, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    gcongr
    exact Finset.card_le_card_of_injOn A (fun _ _ => by simp) fun y hy y' hy' e => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
      rw [← hy, e, hy']
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, pr_law] at gap
  linarith

end Cryptography

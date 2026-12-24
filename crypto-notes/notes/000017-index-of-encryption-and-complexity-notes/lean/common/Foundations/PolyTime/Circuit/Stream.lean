import Foundations.Prob.Stream
import Foundations.PolyTime.Circuit.Sized

/-! A circuit, written in polynomial time, for the stream of a generator with one bit of stretch. -/

noncomputable section

namespace Pke.Unif

variable {α : Type} {e : α → Tree} {K : α → Type} [∀ a, Bits (K a)] [∀ a, Coded (Idx (K a))] {j s : α → ℕ}
  {G : ∀ a, K a → K a × F2}

/-- The state consists of the key and the bits produced so far. -/
theorem UCirc.stream (h : UCirc e G s) (hK : Listed e fun a => Idx (K a)) (hj : PTime e j) :
    UCirc e (fun a => stream (G a) (j a)) fun a => j a * s a := by
  let state (a) (i : ℕ) (k : K a) : K a × V (j a) :=
    ((fun k => (G a k).1)^[i] k, fun t => if t.1 < i then Pke.stream (G a) (j a) k t else 0)
  have next : UCirc (ext e fun a => Fin (j a)) (fun p (q : K p.1 × K p.1 × V (j p.1)) => G p.1 q.2.1) fun p => s p.1 :=
    (h.pull Sigma.fst ptree_ext).comp_proj (by ptime)
  have step := next.share (t := fun _ => 0)
    (g := fun p q => ((q.2.1, fun t => if t = p.2 then q.2.2 else q.1.2.2 t) : K p.1 × V (j p.1)))
    (UProj.uCirc (by ptime))
  have run := UCirc.iterate (st := state) (s := s) (t := fun _ => 0)
    (step := fun a i q => ((G a q.2.1).1, fun t => if t = i then (G a q.2.1).2 else q.2.2 t)) hj (by ptime)
    (UProj.uCirc (.congr (f := fun a k => (k, fun _ => 0)) (by ptime) fun _ _ => by simp [state])) step fun a i k => by
    refine Prod.ext (Function.iterate_succ_apply' ..) (funext fun t => ?_)
    by_cases eq : t = i
    · simp [state, eq, Pke.stream]
    · have : t.1 < i + 1 ↔ t.1 < i := by have := Fin.val_ne_of_ne eq; omega
      simp [state, eq, this]
  exact ((UProj.id.snd.comp_circ run).congr fun a k => funext fun t => by simp [state]).mono (by simp)

end Pke.Unif

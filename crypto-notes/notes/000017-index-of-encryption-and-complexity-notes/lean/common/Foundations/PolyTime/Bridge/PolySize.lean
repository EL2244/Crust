import Foundations.Bridge.PolySize
import Foundations.PolyTime.Bridge.PolyTime
import Foundations.PolyTime.Machine.Circuit

/-! Polynomial size follows from polynomial time, even relative to polynomially long advice. -/

noncomputable section

namespace Pke.Unif

open Notions (Algorithm PolySize PolyTime)

/-- An algorithm that is polynomial time relative to polynomially long advice has polynomial size. -/
theorem polySize_of_ptime {a b : ℕ → ℕ} {f : Algorithm a b} {e : ℕ → Tree} (small : PBound enc fun t => (e t).size)
    (ha : PTime e a) (hb : PTime e b) (hf : PTime (ext e fun t => Fin (a t) → F2) fun p => f p.1 p.2) : PolySize f :=
  let ⟨s, hs, circ⟩ := hf.hasCirc (by ptime) (by ptime)
  polySize_iff.2 ⟨pbound_iff_polyBd.1 (ha.pbound.pull_of_size id small),
    pbound_iff_polyBd.1 (hb.pbound.pull_of_size id small), s, pbound_iff_polyBd.1 (hs.pull_of_size id small), circ⟩

theorem polySize_of_polyTime {a b : ℕ → ℕ} {f : Algorithm a b} (h : PolyTime f) : PolySize f := by
  obtain ⟨la, lb, -, -, rfl, rfl, -⟩ := id h
  exact polySize_of_ptime .size (ptime_lenExpr la) (ptime_lenExpr lb) (.call h PTime.self.weaken .var)

end Pke.Unif

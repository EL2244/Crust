import Isa.ReachLemmas
/-! # `ValidR.of_reach` for a contract that keeps silent on the place of x86's rsp -/
namespace Isa
open Core X86

theorem ValidR.of_reach64 {env p c P R} (own : ∀ r ∈ c.regions, p.data.length ≤ r.base)
    (regs : ∀ l, l < Loc.count → l ≠ 4 → ∃ v, (Place.reg l, v) ∈ c.post)
    (cells : ∀ r ∈ c.writable, ∀ o, r.lo ≤ o → o < r.hi → ∃ v, (Place.cell r.base (o / 8), v) ∈ c.post)
    (h : ∀ β x s, Outer env p c β p.data.length (c.all p) [] → c.Pre env p β x s → P x → Reach env p c β s fun s' =>
      ∃ y, R x y ∧ c.exit.Is env β x y s'.rip ∧ s'.reg 4 = s.reg 4 ∧ ∀ e ∈ c.post, Place.Is env β (c.all p) x y s' e) :
    ValidR env p c P R := fun β x s u L pre px => by
  obtain ⟨n, s', tr, a, b, ⟨m, hi⟩, y, r, e, k4, pl⟩ := h β x s ⟨L, rfl, fun _ h => h, nofun, own⟩ pre px u
  refine ⟨n, s', tr, y, a, ⟨e, pl, fun l hl => ?_, fun ad => ?_⟩, r, b⟩
  · by_cases q : l = 4
    · exact q ▸ k4
    · refine hi l (Nat.le_of_not_lt fun k => ?_)
      obtain ⟨v, hv⟩ := regs l k q; exact hl v hv
  · rcases m ad with q | ⟨r, hr, o, h1, h2, q⟩
    · exact Or.inl q
    · exact Or.inr ⟨r, (List.mem_filter.1 hr).1, (List.mem_filter.1 hr).2, o, ⟨rfl, h1, h2⟩, q, cells r hr o h1 h2⟩

end Isa

import LinkProofs.NodePorts
import LinkStatement.RowsToSafe
/-! The joined sentence. -/
namespace PrimeDesign.CircuitLink
theorem chained_of {ts ld pt sg} {P : Arx} {cv S E M reg} (h0 : Signs ts sg) (sc : HashSigner.Scheme P.full S E) (h1 : ∀ a, ts P a (M a) = true)
    (h2 : ∀ x ∈ reg, (ld ⟨P.cmp, cv⟩ (Line.f x) = some [(x.f.one, 1)] ∧ pt ⟨P.cmp, cv⟩ x.f x.id x.ps = true) ∧ sg S ⟨P.cmp, cv⟩ x.f = true) :
    ∀ {es}, Proved ⟨P.cmp, cv⟩ M reg es → Chained ⟨P.cmp, cv⟩ ts ld pt E es ∧ ∀ n ∈ es.map (·.toNode), HashSigner.Signed P.full S n
  | [], _ => ⟨trivial, fun _ h => by cases h⟩
  | n :: _, ⟨⟨x, m, e⟩, a, c, d⟩ => by
    have e1 : n.f = x.f := congrArg (·.f) e
    have e2 : n.id = x.id := congrArg (·.id) e
    have e3 : n.ps = x.ps := congrArg (·.ps) e
    have k := h2 x m
    rw [← e1, ← e2, ← e3] at k
    have s := h0 P cv M S n.toNode (h1 _) k.2 a
    have t := chained_of h0 sc h1 h2 d
    refine ⟨⟨⟨.inr ⟨P, M, rfl, h1 _, a⟩, ⟨_, k.1.1, (ev_col _).trans a.1⟩, fun p hp => ?_⟩, k.1.2, c, t.1⟩, List.forall_mem_cons.mpr ⟨s, t.2⟩⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, u⟩ := s.2 q hq
    exact ⟨_, sc _ _ g (u _ s.1)⟩
theorem whole_of {ts ld pt sg} (h0 : Signs ts sg) (h1 : Linked ts ld) (h2 : Tied ts ld) (h3 : Ported ts ld pt) : Whole (passAll ts ld pt sg) := ⟨h1.1, fun P cv S M reg E es hs acc bs N r => by
  intro z ns a fr sc hw hp hx L
  simp only [passAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at a
  have u := chained_of h0 sc (fun b => by cases b; exact a.1.1; exact a.1.2) a.2 hp
  refine ⟨u.2, (h3 z E es hs u.1).imp_right fun ⟨t, k⟩ => ?_⟩
  have hx : ∀ s ∈ r.owed, ∀ t ∈ mined bs, ∀ q ∈ t.2.stamp, acc s.1 s.2 q.proof → swap (E.H (.hd, [15, s.1, s.2])) ∈ ns.map (·.root) := fun s u t v q w x => by
    obtain ⟨l, c, d, e, g⟩ := hx s u t v q w x
    obtain ⟨m, hm, g⟩ := List.mem_map.mp g
    exact List.mem_map.mpr ⟨_, List.mem_map_of_mem hm, ((k m hm).1 l ⟨d, .inl c⟩ g.symm).2.2.symm.trans e⟩
  rcases h1.2 z E ns acc bs N r fr hw t hx with c | c | c | c
  · exact .inl c
  · exact .inr (.inl c)
  · exact .inr (.inr (.inl c))
  · exact (h2 z E ns acc bs N r fr hw t hx).imp_right (·.imp_right (·.imp_right (⟨c, ·⟩)))⟩
end PrimeDesign.CircuitLink

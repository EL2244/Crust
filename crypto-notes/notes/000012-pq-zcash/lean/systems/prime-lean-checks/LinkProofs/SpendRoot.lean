import LinkProofs.ListTestGather
/-! Row SpendRoot. -/
namespace PrimeDesign.CircuitLink
attribute [local irreducible] swap Dv.val ev md
theorem spendRoot_ok : Rule.Sound ⟨12, 0, spendRoot⟩ := fun X y E C base l r o w _ hl _ => by
  obtain ⟨l1, _, _, l2⟩ := hl (by decide)
  rw [hf12 l1] at l2
  refine (sums_fin w).bind fun s ⟨lD, lL, lR, hD, hL, hR, f⟩ => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 =>
    (eqd_ok w.toOk).bind fun _ e3 => (hh_ok w.toOk).bind ?_
  rintro ⟨u, pk⟩ ⟨⟨ak, _, (rfl : u = _), nk, _, rfl, rfl⟩, c1⟩
  refine (eqd_ok w.toOk).bind fun _ e4 => (hh_ok w.toOk).bind ?_
  rintro ⟨u, al⟩ ⟨⟨th, _, (rfl : u = _), _, rfl, rfl⟩, c2⟩
  refine (hh_ok w.toOk).bind ?_
  rintro ⟨u, rk⟩ ⟨⟨_, (rfl : u = _), _, rfl, rfl⟩, c3⟩
  refine (dg_ok w).bind fun d ⟨n1, n2, _, sw, hd⟩ => (extra_ok w.toOk).bind fun _ ex => actOut_ok w.toOk ?_
  rw [ev_nil, show (0 : K).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  have g : ([ak, nk], pk).1[0]! = ak := rfl
  rw [g] at c3
  have c1 := c1.w w; have c2 := c2.w w; have c3 := c3.w w
  simp only [List.map_cons, List.map_nil] at c1 c2 c3 e4 hd
  rw [w_eq e4] at c1
  exact f (.inr (nil_eps w hD e1)) .nil (by rw [nil_eps w hL e2, nil_eps w hR e3]; rfl) ex (l2.spend c1 n1 n2 c2 c3 hd) rfl
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.spendRoot_ok

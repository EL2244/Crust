import Proofs.LivePay
import Proofs.ProductCommutes
import Proofs.PackedBlock
/-! Completeness. -/
namespace PrimeDesign
theorem live_of {hist : Cfg → Hist} (K : ∀ c, HHost (hist c)) (hK : ∀ c, c.Ok → LiveHist c (hist c) (K c)) : Live hist := by
  refine ⟨fun c => host c (K c) ser, fun c E bs v hc hv => ?_⟩
  have W := live_wire c (hist c) hc E
  obtain ⟨q1, q2⟩ := W.quiet (hK c hc E).1.1
  have base : ∀ X, Fine E (CL X) → (validate c (hist c) all bs).log E ⊆ X →
      Accepted c (hist c) E (CL X) v v.arch ∧ ∃ bd Pos, HLaws c (K c) E (CL X) v.arch v.st bd Pos := fun X G hX =>
    let ⟨a, b, d, _⟩ := W.arch _ _ _ _ (ok_of hv (q1 _ _) hX); ⟨a, (hK c hc E).2 _ G _ _ a.run b d⟩
  have e : 2 ^ (c.cb + c.cd + 20) * ((v.arch.flatMap (·.flatMap (·.2))).length + v.ch.len + 2 ^ 16) = 2 * budget c v := by
    rw [budget, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm]
  have A := W.arch _ _ _ _ (ok_true.mpr hv)
  dsimp only
  rw [e]
  refine ⟨fun s o pf hp => then_of comm (Nat.le_of_eq (by simp only [Nat.mul_assoc])) (fun h y hy hN => ?_) fun h X G hX hr => ?_,
    join_ok comm hc A.1.len.1 fun X G hX => (base X G hX).2, pack_ok comm hc A.1.len.1 fun X G hX => (base X G hX).2, empty_ok hc A.1 (hK c hc E).1.2⟩
  · have h := ok_true.mpr h
    simp only [ready, ok_bind, ok_need] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, ⟨on, _⟩, _, _, _, _, _, sz, _⟩ := h
    obtain ⟨z, _, hy, e1⟩ := run_len hy
    obtain ⟨f, _, hy, e2⟩ := run_len hy
    obtain ⟨d, _, hy, e3⟩ := run_len hy
    obtain ⟨_, d4, hy, e4⟩ := run_len hy
    obtain ⟨⟨n, Y⟩, d5, hy, e5⟩ := run_len hy
    cases hy
    obtain ⟨got, _, _, g3⟩ := stamps_ok (D := []) (obs := []) rfl (fun _ _ h => by cases h) d4
    refine (g3.bind fun _ _ => Cost.bind (W.blk v _ _ _ pf _ n Y ⟨on, sz⟩ hp d5).1 fun _ _ => .need).le ?_
    have : ((eval c ([] : Dag (hist c))).log E).length = 0 := rfl
    unfold Cost pay0 at hN; dsimp only at hN e1 e2 e3 e4 e5; omega
  · obtain ⟨A', bd, Pos, L⟩ := base X G hX
    exact pay_tot G hc W A' L.held.1 A.2.2.2 (by have := L.held.2; rw [← A.1.len.1]; exact this) hp (ok_of h (q2 _ _ _) hr)
end PrimeDesign

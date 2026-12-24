import Proofs.ProofBase
import HostPrograms.ToyDemo
import LedgerSpec.NonEmptyClauses
/-! The Bool tests imply Met. -/
namespace PrimeDesign.KernelDemo
theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl
theorem go_eq {α : Type} (p : Pg α) : go p = (p.run E, p.log E) := by
  induction p with
  | done | fail => rfl
  | ask u k ih => simp only [go, force_eq, ih, num, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  | sig _ _ _ _ k ih | say _ _ k ih => simp only [go, ih]; rfl
theorem clean_ok {L r safe} (a1 : clean L r safe) : ¬ Pair E L ∧ ¬ Slip L ∧ ¬ Forge L r safe := by
  replace a1 := List.all_eq_true.mp a1
  refine ⟨?_, fun ⟨l, l', m, n⟩ => n (of_decide_eq_true (a1 _ m)), fun ⟨a, k, m, u, w, n⟩ => let ⟨p, hp, q⟩ := of_decide_eq_true (a1 _ u) w; n p hp q⟩
  rintro ⟨u, hu, e | ⟨y, hy, n, e⟩⟩
  · exact (of_decide_eq_true (a1 _ hu)).1 e
  · have p := (of_decide_eq_true (a1 _ hu)).2
    have q := (of_decide_eq_true (a1 _ hy)).2
    rw [e, q] at p; exact n (Option.some.inj p).symm
theorem met_of {c : Cfg} {hist : Cfg → Hist} (d : Data (hist c)) (h1 : test1 c d) (h2 : test2 c d) : Met c hist := by
  simp only [test1, test2, go_eq, Option.any_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h1 h2
  obtain ⟨r, hr, a1, a2, a3, a4, a5, a6, x, hx, a7, a8⟩ := h1
  obtain ⟨⟨_, b1⟩, b0, b2⟩ := h2
  obtain ⟨v, b3, b4⟩ := Option.bind_eq_some_iff.mp ((run_bind _ _).symm.trans b1)
  obtain ⟨n1, n2, n3⟩ := clean_ok a1
  replace b0 : tidy (((validate c (hist c) all d.bs).bind _).log E) := b0
  rw [log_bind, b3] at b0
  exact ⟨E, all, d.bs, d.D, d.N, r, v, _, d.o, hr, fun s hs _ _ _ _ _ => a2 hs, n1, n2, n3, a3, a4, a5, ⟨x, hx, two, a7, rfl, a6, a8⟩, b3, b4,
    (clean_ok b0).1, b2⟩
def test (c : Cfg) {Hi : Hist} (K : HHost Hi) : Bool := (go (demo c K)).1.any fun d => test1 c d && test2 c d
theorem met_by {c : Cfg} {hist : Cfg → Hist} (K : HHost (hist c)) (h1 : test c K) : Met c hist :=
  let ⟨d, _, h⟩ := (Option.any_eq_true _ _).mp h1; met_of d (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
end PrimeDesign.KernelDemo

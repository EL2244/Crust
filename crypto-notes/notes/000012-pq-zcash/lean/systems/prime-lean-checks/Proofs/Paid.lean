import Proofs.WitnessTests
import HostPrograms.CheckedPressDemo
/-! The kernel runs the tests of Paid, Wished and Landed. -/
namespace PrimeDesign.KernelDemo
theorem has_ok {c a b P} : has c a b P = true ↔ ∃ f ∈ (scan kem a b.2 (c.ep b.1)).run E, ∃ o ∈ f, P o = true := by
  simp only [has, go_eq, Option.any_eq_true, List.any_eq_true, Option.mem_def]
theorem shop_of {c : Cfg} {hist : Cfg → Hist} (e : histFile = hist) (K : HHost (hist c)) (h1 : testShop c K) : Paid c ∧ Wished ∧ Landed c := by
  subst e
  obtain ⟨d, _, h1⟩ := (Option.any_eq_true _ _).mp h1
  simp only [Bool.and_eq_true, isPaid, isWished, isLanded, meets_ok, has_ok, go_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨ss, hs, r, hr, s, hc, k, hk, a1, a2, a3, b, hb, z, hz, a4, a5, a6, b', hb', z', hz', a7, a8, a9, a10, y, hy, a11, a12, a13, a14⟩,
    _, b1, b0, b2⟩, v, hv, ⟨s', A⟩, hl, _, ho, c0, ⟨c1, c2, c3, c4⟩, c5, c6⟩ := h1
  obtain rfl : A = s'.acct := c0
  obtain ⟨n1, n2, n3⟩ := clean_ok a1
  exact ⟨⟨kem, E, all, _, _, _, r, iss, s, _, ss, hr, fun s hs _ _ _ _ _ => a2 hs, hs, a3, hc,
    fun ⟨x, m, q⟩ => n1 ⟨x, List.mem_append_left _ m, q.imp_right fun ⟨y, m, q⟩ => ⟨y, List.mem_append_left _ m, q⟩⟩,
    fun ⟨x, y, m, q⟩ => n2 ⟨x, y, List.mem_append_left _ m, q⟩, forge_left n3,
    b, hb, z, hz, a4, a5, a6, b', hb', z', hz', a7, a8, a9, a10, y, hy, a11, two, 5, a12, k, hk, a13, n1, a14⟩, ⟨E, _, 1, 1, b1, (tidy_ok b0).1, b2⟩,
    kem, E, _, v, dev, s', _, _, 0, _, 3, 4, 2, 9, 0, fun _ => [], hv, hl, fun _ => rfl, ⟨by decide, c1, c2, c3, c4, by decide, .inl rfl⟩, ho,
    (tidy_ok c5).1, signs_ok c6⟩
kclone testShop
end KernelDemo
theorem shopRun : Paid .real ∧ Wished ∧ Landed .real :=
  KernelDemo.shop_of histFile.k.eq (hostFile.k _) (KernelDemo.testShop.k.eq ▸ (by decide +kernel : KernelDemo.testShop.k .real (hostFile.k .real) = true))
end PrimeDesign

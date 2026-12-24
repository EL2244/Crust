import PlantedXor.Masking.Procedures

/-!
# A masking procedure as a source of one-time pads

Run a masking procedure on a uniform input `u`. Its public data hide `u` (Lemma 11.1(b)), so one part of `u` can be
published while another part serves as a pad.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter

variable {D : ℕ} {α : Type} [Setting D α] {U P S Ω W V : α → Type} [∀ a, Coded (U a)] [∀ a, Coded (P a)] [∀ a, Coded (S a)]
  [∀ a, Coded (Ω a)] [∀ a, Coded (W a)] [∀ a, Coded (V a)] [∀ a, Finite (U a)] [∀ a, Nonempty (U a)] [∀ a, Finite (Ω a)]
  [∀ a, Nonempty (Ω a)] [∀ a, AddCommGroup (V a)] {R : ∀ a, Unit → U a → P a → S a → Prop}

/-- Let `u` consist of the two independent parts `reveal ω u` and `ideal u`, for every value of the public randomness `ω`,
and let `pad` almost always equal the second part. Then any secret `M` can be published under this pad. -/
theorem Masking.asPad (h : Masking R) (reveal : ∀ a, Ω a → U a → W a) (ideal : ∀ a, U a → V a)
    (pad : ∀ a, Ω a → U a → P a → S a → V a) (independent : ∀ a ω, Function.Bijective fun u => (reveal a ω u, ideal a u))
    {N : α → ℕ} (hN : PBound code N)
    (rare : ∀ᶠ a in large α, ∀ u p s, R a () u p s →
      ((unif (Ω a)).pr fun ω => pad a ω u p s ≠ ideal a u) ≤ N a / 2 ^ q a)
    (hU : PUniform code U := by fast) (hΩ : PUniform code Ω := by fast) (hreveal : Fast₂ reveal := by fast)
    (hideal : Fast ideal := by fast) (hpad : Fast₄ pad := by fast)
    (hsub : Fast₂ fun a (v v' : V a) => v - v' := by fast) :
    Masking fun a (_ : Unit) (M : V a) (c : (Ω a × P a) × W a × V a) (s : U a × S a) =>
      c.2.1 = reveal a c.1.1 s.1 ∧ M = c.2.2 + pad a c.1.1 s.1 c.1.2 s.2 := by
  obtain ⟨run, simulate, hrun, hsim, correct, hides⟩ := h
  obtain ⟨minus, minus_eq, hminus⟩ : ∃ minus : ∀ a, V a → V a → V a, (∀ a v v', minus a v v' = v - v') ∧ Fast₂ minus :=
    ⟨_, fun _ _ _ => rfl, hsub⟩
  clear hsub
  refine ⟨fun a _ M => (unif (U a)).bind fun u => (run a () u).bind fun y => (unif (Ω a)).map fun ω =>
      (((ω, y.1), reveal a ω u, minus a M (pad a ω u y.1 y.2)), u, y.2),
    fun a _ => (simulate a ()).bind fun p => (unif (Ω a)).bind fun ω => (unif (U a)).map fun u =>
      ((ω, p), reveal a ω u, ideal a u), by fast, by fast, .of_forall fun a _ M z mem => ?_, ?_⟩
  · obtain ⟨u, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨y, -, mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 mem
    exact ⟨rfl, by simp only [minus_eq, sub_add_cancel]⟩
  -- First the ideal pad takes the place of the real one.
  refine Hybrid.trans (K' := fun a (x : Unit × V a) => (unif (U a)).bind fun u => (run a () u).bind fun y =>
    (unif (Ω a)).map fun ω => ((ω, y.1), reveal a ω u, minus a x.2 (ideal a u))) (.statistical hN ?_) ?_
  · filter_upwards [correct, rare] with a correct rare x
    simp only [Law.bind_map, Law.map_map]
    refine Close.bind _ fun u => Close.bind_support _ fun y mem => (close_map_map _ _ _).mono ?_
    exact (Law.pr_mono _ fun ω ne eq => ne (by rw [eq])).trans (rare u y.1 y.2 (correct _ _ y mem))
  -- Now the secrets of the procedure are not used, so it can be simulated. After that the pad is uniform.
  · refine hides.reduce (fun a _ => unif (U a)) (fun _ _ u => ((), u))
      (fun a x u p => (unif (Ω a)).map fun ω => ((ω, p), reveal a ω u, minus a x.2 (ideal a u)))
      (.of_forall fun _ _ => rfl) (.of_forall fun a x => ?_)
    refine Eq.trans (Law.bind_congr _ fun p => Eq.trans (Law.bind_congr _ fun ω => ?_)
      (Law.bind_comm (unif (Ω a)) (unif (U a)) fun ω u => .pure ((ω, p), reveal a ω u, minus a x.2 (ideal a u))))
      (Law.bind_comm _ _ _)
    let split := Equiv.ofBijective _ (independent a ω)
    refine (law_equiv (split.trans (((Equiv.refl _).prodCongr (Equiv.subLeft x.2)).trans split.symm))
      fun u => ((ω, p), split u)).symm.trans (law_congr fun u => ?_)
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, minus_eq]
    rfl

end PlantedXor

import ThreeXors.PublicKeys.KeyEncapsulation.CorrectnessOfChain

/-! # Simulating the programs

The real view of the key encapsulation is indistinguishable from the first hybrid, in which every program is simulated
along the path on which the sender reads it (`real_indist_hybrid`). The encodings of Step can be exchanged with their
simulations for any blocks, true or not (`honest_indist_view`), which is needed again at the end of the proof. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Path.Parts

variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] {S : Parts n ρ s Ks R₀ E₀ R₁ E₁} {σ : ℕ} {ε δ : ℝ}

/-- The real public key, with the capsule and the session key computed directly from the secret keys. -/
private def trueView (S : Parts n ρ s Ks R₀ E₀ R₁ E₁) (x : V (ρ + 1)) (ω : Rest n ρ s Ks R₀ R₁)
    (y : Blocks (ρ + 1) s) (k : Fin (ρ + 2) → V n) : View n ρ s Ks E₀ E₁ :=
  let y' := complete (fun i => S.prf (k i)) 0 (start s x) y
  S.challenge k ω y' (S.prf (k (Fin.last _)) y').1.2

/-- If no key is punctured, then the simulators of Step are given the true co-paths and outputs. -/
private theorem view_whole (x : V (ρ + 1)) (ω : Rest n ρ s Ks R₀ R₁) (k : Fin (ρ + 2) → V n) (y : Blocks (ρ + 1) s)
    (t : Tag ρ s Ks) : S.view x ω (fun i => whole (k i)) y t =
      (((S.honest x ω k y t).1.1, fun i =>
        let z := flat (Fin.tail (name (start s x) y i.castSucc))
        let root := S.linkRoot (k i.castSucc) (k i.succ)
        S.linkBox.sim z (S.link.leaving root z) (S.link.value root z) (ω.2.2 i)), (S.honest x ω k y t).2) := by
  have names (i : Fin (ρ + 1)) : Fin.cons (block s (x i)) (Fin.tail (name (start s x) y i.castSucc)) =
      name (start s x) y i.castSucc := cons_tail_name (start s x) y i
  simp only [view, honest, cutPrf_whole, Program.inner_whole, names, funext (S.link_value _ _ _),
    funext (S.link_leaving _ _ _)]
  rfl

variable [Finite Ks] [Bits Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] [Bits E₀] [Bits E₁]

/-- The `ρ + 1` encodings of Step can be replaced by their simulations, whatever the blocks `y` are. -/
theorem honest_indist_view (secure : S.Secure σ ε) (x : V (ρ + 1)) (a : V n × Hash n ρ s × Hidden n ρ s Ks) (r : R₀)
    (k : Fin (ρ + 2) → V n) (y : Blocks (ρ + 1) s) (t : Tag ρ s Ks) :
    (law fun r' => S.honest x (a, r, r') k y t) ≈[σ, (ρ + 1) * ε]
      law fun r' => S.view x (a, r, r') (fun i => whole (k i)) y t := by
  have links := Indist.pi fun i : Fin (ρ + 1) => secure.link (S.linkRoot (k i.castSucc) (k i.succ))
    (flat (Fin.tail (name (start s x) y i.castSucc)))
  simp only [view_whole]
  let v := S.honest x (a, r, Classical.arbitrary _) k y t
  exact (links.map_proj (f := fun e => ((v.1.1, e), v.2)) (by fun_prop)).mono le_rfl (by simp)

variable [LinearBits Ks]

/-- If no seed opens the hidden branch, then all programs can be replaced by their simulations along the true names. -/
private theorem trueView_indist_hybrid_of_flag (secure : S.Secure σ ε) (x : V (ρ + 1)) (y : Blocks (ρ + 1) s)
    (k : Fin (ρ + 2) → V n) {a : V n × Hash n ρ s × Hidden n ρ s Ks} (flag : ∀ w, (a.2.2 + S.long w).1 ≠ 0) :
    (law fun r => S.trueView x (a, r) y k) ≈[σ, ε + (ρ + 1) * ε]
      law fun r => S.hybrid 0 x (a, r) y fun i => whole (k i) := by
  let y' := complete (fun i => S.prf (k i)) 0 (start s x) y
  let t := (S.prf (k (Fin.last _)) y').1
  -- The true output of Start is the tag that leads to the true blocks and last tag.
  have tag : S.head.value (0, k 0, a) (flat (start s x)) = S.pay (k, y', t) (start s x) := by
    rw [S.head_value, ite_eq_right (flag _)]
    exact (explain_post (φ := fun i => S.prf (k i)) (y := y') fun _ => complete_of_le (Nat.zero_le _)).symm
  have head := secure.head (0, k 0, a) (flat (start s x))
  rw [tag, S.head_leaving] at head
  -- Simulate Start, and then all copies of Step.
  refine Indist.trans (ν := law fun r => S.honest x (a, r) k y' t) ?_ ?_
  · refine .law_prod' fun r' => ?_
    let v := S.trueView x (a, Classical.arbitrary _, r') y k
    exact head.map_proj (f := fun e => ((e, v.1.2), v.2)) (by fun_prop)
  · simp only [hybrid, cutPrf_whole]
    exact Indist.law_prod fun r => honest_indist_view secure x a r k _ _

/-- The same for uniform coins of key generation, for which the hidden branch can rarely be opened. -/
private theorem trueView_indist_hybrid (secure : S.Secure σ ε) (x : V (ρ + 1)) (y : Blocks (ρ + 1) s) :
    (law fun p : (Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁ => S.trueView x p.2 y p.1)
      ≈[σ, ε + (ρ + 1) * ε + 1 / 2 ^ n]
    law fun p : (Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁ => S.hybrid 0 x p.2 y fun i => whole (p.1 i) := by
  rw [← law_equiv (Equiv.prodAssoc ..), ← law_equiv (Equiv.prodAssoc ..) fun p => S.hybrid 0 x p.2 y _]
  refine Indist.law_prod_bad (bad := fun p => ∃ w, (p.2.2.2 + S.long w).1 = 0)
    (by have := secure.long.nonneg; positivity) ?_ fun p h => ?_
  · exact IsPart.pr_le (get := (·.2.2.2)) (set := fun p v => (p.1, p.2.1, p.2.2.1, v)) {} fun _ => S.pr_flag_eq_zero
  · exact (trueView_indist_hybrid_of_flag secure x y p.1 (not_exists.1 h) :)

omit [Bits E₀] [Bits E₁] in
/-- For almost all keys, the sender finds the true capsule and the true session key. -/
private theorem walk_close_trueView (correct : S.Correct δ) (x : V (ρ + 1)) (y : Blocks (ρ + 1) s) :
    Close ((ρ + 2) * δ + 1 / 2 ^ n) (law fun p : (Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁ =>
      S.challenge p.1 p.2 (S.walk (S.key p.1 p.2) x).1 (S.walk (S.key p.1 p.2) x).2.2)
      (law fun p : (Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁ => S.trueView x p.2 y p.1) := by
  refine (Close.of_bad _ fun p bad => congrArg Law.pure ?_).mono (pr_not_good correct)
  have good := not_not.1 bad
  simp only [good.walk_snd, good.walk_fst x y, trueView]

/-- The real view is indistinguishable from the first hybrid. -/
theorem real_indist_hybrid (secure : S.Secure σ ε) (correct : S.Correct δ) :
    (law fun p : ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁) × V (ρ + 1) =>
      let out := S.walk (S.key p.1.1 p.1.2) p.2
      S.challenge p.1.1 p.1.2 out.1 out.2.2) ≈[σ, (ρ + 2) * ε + 2 * ((ρ + 2) * δ + 1 / 2 ^ n)]
    law fun p : Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n) =>
      S.hybrid 0 p.1.1 p.1.2.1 p.1.2.2 fun i => whole (p.2 i) := by
  let regroup : V (ρ + 1) × Blocks (ρ + 1) s × (Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁ ≃
      Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n) :=
    ⟨fun (x, y, k, ω) => ((x, ω, y), k), fun ((x, ω, y), k) => (x, y, k, ω), fun _ => rfl, fun _ => rfl⟩
  have nonneg : 0 ≤ (ρ + 2) * δ := mul_nonneg (by positivity) ((Law.pr_nonneg ..).trans (correct.link 0))
  -- Fix the secret and the unused uniform blocks. Replace the sender's results by the true values, and simulate.
  rw [← law_equiv regroup, ← law_equiv (Equiv.prodComm ..)]
  refine Indist.law_prod fun x => ?_
  rw [← law_snd (Ξ := Blocks (ρ + 1) s)]
  refine Indist.law_prod fun y => ?_
  exact ((walk_close_trueView correct x y).indist.trans (trueView_indist_hybrid secure x y)).mono le_rfl (by linarith)

end Pke.Path.Parts

import TweakableRounds.Model.Given

/-! # Networks of width one

A state of one block is that block, so a permutation `π` of the blocks can serve as the layer `blockwise π`.
-/

noncomputable section
namespace TweakableRounds
open Cryptography QueryAlg Equiv

variable {X Tw K K' : Type} {r w q p : ℕ}

/-- Cut each layer into a part `closing`, which ends the round before it, and a part `opening`, which begins the round
after it. -/
theorem network_regroup (opening closing : Fin (r + 1) → Perm X) {T : Fin (r + 1) → Layer Tw X w} {t : Tw}
    (cut : ∀ i, T i t = blockwise (opening i * closing i)) (S : Fin r → Perm X) :
    network T S t =
      blockwise (opening (Fin.last r) * inOrder (fun i => closing i.succ * S i * opening i.castSucc) * closing 0) := by
  have blockwise_mul (f g : Perm X) : blockwise (w := w) (f * g) = blockwise f * blockwise g := rfl
  induction r with
  | zero => simp [network, inOrder, cut]
  | succ r ih =>
    have first_round : network T S t = network (fun i => T i.succ) (fun i => S i.succ) t * blockwise (S 0) * T 0 t := by
      simp [network, inOrder, mul_assoc]
    rw [first_round, ih (opening ·.succ) (closing ·.succ) (cut ·.succ), cut]
    simp [inOrder, blockwise_mul, mul_assoc]

/-- Definition 5.1 for one block. -/
theorem universal_one_block {δ : ℝ} {keys : Law K} {L : K → Tweakable Tw X}
    (collision : ∀ t x t' x', (t, x) ≠ (t', x') → (keys.pr fun key => L key t x = L key t' x') ≤ δ)
    (constant : ∀ t x c, (keys.pr fun key => L key t x = c) ≤ δ) :
    Universal δ (keys.map fun key t => blockwise (w := 1) (L key t)) where
  constant t x a := constant t (x a)
  collision t x a t' x' a' ne := collision t (x a) t' (x' a') fun e => by
    obtain rfl := Subsingleton.elim a a'
    obtain ⟨rfl, same⟩ := Prod.mk.inj e
    exact ne (by rw [show x = x' from funext fun b => Subsingleton.elim a b ▸ same])

/-- A cipher on blocks is as secure as the same cipher on states of one block. -/
theorem Secure.one_block [Finite X] [Finite Tw] {keys : Law K} {expand : K → K'} {bound : ℝ}
    {C' : K' → (Fin r → Perm X) → Tweakable Tw (Fin 1 → X)} (secure : Secure (keys.map expand) C' q p bound)
    {C : K → (Fin r → Perm X) → Tweakable Tw X} (same : ∀ key S t, C' (expand key) S t = blockwise (C key S t)) :
    Secure keys C q p bound := by
  intro users D budget
  let relay (z : Query users Tw X r X) : QueryAlg (Query users Tw (Fin 1 → X) r X) ((Fin 1 → X) ⊕ X) (X ⊕ X) :=
    ask (z.map (fun z => (z.1, z.2.1, fun _ => z.2.2)) id) fun answer => ret (answer.map (· 0) id)
  have run (E : Fin users × Tw → Perm X) (S : Fin r → Perm X) :
      (D.subst relay).run (Sum.map (access fun t => blockwise (E t)) (access S)) = D.run (Sum.map (access E) (access S)) := by
    rw [run_subst]
    congr 1
    funext z
    rcases z with ⟨t, _ | _, x⟩ | z <;> rfl
  refine le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_)
    (secure users (D.subst relay) ⟨budget.1.subst (by simp [relay]), fun i => (budget.2 i).subst (by simp [relay])⟩)
  · simp only [realWorld, Law.iid, Law.pi_map, Law.bind_eq, Law.pure_eq, Law.pr_bind, Law.ex_map, Law.pr_pure, same, run]
  · have onto : Function.Bijective (blockwise (X := X) (w := 1)) :=
      Function.bijective_iff_has_inverse.2 ⟨(funUnique (Fin 1) X).permCongr, fun _ => rfl, fun π => Equiv.ext fun x =>
        funext fun a => by obtain rfl := Subsingleton.elim a default; exact congrFun (congrArg π ((funUnique _ X).left_inv x)) _⟩
    simp only [idealWorld, Law.bind_eq, Law.pure_eq, Law.pr_bind, Law.pr_pure, ← run]
    rw [← ex_unif_equiv (piCongrRight fun _ : Fin users × Tw => ofBijective _ onto)]
    rfl

end TweakableRounds

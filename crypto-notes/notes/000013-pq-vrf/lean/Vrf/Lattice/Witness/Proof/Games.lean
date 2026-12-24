import Vrf.Lattice.Witness.GamesClaims
import Vrf.Lattice.Witness.Proof.Honest
import Vrf.Lattice.Witness.Broken
import Vrf.Lattice.Witness.Premises
import Quantum.Covers
/-! # A verifier with no check, and a prover that refuses on its seed -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Common.Hop Vrf.Core Vrf.Math
open Quantum (covers)
open scoped ENNReal
variable {P : Params} (rule : Rule)

theorem eval_careless (B : Blanks P) {pk} (hk : KeyOk P pk) {a} (ok : ClaimOk P (flatClaim P a)) (g : Bytes → P.Stream) (x) :
    eval g (verifyBy P (fun _ _ => True) pk x (blank P a)) = some (output (g (hashIn P pk x 2 (dig P a)))) := by
  have t : (blank P a).take P.body = List.replicate P.body 0 := List.take_left' List.length_replicate
  have d : (blank P a).drop P.body = flatClaim P a := List.drop_left' List.length_replicate
  unfold verifyBy
  simp only [t, d, if_pos (And.intro hk ok), eval_bind]
  have z := B.2.1 (Head.read P (eval g (shared P)) pk)
  generalize decode P.tables _ _ = r at z ⊢
  obtain ⟨⟨c, _, y⟩, M⟩ := r
  obtain rfl : M = 0 := z.1
  rfl
theorem mean_low : mean (unif Output) (fun o => ind (o 0 < 128)) = 2⁻¹ := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ : Fin 32 => Fin 256), mean_unif_prod]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, mean_const]
  rw [mean_unif, Fintype.card_fin, Finset.sum_congr rfl (g := fun a : Fin 256 => ((if a < 128 then 1 else 0 : ℕ) : ℝ≥0∞)) fun a _ => by
    by_cases h : a < 128 <;> simp [ind, h], ← Nat.cast_sum, show (∑ a : Fin 256, if a < 128 then 1 else 0) = 128 by decide +kernel]
  rw [show ((256 : ℕ) : ℝ≥0∞) = (128 : ℕ) * 2 by norm_num, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp), mul_right_comm,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
theorem small (h : P ∈ [cat1, cat3, cat5, tight]) : (4098 + 2 : ℝ) / 2 ^ P.T < 1 / 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [cat1, cat3, cat5, tight]

theorem late_run {Q : Type} {R : Q → Type} (S : Verifier Q R) (χ last) (k : S.PK) (f : (Fin 1 → S.In) → Q)
    (c : (x : Fin 1 → S.In) → R (f x) → Fin 1 → Option S.Proof) :
    (S.late χ last).run (fun _ => .ask (.inr (fun _ => k, ())) fun x => .ask (.inl (f x)) fun u => .ret (c x u)) () =
      .draw χ fun x => .ask (f x) fun u => last ((fun _ => k, ()), x) (c x u) :=
  congrArg (Prog.draw χ) (funext fun x => congrArg (Prog.ask (f x)) (funext fun u => by
    show (S.late χ last).last (c x u) (some ((fun _ => k, ()), x)) = _
    simp only [Verifier.late, Option.elim_some, Function.injective_of_subsingleton, if_true]))
theorem steered (h : P ∈ [cat1, cat3, cat5, tight]) : Steered P rule := by
  have B := blanks h
  have c : Law.Calls Sum.isLeft (chooser P rule ()) 1 := ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  let p (x : Fin 1 → Input) (a) := hashIn P (zeroKey P) (x 0) 2 (dig P a)
  have run (χ last) : ((careless P rule).late χ last).run (chooser P rule) () = _ :=
    late_run _ χ last (zeroKey P) (p · 1) fun _ u _ => some (blank P (if output u 0 < 128 then 1 else 2))
  have win (χ) : let want := fun _ (y : Fin 1 → Option Output) => ∃ o ∈ y 0, o 0 < 128
      (careless P rule).steers (rom P) χ want (chooser P rule) = 3 / 4 ∧
        (careless P rule).allowed (rom P) χ want (chooser P rule) (unif Output) = 1 / 2 := by
    refine ⟨(steady_rom.eq (q := .draw χ fun x => .ask (p x 1) fun u => .ask (p x 2) fun v =>
      .ret (output u 0 < 128 ∨ output v 0 < 128)) fun g => ?_).trans ?_,
      (steady_rom.eq (q := .draw (unif Output) fun o => .ret (o 0 < 128)) fun g => ?_).trans ?_⟩
    · rw [run]
      refine congrArg χ.bind (funext fun x => ?_)
      simp only [fixed, Option.elim_some]
      rw [fixed_eval g (noDraw_map _ (noDraw_each fun _ => noDraw_verifyBy ..))]
      simp only [eval_map, eval_each]
      by_cases e : output (g (p x 1)) 0 < 128 <;> simp [e, eval_careless B B.1 B.2.2.1, eval_careless B B.1 B.2.2.2.1, p]
    · have (x : Fin 1 → Input) := lazy_two (unif P.Stream) (z := p x 1) (z' := p x 2) (fun e => B.2.2.2.2 ((hashIn_inj rfl).1 e).2.2.2)
        (fun u v => output u 0 < 128 ∨ output v 0 < 128) (fun _ => none) rfl rfl
      have l : mean (unif P.Stream) (fun u => ind (output u 0 < 128)) = 2⁻¹ := by
        rw [← mean_map _ output fun o => ind (o 0 < 128), Unbias.output_law (UniqueProof.sets P h).1.stream, mean_low]
      have e (u : P.Stream) : mean (unif P.Stream) (fun v => ind (output u 0 < 128 ∨ output v 0 < 128)) =
          2⁻¹ * ind (output u 0 < 128) + 2⁻¹ := by
        by_cases a : output u 0 < 128
        · simp [a, ind, mean_const, ENNReal.inv_two_add_inv_two]
        · simp only [a, false_or, l]; simp [ind]
      rw [Env.Pr, rom, Env.law_random, lazy]
      erw [funext this, PMF.bind_const]
      simp only [← mean_ind_true, mean_bind, mean_map, e, mean_add_const, mean_mul, l]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; norm_num
    · rw [run]
      refine (congrArg χ.bind (funext fun x => ?_)).trans (PMF.bind_const ..)
      simp only [fixed, Math.fixed_map, fixed_sample]
      refine (PMF.map_bind ..).trans (congrArg _ (funext fun o => ?_))
      rw [each, pure_bind]
      exact (PMF.pure_map ..).trans <| congrArg PMF.pure (propext ⟨fun ⟨_, _, e, l⟩ => by split at e <;> cases e; exact l, fun l => ⟨.univ, _, by simp, l⟩⟩)
    · rw [Env.Pr, rom, Env.law_random, ← mean_ind_true]
      simp only [lazy, mean_bind, mean_pure, mean_low]; simp
  refine ⟨c, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, win, fun n => ?_⟩
  obtain ⟨A, e, cA⟩ := covers _ _ _ _ _ (chooser P rule) 1 1 fun _ => c
  have := n 1 Unit _ (fun _ y => ∃ o ∈ y 0, o 0 < 128) _ A 0 0 1 cA (densities.2 1)
  rw [e, (win _).1, (win _).2, Nat.cast_zero, work_zero _ (by positivity), work_zero _ (by positivity)] at this
  have : √((1 : ℕ) * (1 / 2 ^ 256) : ℝ) ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have : (((1 : ℕ) + 2 * (1 : ℕ)) / 2 ^ P.T : ℝ) ≤ (4098 + 2) / 2 ^ P.T := by gcongr <;> norm_num
  linarith [small h]

theorem lazy_then {Z Y α : Type} (μ : PMF Y) {y : Z} {z z' : Y → Z} (h : ∀ s, z s ≠ y ∧ z' s ≠ y ∧ z s ≠ z' s) (f : Y → Y → α) (T)
    (d : T y = none) (e : ∀ s, T (z s) = none ∧ T (z' s) = none) :
    lazy (fun _ => μ) (.ask y fun s => .ask (z s) fun u => .ask (z' s) fun v => .ret (f u v) : Prog Z (fun _ => Y) α) T =
      μ.bind fun u => μ.map (f u) := by
  rw [lazy, d]
  exact (congrArg μ.bind (funext fun s => lazy_two μ (h s).2.2 f _ ((Function.update_of_ne (h s).1 ..).trans (e s).1)
    ((Function.update_of_ne (h s).2.1 ..).trans (e s).2))).trans (PMF.bind_const ..)
theorem open_run (S : Scheme Bytes fun _ => P.Stream) {α : Type} (win : (open1 P S).Goal α) (A : (open1 P S).Player α) :
    ((open1 P S).game win).run A () = S.keygen >>= fun k =>
      (A fun _ => k.1).serve (open1 P S).host (fun _ => k.1, fun _ => (k.2, k.2), []) >>= fun r => win r.1 r.2 := by
  refine (Law.map_bind ..).trans ((Law.map_bind ..).trans ((Law.bind_assoc ..).trans (congrArg _ (funext fun k => ?_))))
  have e : (Fin.cons k Fin.elim0 : Fin 1 → _) = fun _ => k := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  exact congrArg (fun v : Fin 1 → S.PK × S.SK => (A fun i => (v i).1).serve (open1 P S).host
    (fun i => (v i).1, fun i => ((v i).2, (v i).2), []) >>= fun r => win r.1 r.2) e
theorem lied (h : P ∈ [cat1, cat3, cat5, tight]) : Lied P rule := by
  have B := blanks h
  have c (x pk) : Law.Calls Sum.isLeft (liar P rule x pk) 1 := ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have s (x) : Sends Sum.isLeft (liar P rule x) 1 := fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have win (x) : (open1 P (careless P rule)).chance (rom P) (Scheme.lies _) (liar P rule x) = 1 - 1 / 2 ^ 256 := by
    let D (k : SecretKey P) (s) := digits P (dot P (inputVec P s) k.S.k)
    refine (steady_rom.eq (q := keygen P >>= fun k => .ask (hashIn P k.1 x 0 []) fun s =>
      .ask (hashIn P k.1 x 2 (dig P (pick (P := P) (D k.2 s)))) fun y => .ask (hashIn P k.1 x 2 (D k.2 s)) fun y' =>
        .ret (output y ≠ output y')) fun g => ?_).trans ?_
    · rw [open_run]
      simp only [keygen, LawfulMonad.bind_assoc, pure_bind, Hop.fixed_bind g (sample _)]
      refine congrArg _ (funext fun seed => ?_)
      let k := keyAt g seed; let D := D k (g (hashIn P k.pk x 0 []))
      show fixed g (verifyBy P (fun _ _ => True) k.pk x (blank P (if some D = some (dig P 1) then 2 else 1)) >>= fun v =>
        some <$> evaluate P k x >>= fun y => pure (v ≠ none ∧ v ≠ y)) =
        .pure (output (g (hashIn P k.pk x 2 (dig P (pick (P := P) D)))) ≠ output (g (hashIn P k.pk x 2 D)))
      rw [fixed_eval g (noDraw_bind (noDraw_verifyBy ..) fun _ => noDraw_bind (noDraw_map _ (evaluate_noDraw P x k)) fun _ => noDraw_pure _)]
      have ok : KeyOk P k.pk := (keyOf_ok (UniqueProof.sets P h).1.q_pos ..).1
      have v : eval g (evaluate P k x) = output (g (hashIn P k.pk x 2 D)) := rfl
      by_cases e : D = dig P 1 <;> simp [e, eval_careless B ok B.2.2.1, eval_careless B ok B.2.2.2.1, pick, v, eval_bind]
    · have a {t d} (h : t ≠ 3) : Fee (¬ ∃ pk t d, · = hashIn P pk x t d) (fun _ => 0) (xofIn P t d) 0 :=
        ⟨fun ⟨_, _, _, e⟩ => xofIn_ne_hashIn h e, le_rfl⟩
      have av : Avoids (∃ pk t d, · = hashIn P pk x t d) (keygen P) := fun seed =>
        (avoids_of (expandSeed_pays (fun _ => a (by decide)) (a (by decide)) fun _ => a (by decide))).bind fun _ => trivial
      rw [Env.Pr, rom, Env.law_random, lazy_after av (F := fun _ => (unif P.Stream).bind fun u => (unif P.Stream).map fun v =>
        output u ≠ output v) fun k T e => ?_, PMF.bind_const, ← mean_ind_true, mean_bind]
      · simp only [mean_map]
        rw [mean_differ (UniqueProof.sets P h).1.stream, toReal_differ]
      have n (t d) : T (hashIn P k.1 x t d) = none := e _ ⟨_, _, _, rfl⟩
      have m (d) : hashIn P k.1 x 2 d ≠ hashIn P k.1 x 0 [] := fun e => absurd ((hashIn_inj rfl).1 e).2.2.1 (by decide)
      exact lazy_then _ (fun s => ⟨m _, m _, fun e => pick_ne B _ ((hashIn_inj rfl).1 e).2.2.2⟩) _ _ (n ..) fun _ => ⟨n .., n ..⟩
  refine ⟨fun x => ⟨c x, s x, win x⟩, fun n => ?_⟩
  obtain ⟨A, e, cA⟩ := covers _ _ _ _ _ (liar P rule ⟨[], by simp⟩) 1 1 (c _)
  have := n _ A 0 0 1 1 cA (e ▸ s _)
  rw [e, win, Nat.cast_zero, work_zero _ (by positivity)] at this
  have := small h
  norm_num at *; linarith
theorem spoiled : Spoiled P rule := by
  have c (x pk) : Law.Calls Sum.isLeft (spoiler P rule x pk) 0 := ⟨le_rfl, fun _ => trivial⟩
  have s (x) : Sends Sum.isLeft (spoiler P rule x) 1 := fun _ => ⟨le_rfl, fun _ => trivial⟩
  have win (x) : (open1 P (sulky P rule)).chance (rom P) (Scheme.gaps _ fun _ _ => True) (spoiler P rule x) = 1 := by
    refine pr_one (Proof.whole_tabled (Proof.whole_random _) _) fun g => ?_
    rw [open_run]
    refine fixed_sure g (leaves_true _) fun k _ => ?_
    show fixed g ((True ∧ ·) <$> (some <$> evaluate P k.2 x >>= fun _ => ite (k.2.seed = k.2.seed) _ _ >>= _)) = _
    rw [if_pos rfl, Hop.fixed_map, Hop.fixed_bind, fixed_eval g (noDraw_map _ (evaluate_noDraw P x k.2)), PMF.pure_bind]
    exact (PMF.pure_map ..).trans (by simp)
  refine ⟨fun x => ⟨c x, s x, win x⟩, fun e he n => ?_⟩
  obtain ⟨A, a, cA⟩ := covers _ _ _ _ _ (spoiler P rule ⟨[], by simp⟩) 1 0 (c _)
  have := n A 0 0 0 1 cA (a ▸ s _)
  rw [a, win, Nat.cast_zero, work_zero _ (by positivity), le_div_iff₀ (by positivity)] at this
  have := pow_le_pow_right₀ (one_le_two (α := ℝ)) he
  norm_num at *; linarith
theorem covered : Covered P rule := by
  refine ⟨fun S q d h N => ⟨fun μ c m M χ want ε A u e => ?_, fun c U A u => c U A _ _ _ _ ((u.1 ..).2 ⟨le_rfl, le_rfl, le_rfl⟩) ((u.2 _).2 le_rfl),
    fun e c A u => ?_⟩, id, id, fun _ c => c rule⟩
  · exact (sub_le_iff_le_add'.1 (c m M χ want ε A q d h ((u.1 ..).2 ⟨le_rfl, le_rfl, le_rfl⟩) e)).trans_eq (add_assoc ..).symm
  · have := c A _ _ _ _ ((u.1 ..).2 ⟨le_rfl, le_rfl, le_rfl⟩) ((u.2 _).2 le_rfl)
    rwa [show Scheme.gaps (S.lasting 1 true) (fun _ _ => True) = fun g s => S.fails true (s.1 g.1) (s.2.1 g.1) g.2.1 g.2.2 by
      funext g s; simp [Scheme.gaps]] at this
end Vrf.Lattice.Witness

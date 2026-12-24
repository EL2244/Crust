import Vrf.Lattice.Witness.AnyKeyClaims
import Vrf.Lattice.Witness.Proof.Blank
import Vrf.Lattice.Proof.Unbias.Main
import Common.Tools.GaussVec
/-! # Blank proofs against a verifier with no check, and against the true one -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Common.Hop Vrf.Core Vrf.Math
open Function (update update_of_ne)
open scoped ENNReal
variable {P : Params} {α : Type}

theorem blanks (h : P ∈ [cat1, cat3, cat5, tight]) : Blanks P :=
  ⟨keyOk_zeros (UniqueProof.sets P h).1.q_pos, fun K => decode_zeros K _, claims_sets P h⟩
abbrev dig (P : Params) (a : Fin 256) : Bytes := digits P (centres P (flatClaim P a))
/-- The first message of a blank proof. -/
def msg (x : Input) (a : Fin 256) : Hashing P Bytes := do
  let K := Head.read P (← shared P) (zeroKey P)
  let K7 := Binding.read P (← xof P 2 ((zeroKey P).take (P.offset 6))) (zeroKey P)
  let b := inputVec P (← hash P (zeroKey P) x 0 [])
  pure (firstMessage K7 b (flatClaim P a) (fun _ => -8) (fan K (low fun _ : Fin P.T => -8)
    (decode P.tables K (List.replicate P.body 0)).1.2.2))
theorem eval_blank (B : Blanks P) {a : Fin 256} (ok : ClaimOk P (flatClaim P a)) (g : Bytes → P.Stream) (test x) :
    eval g (verifyBy P test (zeroKey P) x (blank P a)) =
      if test (fun _ => -8) (challenge (g (hashIn P (zeroKey P) x 1 (eval g (msg x a))))) then
        some (output (g (hashIn P (zeroKey P) x 2 (dig P a)))) else none := by
  have t : (blank P a).take P.body = List.replicate P.body 0 := List.take_left' List.length_replicate
  have d : (blank P a).drop P.body = flatClaim P a := List.drop_left' List.length_replicate
  unfold verifyBy msg
  simp only [t, d, if_pos (And.intro B.1 ok), eval_bind, eval_pure]
  have z := B.2.1 (Head.read P (eval g (shared P)) (zeroKey P))
  generalize decode P.tables _ _ = r at z ⊢
  obtain ⟨⟨c, _, y⟩, M⟩ := r
  obtain rfl : M = 0 := z.1
  obtain rfl : c = fun _ => -8 := funext z.2
  simp only [if_true, eval_bind, Lattice.hash, eval_call]
  exact apply_ite (eval g) _ _ _
theorem noDraw_verifyBy (test pk x proof) : NoDraw (verifyBy P test pk x proof) := by
  unfold verifyBy; dsimp only; split_ifs
  · refine noDraw_bind (shared_noDraw _) fun A => ?_
    generalize decode P.tables _ _ = r
    obtain ⟨⟨c, z₀, z⟩, M⟩ := r
    dsimp only; split_ifs
    · intro _ _ _; show NoDraw (ite ..); split_ifs
      exacts [fun _ => trivial, trivial]
    · trivial
  · trivial
theorem verifyBy_eq : verifyBy P (fun c ch => ∀ j, c j % 2 = ch j) = verify P := by
  funext pk x proof; unfold verifyBy verify; dsimp only
  split_ifs
  swap; · rfl
  congr 1; funext A
  generalize decode P.tables _ _ = r
  obtain ⟨⟨c, z₀, z⟩, M⟩ := r
  dsimp only; congr!

/-! ## Chances -/
theorem lazy_two {Z Y : Type} (μ : PMF Y) {z z' : Z} (h : z ≠ z') (f : Y → Y → α) (T) (e : T z = none) (e' : T z' = none) :
    lazy (fun _ => μ) (.ask z fun u => .ask z' fun v => .ret (f u v) : Prog Z (fun _ => Y) α) T = μ.bind fun u => μ.map (f u) := by
  simp only [lazy, e, update_of_ne h.symm, e']; rfl
theorem lazy_three {Z Y : Type} (μ : PMF Y) {y z z' : Z} (a : z ≠ y) (b : z' ≠ y) (h : z ≠ z') (f : Y → Y → Y → α) (T)
    (d : T y = none) (e : T z = none) (e' : T z' = none) :
    lazy (fun _ => μ) (.ask y fun s => .ask z fun u => .ask z' fun v => .ret (f s u v) : Prog Z (fun _ => Y) α) T =
      μ.bind fun s => μ.bind fun u => μ.map (f s u) := by
  simp only [lazy, d, e, update_of_ne h.symm, update_of_ne a, update_of_ne b, e']; rfl
theorem mean_not (p : PMF α) (E : α → Prop) : mean p (fun a => ind (¬ E a)) = 1 - mean p fun a => ind (E a) := by
  refine ENNReal.eq_sub_of_add_eq (mean_ind_ne_top _ _) ?_
  rw [← mean_add]; simp only [add_comm (ind (¬ _)), ind_add_ind_not, mean_const]
theorem mean_point [Fintype α] [Nonempty α] (a : α) : mean (unif α) (fun b => ind (a = b)) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [mean, ind, PMF.uniformOfFintype_apply]
theorem card_output : (Fintype.card Output : ℝ≥0∞) = 2 ^ 256 := by simp; norm_num
theorem mean_differ (h : 32 ≤ P.stream) :
    (mean (unif P.Stream) fun u => mean (unif P.Stream) fun v => ind (output u ≠ output v)) = 1 - (2 ^ 256)⁻¹ := by
  have e (o : Output) : mean (unif P.Stream) (fun v => ind (o ≠ output v)) = 1 - (2 ^ 256)⁻¹ := by
    rw [← mean_map _ output fun w => ind (o ≠ w), Unbias.output_law h, mean_not, mean_point, card_output]
  simp only [e, mean_const]
theorem mean_zero (h : Streams.Long P) : mean (unif P.Stream) (fun s => ind (∀ j, challenge s j = 0)) = (2 ^ P.T)⁻¹ := by
  rw [← mean_map _ challenge fun c => ind (∀ j, c j = 0), (Streams.Main.coins P h).2.1, mean_map]
  have := mean_point (α := Fin P.T → Bool) fun _ => false
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at this
  rw [← this]
  exact mean_congr _ fun c _ => ind_congr (by simp [funext_iff])
theorem toReal_differ : (1 - (2 ^ 256)⁻¹ : ℝ≥0∞).toReal = 1 - 1 / 2 ^ 256 := by
  rw [ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)) (by simp)]; simp
theorem steady_rom : Steady (rom P) := steady_random _

theorem unchecked (h : P ∈ [cat1, cat3, cat5, tight]) (rule : Rule) : Unchecked P rule := by
  have B := blanks h
  refine ⟨verifyBy_eq, ?_, fun x => ?_⟩
  · have : work 0 0 4 = 4 := by simp [work]
    rw [this]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num [cat1, cat3, cat5, tight]
  refine (steady_rom.eq (q := .ask (hashIn P (zeroKey P) x 2 (dig P 1)) fun u => .ask (hashIn P (zeroKey P) x 2 (dig P 2)) fun v =>
    .ret (output u ≠ output v)) fun g => ?_).trans ?_
  · rw [fixed_eval g (noDraw_bind (noDraw_pure _) fun _ => by
      exact noDraw_bind (noDraw_verifyBy (fun _ _ => True) _ _ _) fun _ => by exact noDraw_bind (noDraw_verifyBy (fun _ _ => True) _ _ _) fun _ => noDraw_pure _)]
    simp only [eval_bind, eval_pure, eval_blank B B.2.2.1, eval_blank B B.2.2.2.1, if_true]
    simp [fixed]
  · rw [Env.Pr, rom, Env.law_random, lazy_two _ (fun e => B.2.2.2.2 ((hashIn_inj rfl).1 e).2.2.2) _ _ rfl rfl, ← mean_ind_true,
      mean_bind]
    simp only [mean_map]
    rw [mean_differ (UniqueProof.sets P h).1.stream, toReal_differ]

/-! ## Guessing -/
/-- The claim whose digits are not the true ones. -/
def pick (D : Bytes) : Fin 256 := if D = dig P 1 then 2 else 1
def trial (x : Input) : Hashing P Prop := (do let D ← trueDigits P (zeroKey P) x; pure (D, ← msg x (pick (P := P) D))) >>= fun u =>
  .ask (hashIn P (zeroKey P) x 1 u.2) fun s => .ask (hashIn P (zeroKey P) x 2 (dig P (pick (P := P) u.1))) fun y =>
    .ask (hashIn P (zeroKey P) x 2 u.1) fun y' => .ret ((∀ j, challenge s j = 0) ∧ output y ≠ output y')
def Own (x : Input) (z : Bytes) : Prop := ∃ t d, t ≠ 0 ∧ z = hashIn P (zeroKey P) x t d
theorem avoids_of {S : Bytes → Prop} {p : Hashing P α} {w n} (h : Pays (¬ S ·) w p n) : Avoids S p := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2.2 r)⟩
theorem avoids_pre (x y : Input) : Avoids (Own (P := P) y)
    (do let D ← trueDigits P (zeroKey P) x; pure (D, ← msg x (pick (P := P) D)) : Hashing P _) := by
  have a {t d} (h : t ≠ 3) : Fee (¬ Own (P := P) y ·) (fun _ => 0) (xofIn P t d) 0 := ⟨fun ⟨_, _, _, e⟩ => xofIn_ne_hashIn h e, le_rfl⟩
  have b : Fee (¬ Own (P := P) y ·) (fun _ => 0) (hashIn P (zeroKey P) x 0 []) 0 :=
    ⟨fun ⟨_, _, n, e⟩ => n ((hashIn_inj rfl).1 e).2.2.1.symm, le_rfl⟩
  refine (avoids_of (trueDigits_pays (fun _ => a (by decide)) (a (by decide)) b)).bind fun _ => .bind ?_ fun _ => trivial
  exact (avoids_of (shared_pays fun _ => a (by decide))).bind fun _ => ⟨(a (by decide)).1, fun _ => ⟨b.1, fun _ => trivial⟩⟩
def won (P : Params) : PMF Prop := (unif P.Stream).bind fun s => (unif P.Stream).bind fun y => (unif P.Stream).map fun y' =>
  (∀ j, challenge s j = 0) ∧ output y ≠ output y'
theorem pick_ne (B : Blanks P) (D : Bytes) : dig P (pick (P := P) D) ≠ D := by
  unfold pick; split_ifs with e
  exacts [e ▸ B.2.2.2.2.symm, Ne.symm e]
theorem fresh_trial (B : Blanks P) (x : Input) : FreshOn (fun _ => unif P.Stream) (Own (P := P) x) (trial x) (won P) := fun T e => by
  rw [trial, lazy_after (avoids_pre x x) (F := fun _ => won P), PMF.bind_const]
  intro u T' e'
  have n (t d) (h : t ≠ 0) : T' (hashIn P (zeroKey P) x t d) = none := (e' _ ⟨t, d, h, rfl⟩).trans (e _ ⟨t, d, h, rfl⟩)
  have m (d d') : hashIn P (zeroKey P) x 2 d ≠ hashIn P (zeroKey P) x 1 d' := fun e => absurd ((hashIn_inj rfl).1 e).2.2.1 (by decide)
  exact lazy_three _ (m _ _) (m _ _) (fun e => pick_ne B u.1 ((hashIn_inj rfl).1 e).2.2.2) _ _ (n _ _ (by decide)) (n _ _ (by decide))
    (n _ _ (by decide))
theorem avoids_trial {x y : Input} (h : x ≠ y) : Avoids (Own (P := P) y) (trial (P := P) x) :=
  have n {t d} : ¬ Own (P := P) y (hashIn P (zeroKey P) x t d) := fun ⟨_, _, _, e⟩ => h ((hashIn_inj rfl).1 e).2.1
  (avoids_pre x y).bind fun _ => ⟨n, fun _ => ⟨n, fun _ => ⟨n, fun _ => trivial⟩⟩⟩
theorem noDraw_trial (x : Input) : NoDraw (trial (P := P) x) :=
  noDraw_bind (noDraw_bind (trueDigits_noDraw _ _ _) fun _ => noDraw_bind (noDraw_bind (shared_noDraw _) fun _ _ _ => trivial)
    fun _ => trivial) fun _ _ _ _ => trivial
theorem mean_won (h : P ∈ [cat1, cat3, cat5, tight]) : mean (won P) ind = (2 ^ P.T)⁻¹ * (1 - (2 ^ 256)⁻¹) := by
  simp only [won, mean_bind, mean_map, ind_and, mean_mul, mean_differ (UniqueProof.sets P h).1.stream]
  simp only [mul_comm (ind _), mean_mul, mean_zero (Streams.Main.sets.1 P h)]
  rw [mul_comm]
theorem some_wins {n : ℕ} (μ : PMF Prop) : mean (each n fun _ => μ) (fun v => ind (∃ i, v i)) = 1 - (1 - mean μ ind) ^ n := by
  have e (v : Fin n → Prop) : ind (∀ i, ¬ v i) = ∏ i, ind (¬ v i) := by
    by_cases a : ∀ i, ¬ v i
    · simp [ind, a]
    · obtain ⟨i, hi⟩ := not_forall.1 a
      rw [ind_neg a, Finset.prod_eq_zero (Finset.mem_univ i) (ind_neg hi)]
  have := mean_not (each n fun _ => μ) fun v => ∀ i, ¬ v i
  simp only [e, Gauss.mean_each_prod (fun _ => μ) fun _ b => ind (¬ b), Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [mean_not μ fun b => b] at this
  exact (mean_congr _ fun v _ => ind_congr (by simp)).trans this
theorem half_le {n : ℕ} {t r : ℝ} (t0 : 0 < t) (h : 2 * n * t ≤ 1) (r1 : r ≤ t) (r2 : 3 / 4 * t ≤ r) (t1 : t ≤ 1) :
    n * t / 2 ≤ 1 - (1 - r) ^ n := by
  have r0 : 0 ≤ r := by linarith
  have a := one_add_mul_le_pow (a := r) (by linarith) n
  have b : (1 - r) ^ n * (1 + r) ^ n ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have c : 0 ≤ (1 - r) ^ n := pow_nonneg (by linarith) n
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have d : (1 - r) ^ n * (1 + n * r) ≤ 1 := (mul_le_mul_of_nonneg_left a c).trans b
  have y1 : n * r ≤ n * t := by gcongr
  have y2 : 3 / 4 * (n * t) ≤ n * r := by nlinarith
  by_contra f
  have : 1 - n * t / 2 < (1 - r) ^ n := by linarith
  nlinarith [mul_nonneg n0 r0, mul_nonneg n0 t0.le]
theorem guessing (h : P ∈ [cat1, cat3, cat5, tight]) (rule : Rule) : Guessing P rule := by
  intro plain n x inj hn A
  have B := blanks h
  refine ⟨by simp [Short, A, Leaves, pure, List.length_flatMap, mul_comm], ?_⟩
  have le : (rom P).Pr ((fun v => ∃ i, v i) <$> each n fun i => trial (x i)) ≤ (scheme P rule).wrong (rom P) ⟨trueOutput P, plain⟩ A := by
    refine steady_rom.pr_le fun g => ?_
    rw [fixed_eval g (noDraw_map _ (noDraw_each fun _ => noDraw_trial _)), fixed_eval g (noDraw_bind (noDraw_pure _) fun _ => by
      exact UniqueProof.noDraw_anyOf fun c => noDraw_bind (verify_noDraw _ _ _ _) fun _ => noDraw_bind (plain _ _) fun _ => noDraw_pure _),
      ← mean_ind_true, ← mean_ind_true, mean_pure, mean_pure]
    refine ind_mono fun w => ?_
    simp only [eval_map, eval_each] at w
    obtain ⟨i, w⟩ := w
    simp only [trial, eval_bind, eval_pure, eval_ask, eval_ret] at w
    simp only [eval_bind, A, eval_pure, UniqueProof.eval_anyOf]
    set a := pick (P := P) (eval g (trueDigits P (zeroKey P) (x i))) with ha
    have o : a = 1 ∨ a = 2 := by rw [ha, pick]; split_ifs <;> simp
    refine ⟨(zeroKey P, x i, blank P a), List.mem_flatMap.2 ⟨i, List.mem_finRange i, by rcases o with e | e <;> simp [e]⟩, ?_⟩
    have ok : ClaimOk P (flatClaim P a) := by rcases o with e | e <;> rw [e]; exacts [B.2.2.1, B.2.2.2.1]
    dsimp only
    rw [← verifyBy_eq, eval_blank B ok, if_pos fun j => by rw [w.1 j]; rfl, trueOutput, if_pos B.1.1]
    simpa [Lattice.hash] using w.2
  have law := (FreshOn.each (fun i => fresh_trial B (x i)) fun i j l => avoids_trial (inj.ne l)).law
  rw [Env.Pr, Env.law_map, rom, law, ← mean_ind_true, mean_map, some_wins, mean_won h,
    ENNReal.toReal_sub_of_le (pow_le_one₀ zero_le' tsub_le_self) (by simp), ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (mul_le_one' (by simp [one_le_pow₀]) tsub_le_self) (by simp), ENNReal.toReal_mul, toReal_differ] at le
  have w : work 0 0 (0 + 2 * (2 * n : ℕ)) = 4 * n := by
    simp only [work, mul_zero, Real.sqrt_zero, add_zero]; rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have t0 : (0 : ℝ) < (2 ^ P.T)⁻¹ := by positivity
  have := half_le (n := n) t0 (r := (2 ^ P.T)⁻¹ * (1 - 1 / 2 ^ 256))
    (by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast hn) (mul_le_of_le_one_right t0.le (by norm_num))
    (by rw [mul_comm]; gcongr; norm_num) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at le
  rw [w, div_eq_mul_inv]; unfold rom; linarith
end Vrf.Lattice.Witness

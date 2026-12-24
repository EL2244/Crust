import NoisyXor.Main
import Shared.Cryptography.Indist
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Notions
import Shared.Cryptography.Spaces
import Shared.Probability.Part
import Shared.Quantum.Interactive.Classical

/-! # Checks on the definitions

The assumption cannot be proved, but we can check that it is about the right experiment, that it is not false for a
trivial reason, and that it is about computation: attackers that try all keys break it. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter
open ThreeXors.Paper (Description)

variable {n m : ℕ} [NeZero n] {μ : ℝ}

/-- The left sides and the secret are uniform, and each equation is wrong with probability `μ`, independently. -/
theorem equations_mass (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (left : Tuples n m 3) (right : Str m) (x : Str n) :
    (equations μ n m).mass ((left, right), x) = 1 / ((n : ℝ) ^ 3) ^ m *
      (1 / 2 ^ n * ∏ i, if x (left i 0) + x (left i 1) + x (left i 2) = right i then 1 - μ else μ) := by
  have one (a y : F2) : ((bernoulliBit μ).map (a + ·)).mass y = if a = y then 1 - μ else μ := by
    have flipped : a + 1 = y ↔ ¬a = y := by revert a y; decide
    rw [Law.mass_map, Law.pr_eq, ex_bernoulliBit h0 h1]
    by_cases same : a = y <;> simp only [flipped, add_zero] <;> simp [same]
  change ((unif (Tuples n m 3)).ex fun a => (unif (Str n)).ex fun x' =>
    (Law.pi fun i => noisyXor μ fun j => x' (a i j)).pr fun y => ((a, y), x') = ((left, right), x)) = _
  rw [Law.ex_eq_sum_mass, Finset.sum_eq_single left (fun a _ other => by simp [other]) (by simp),
    Law.ex_eq_sum_mass, Finset.sum_eq_single x (fun a _ other => by simp [other]) (by simp)]
  simp only [Prod.mk.injEq, true_and, and_true, ← Law.mass_def, Law.mass_pi, noisyXor, one, Fin.sum_univ_three, mass_unif]
  simp

omit [NeZero n] in
theorem pr_guess (guess : Str n) : (unif (Str n)).pr (guess = ·) = 1 / 2 ^ n := by
  rw [(unif (Str n)).pr_congr (F := (· = guess)) fun _ => eq_comm, pr_unif_eq]
  simp

/-- An attacker that ignores the right sides finds the secret with probability `2 ^ -n`, however large it is. -/
theorem guessing_fails (A : Tuples n m 3 → Str n) : ((equations μ n m).pr fun q => A q.1.1 = q.2) = 1 / 2 ^ n := by
  refine ((unif (Tuples n m 3)).ex_congr fun a => Eq.trans ?_ (pr_guess (A a))).trans (Law.ex_const _ _)
  exact (unif (Str n)).ex_congr fun x => (Law.pi fun i => noisyXor μ fun j => x (a i j)).ex_const ((Law.pure x).pr (A a = ·))

/-- At the rate 1/2, which the theorem excludes, the equations say nothing and the assumption is true for every size. -/
theorem hard_at_rate_half (ε : ℝ) (S : ℕ → ℕ) : SecretIsHard ε (1 / 2) S := by
  suffices ∀ (n m S : ℕ) [NeZero n], Unpredictable (equations (1 / 2) n m) S (1 / 2) from .of_forall fun n _ => this n _ _
  intro n m S _ A _
  have blind (z : Str 3) : noisyXor (1 / 2) z = unif F2 := by rw [noisyXor, bernoulliBit_half]; exact law_add_left _
  simp only [equations, plantedLocal, blind]
  refine (unif (Tuples n m 3)).ex_le_const fun a => (Law.ex_comm (unif (Str n)) ((unif F2).iid (Fin m)) _).trans_le ?_
  exact Law.ex_le_const _ fun y =>
    (pr_guess (A (a, y))).trans_le (one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (NeZero.ne n)))

omit [NeZero n] in
/-- The same holds for distinct positions and for quantum attackers. -/
theorem hidden_at_rate_half (V : Attackers) (model : Positions) (ε : ℝ) (S : ℕ) : V.SecretHidden model ε (1 / 2) n S := by
  intro _ A _
  have blind (z : Str 3) : noisyXor (1 / 2) z = unif F2 := by rw [noisyXor, bernoulliBit_half]; exact law_add_left _
  simp only [plantedLocal, blind]
  refine (model.tuples n _ 3).ex_le_const fun a => (Law.ex_comm (unif (Str n)) ((unif F2).iid (Fin _)) _).trans_le ?_
  refine Law.ex_le_const _ fun y => (Law.ex_comm (unif (Str n)) (A (a, y)) _).trans_le (Law.ex_le_const _ fun guess => ?_)
  exact (pr_guess guess).trans_le (one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (NeZero.ne n)))

/-- The coin in the table on the front page: after the true values 1, 0, 1, 0, 1 it shows 0 with probability 9/64, or 14%. -/
theorem coin_of_the_table : 1 - chance (fun i : Fin 5 => if i.val % 2 = 0 then 1 else 0) = 9 / 64 := by
  have steps : chance (fun i : Fin 5 => if i.val % 2 = 0 then 1 else 0) =
      tilt (tilt (tilt (tilt (tilt (1 / 2) 1) 0) 1) 0) 1 := by
    simp only [chance, Fin.foldl_succ_last, Fin.foldl_zero]
    rfl
  rw [steps, show tilt (1 / 2) 1 = 3 / 4 by norm_num [tilt, min_def], show tilt (3 / 4) 0 = 5 / 8 by norm_num [tilt, min_def],
    show tilt (5 / 8) 1 = 13 / 16 by norm_num [tilt, min_def], show tilt (13 / 16) 0 = 23 / 32 by norm_num [tilt, min_def]]
  norm_num [tilt, min_def]

omit [NeZero n] in
/-- A noisy generator as the paper defines it, whose map a small circuit computes from a uniform public index, is one in our
sense. (The paper's circuit writes the positions in unary, and ours in binary.) -/
theorem noisyGenerator_of_public_index {k p c S : ℕ} {ε : ℝ} {map : Str p → LocalMap k (Fin n) (Fin m)}
    (small : HasCirc map c)
    (secure : ((unif (Str p)).bind fun w => (noisyOutputs μ (map w)).map (w, ·)) ≈[S + c, ε] unif _) :
    Attackers.classical.HasNoisyGenerator k μ n m S ε := by
  rw [← indistWith_noGates, ← unif_prod_unif] at secure
  exact ⟨law map, Attackers.classical_indist_iff.2 (indistWith_noGates.1
    (secure.map ((small.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) le_rfl))⟩

/-! ## The coins and dice -/

/-- A coin that stays fair errs half of the time, whatever is taken for its favorite. -/
theorem fair_coin_errs {h : ℕ} (dec : Str h → F2) {δ : ℝ} (rare : RarelyErrs (fun _ => unif F2) dec δ) : 1 / 2 ≤ δ := by
  refine le_trans ?_ (rare 1 1 0)
  refine (unif (Tuples 1 1 3)).const_le_ex fun left => (unif (Fin 1 → Str h)).const_le_ex fun σ => ?_
  refine le_of_eq (Eq.trans ?_ (Law.pr_pi_apply (fun _ : Fin 1 => unif F2) 0 (· ≠ dec (∑ j, σ (left 0 j)))).symm)
  rw [Law.pr_not, pr_unif_eq]
  norm_num

/-- A single equation is exactly uniform, so it meets the premise of `TossesLookUniform` with the advantage 0. -/
theorem one_equation_is_uniform : (equations μ n 1).map Prod.fst = unif _ := by
  rw [← unif_prod_unif]
  refine Law.bind_congr (unif (Tuples n 1 3)) fun a => congrArg (Law.map · (Prod.mk a))
    (?_ : ((unif (Str n)).bind fun x => Law.pi fun i => noisyXor μ fun j => x (a i j)) = unif (Str 1))
  have value : (law fun x : Str n => ∑ j, x (a 0 j)) = unif F2 :=
    law_of_surjective (AddMonoidHom.mk' (fun x : Str n => ∑ j, x (a 0 j)) fun _ _ => Finset.sum_add_distrib) fun b =>
      ⟨fun _ => b, (Fin.sum_univ_three fun _ => b).trans (by revert b; decide)⟩
  have single (ν : Fin 1 → Law F2) : Law.pi ν = (ν 0).map fun b _ => b := by
    rw [← Law.pi_map_apply ν 0, Law.map_map]
    exact (Law.map_congr _ fun y => funext fun i => congrArg y (Subsingleton.elim _ _)).symm
  simp only [unif_fun (Fin 1) F2, single, noisyXor]
  refine (Law.bind_comm (unif (Str n)) (bernoulliBit μ) fun x e => .pure fun _ : Fin 1 => ∑ j, x (a 0 j) + e).trans ?_
  refine (Law.bind_congr _ fun e => ?_).trans (Law.bind_const _ _)
  exact (law_comp value fun b (_ : Fin 1) => b + e).trans (law_comp (law_add_right e) fun b (_ : Fin 1) => b)

/-- A coin that always shows 0 never errs, but its tosses do not look uniform. -/
theorem constant_coin_is_noticed {h : ℕ} : ¬TossesLookUniform fun _ : Str h => Law.pure (0 : F2) := fun uniform => by
  have close := uniform 1 1 0 0 (Indist.of_eq one_equation_is_uniform) (fun p => p.2 0) (IsProj.hasCirc (by fun_prop))
  have fair : ((unif (Tuples 1 1 3 × (Fin 1 → F2))).pr fun p => p.2 0 = 1) = 1 / 2 :=
    (pr_unif_snd fun y : Fin 1 → F2 => y 0 = 1).trans ((pr_unif_comp (law_apply 0) (· = 1)).trans (by simp [pr_unif_eq]))
  rw [fair] at close
  simp [tosses, Law.pr] at close
  linarith

/-! ## Noisy generators and hints -/

/-- At the rate 1/2 a noisy generator comes for free. -/
theorem generator_at_rate_half (k S : ℕ) : Attackers.classical.HasNoisyGenerator k (1 / 2) n m S 0 := by
  refine ⟨.pure fun _ => (0, 0), Attackers.classical_indist_iff.2 (Indist.of_eq ?_)⟩
  simp only [Law.pure_bind, Law.prod, noisyOutputs, withNoise, bernoulliBit_half, unif_map, law_add_left, Law.bind_const,
    unif_fun (Fin m) F2]

/-- The size at which attackers of every kind can look up any function in a table. -/
def searchSize (X Y : Type) [Bits X] [Fintype X] [Bits Y] : ℕ := 9 * (Fintype.card X * (len X + 2 * len Y)) + 2 * len Y

theorem Attackers.computes_table (V : Attackers) {X Y : Type} [Bits X] [Faithful X] [Fintype X] [Bits Y] (f : X → Y) :
    V.Computes (fun x => .pure (f x)) (searchSize X Y) := by
  rcases V with _ | ⟨gates, finite, advice⟩
  · exact computes_classical ((HasCirc.table f).mono (by unfold searchSize; omega))
  · exact (HasCirc.table f).hasQCirc finite.contains

open Finset in
omit [NeZero n] in
/-- Below the rate 1/2, trying all keys breaks every local map with enough outputs, whatever its law. Noisy outputs are close
to the outputs under some key, and uniform strings are not. -/
theorem generators_fall_to_search (V : Attackers) (k : ℕ) (nonneg : 0 ≤ μ) (rate : μ ≤ 1 / 2)
    (stretch : 8 * (n + 2) ≤ (1 - 2 * μ) ^ 2 * m) {ε : ℝ} : ∃ S, V.HasNoisyGenerator k μ n m S ε → 1 / 2 ≤ ε := by
  classical
  let γ := (1 - 2 * μ) / 4
  let Near (f : LocalMap k (Fin n) (Fin m)) (y : Str m) (x : Str n) : Prop :=
    #{i ∈ univ | y i ≠ (f i).2 (x ∘ (f i).1)} ≤ #(univ : Finset (Fin m)) * (1 / 2 - γ)
  let D (p : LocalMap k (Fin n) (Fin m) × Str m) : F2 := if ∃ x, Near p.1 p.2 x then 1 else 0
  have gap : 0 ≤ γ := div_nonneg (by linarith) four_pos.le
  have tail : Real.exp (-(2 * #(univ : Finset (Fin m)) * γ ^ 2)) ≤ 1 / 2 ^ n / 4 := by
    rw [Real.exp_neg, ← one_div, div_div, show (2 : ℝ) ^ n * 4 = 2 ^ (n + 2) by ring]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc _ ≤ Real.exp 1 ^ (n + 2) := pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le _
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp, card_univ, Fintype.card_fin]; push_cast; simp only [γ]; linarith
  refine ⟨_, fun ⟨F, secure⟩ => le_trans ?_ (secure _ (V.computes_table D))⟩
  have real : ((F.bind fun f => (noisyOutputs μ f).map (f, ·)).pr fun p => ¬D p = 1) ≤ 1 / 4 := by
    refine F.ex_le_const fun f => (unif (Fin n → F2)).ex_le_const fun x => ?_
    refine le_trans (Law.pr_mono _ fun y far => ?_) ((Law.hoeffding_count_upper
      (fun i => withNoise μ (f i).2 (x ∘ (f i).1)) univ (fun i y => y ≠ (f i).2 (x ∘ (f i).1)) (p := μ)
      (fun i _ => ?_) gap).trans (tail.trans ?_))
    · have : ¬Near f y x := fun near => far (ite_eq_left ⟨x, near⟩)
      exact (show μ + γ = 1 / 2 - γ by simp only [γ]; ring) ▸ (not_le.1 this).le
    · rw [withNoise, Law.pr_map, Law.pr_eq, ex_bernoulliBit nonneg (by linarith)]
      simp
    · gcongr
      exact (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have ideal : ((F.prod (unif (Str m))).pr fun p => D p = 1) ≤ 1 / 4 := F.ex_le_const fun f => by
    refine (Law.pr_mono (unif (Str m)) (E' := fun y => ∃ x, Near f y x) fun y near => by_contra fun far =>
      zero_ne_one ((ite_eq_right far).symm.trans near)).trans
      ((Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ n / 4) fun x => ?_).trans_eq ?_)
    · rw [unif_fun]
      exact (Law.hoeffding_count_lower (fun _ : Fin m => unif F2) univ (fun i y => y ≠ (f i).2 (x ∘ (f i).1)) (p := 1 / 2)
        (fun i _ => by rw [Law.pr_not, pr_unif_eq]; norm_num) gap).trans tail
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      field_simp
  rw [Law.pr_not] at real
  exact le_trans (by linarith) (le_abs_self (((F.bind fun f => (noisyOutputs μ f).map (f, ·)).pr fun p => D p = 1) -
    (F.prod (unif (Str m))).pr fun p => D p = 1))

/-- Trying all hidden bits finds the first one with probability 3/4, because the string that it does not select fits the
circuit at most half of the time. -/
theorem exists_hint_guess (s : ℕ) : ∃ guess : F2 → Description n s (n * n) × (Fin n → F2 → Str n) → F2,
    ∀ g x, 3 / 4 ≤ (hints g x).ex fun Y => (law (guess · (g, Y))).pr (· = x 0) := by
  classical
  let fitting (g : Description n s (n * n)) (b : F2) : Finset (Str n) :=
    (Finset.univ.filter fun x : Str n => x 0 = b).image fun x j => g.run x (finProdFinEquiv (0, j))
  let guess (c : F2) (p : Description n s (n * n) × (Fin n → F2 → Str n)) : F2 :=
    if p.2 0 c ∈ fitting p.1 c then c else c + 1
  refine ⟨guess, fun g x => ?_⟩
  have few : ((unif (Str n)).pr (· ∈ fitting g (x 0 + 1))) ≤ 1 / 2 := by
    refine le_trans ?_ ((pr_unif_comp (law_apply (K := fun _ : Fin n => F2) 0) (· = x 0 + 1)).trans
      (by simp [pr_unif_eq])).le
    rw [pr_unif_mem, pr_unif]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 Finset.card_image_le) (Nat.cast_nonneg _)
  have other : (law fun z : Fin n → F2 → Str n => z 0 (x 0 + 1)) = unif (Str n) :=
    (law_comp (law_apply (K := fun _ : Fin n => F2 → Str n) 0) fun w => w (x 0 + 1)).trans (law_apply _)
  have each (z : Fin n → F2 → Str n) : 1 - (if z 0 (x 0 + 1) ∈ fitting g (x 0 + 1) then 1 else 0 : ℝ) / 2 ≤
      (law (guess · (g, fun v b j => if b = x v then g.run x (finProdFinEquiv (v, j)) else z v b j))).pr (· = x 0) := by
    have fits : (fun j => g.run x (finProdFinEquiv (0, j))) ∈ fitting g (x 0) :=
      Finset.mem_image.2 ⟨x, by simp, rfl⟩
    rw [pr_law, Law.pr_eq, ex_unif_F2]
    rcases F2.eq_zero_or_one (x 0) with h | h <;> rw [h] at fits ⊢ <;>
      simp [guess, h, fits, show (1 + 1 : F2) = 0 from rfl] <;> split_ifs <;> norm_num
  refine le_trans ?_ ((unif _).ex_mono each)
  rw [Law.ex_sub, Law.ex_const, Law.ex_div_const, ← Law.pr_eq, pr_unif_comp other (· ∈ fitting g (x 0 + 1))]
  linarith

/-- So a large enough circuit solves the hint problem. -/
theorem hints_fall_to_search (s : ℕ) : ∃ S, Attackers.classical.SolveHints n s S := by
  obtain ⟨guess, wins⟩ := exists_hint_guess (n := n) s
  refine ⟨4 + _, fun p => law (guess · p), ⟨law guess, fun f _ => (HasCirc.table f).mono (Nat.le_add_left _ 4),
    fun _ => rfl⟩, fun g x => le_trans ?_ (wins g x)⟩
  have : (1 : ℝ) / ((4 + Fintype.card (Description n s (n * n) × (Fin n → F2 → Str n)) *
      (len (Description n s (n * n) × (Fin n → F2 → Str n)) + 2 * len F2) : ℕ) : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le four_pos (by exact_mod_cast Nat.le_add_right _ _)
  linarith

/-! ## Trying all keys

The route from a hard predicate to the hint problem holds for any extra gates. If every function is a gate, then the hint
problem is easy, so no predicate is hard. -/

/-- Every function is a gate. -/
def allGates : GateSet := fun _ _ _ => True

theorem hasCircWith_allGates {X : Type} [Bits X] [Faithful X] (f : X → F2) : HasCircWith allGates f (len X) := by
  classical
  have number : Fin (len X) ≃ Idx X := (Fintype.equivFinOfCardEq card_idx).symm
  let read (x : X) : Str (len X) := fun i => bit (number i) x + (0 : Str (len X)) i
  have injective : Function.Injective read := fun x y same => Faithful.inj (funext fun j => by
    simpa [read, bits] using congrFun same (number.symm j))
  refine hasCircWith_F2.2 ⟨_, by omega, _, .extra 0 (len X) (Function.extend read f 0) (fun i => bit (number i)) 0 .start
    trivial fun i => .inl ⟨_, rfl⟩, .inl (funext fun x => (injective.extend_apply f 0 x).symm)⟩

theorem not_hard_for_allGates {k d : ℕ} {P : Predicate k} (model : Positions) (hd : 0 < d) (varies : ∃ z z', P z ≠ P z') :
    ¬∀ᶠ u in atTop, ∀ L, HardPredicate allGates model P d u L := fun hard => by
  obtain ⟨κ, μ, hκ, nonneg, rate, toParities⟩ := parities_of_predicate P varies hd
  have hard : Hardness.polynomial.Allows (HardPredicate allGates model P d) := fun _ => hard.mono fun _ h L _ => h L
  have hint := hint_of_parities hκ (by omega) nonneg rate (hard.step (toParities allGates model))
  obtain ⟨y, hint, pos⟩ := ((hint 12).and (eventually_ge_atTop 1)).exists
  obtain ⟨guess, wins⟩ := exists_hint_guess (n := 2 ^ y) ((2 ^ y) ^ 3)
  refine hint _ le_rfl (hintSolved_iff.2 ⟨1, guess, fun c => (hasCircWith_allGates _).mono ?_, fun g x => ?_⟩)
  · have two : 2 ≤ 2 ^ y := two_pow_le pos
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin, ZMod.card]
    rw [pow_mul']
    generalize 2 ^ y = n at two
    have wires : n + n ^ 3 + n * n ≤ n ^ 4 := by nlinarith [Nat.mul_le_mul_left (n ^ 3) two, Nat.mul_le_mul_left (n * n) two]
    have room : 16 ≤ n ^ 4 := Nat.pow_le_pow_left two 4
    calc _ ≤ 6 * ((n + n ^ 3 + n * n) * (n + n ^ 3 + n * n)) := by nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n * n)]
      _ ≤ n ^ 4 * (n ^ 4 * n ^ 4) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul wires wires)
      _ = _ := by ring
  · have four : (1 : ℝ) / ((2 ^ (12 * y) : ℕ) : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le four_pos (by exact_mod_cast two_pow_le (show 2 ≤ 12 * y by omega))
    refine le_trans (by linarith) ((wins g x).trans_eq ?_)
    simp only [pr_law, Law.pr_eq]
    exact Law.ex_comm _ _ _


/-- **Trying all keys breaks both assumptions of Theorem 5.1,** for every predicate that is not constant. -/
theorem predicates_fall_to_search (V : Attackers) (model : Positions) {k d : ℕ} {P : Predicate k} (hd : 0 < d)
    (varies : ∃ z z', P z ≠ P z') : ∃ S : ℕ → ℕ,
      (¬∀ᶠ u in atTop, V.KeyHidden model P (2 ^ u) (stretch d u) (S u) (1 - tiny k d u)) ∧
        ∀ ν, ¬∀ᶠ u in atTop, V.LooksIndependent model P ν (2 ^ u) (stretch d u) (S u) (1 - tiny k d u) := by
  let Seen (u : ℕ) := Tuples (2 ^ u) (stretch d u) k × Str (stretch d u)
  refine ⟨fun u => max (searchSize (Seen u) (Str (2 ^ u))) (searchSize (Seen u) F2), fun hidden => ?_, fun ν looks => ?_⟩
  · exact not_hard_for_allGates model hd varies (hidden.mono fun u hidden L => .inl (keyHiddenWith_of_planted fun A _ =>
      hidden _ ((V.computes_table A).mono (le_max_left ..))))
  · exact not_hard_for_allGates model hd varies (looks.mono fun u looks L => .inr ⟨ν, looksIndependentWith_of_planted
      fun D _ => looks _ ((V.computes_table D).mono (le_max_right ..))⟩)

/-- Below the rate 1/2 the equations determine the secret, and trying all secrets finds it. -/
theorem secret_falls_to_search (V : Attackers) (model : Positions) {ε μ : ℝ} (hε : 0 < ε) (nonneg : 0 ≤ μ) (rate : μ < 1 / 2) :
    ∃ S : ℕ → ℕ, ¬∀ᶠ n in atTop, V.SecretHidden model ε μ n (S n) := by
  obtain ⟨d, hd, enough⟩ := exists_stretch_le_power (s := 1 + ε) (by linarith)
  let P : Predicate 3 := withNoise μ fun z => ∑ j, z j
  have visible := withNoise_eq_iff (Q := fun z : Str 3 => ∑ j, z j) nonneg rate
  refine ⟨fun n => searchSize (Tuples n ⌈(n : ℝ) ^ (1 + ε)⌉₊ 3 × Str ⌈(n : ℝ) ^ (1 + ε)⌉₊) (Str n), fun hidden =>
    not_hard_for_allGates (P := P) model hd (by simp only [P, ne_eq, visible]; decide) ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually hidden] with u hidden L
  have half : HardWith allGates (model.tuple 3 (Fin (2 ^ u))) P (power (1 + ε) u) (2 ^ L + stretch d u * 6) (1 / 2) :=
    .inl (keyHiddenWith_of_planted fun A _ => le_trans (Law.pr_mono _ fun q same => same.resolve_right
      fun ⟨even, _⟩ => absurd ((visible _ _).1 (even 0)) (by decide))
      ((hidden inferInstance _ (V.computes_table A)).trans (by norm_num)))
  exact half.weaken Law.pure (enough u) le_rfl
    (one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (Nat.two_pow_pos _).ne')) fun even => even

/-! ## The conclusion -/

/-- Public keys are not to be had for free: they give one-way functions. Quantum attackers can mount every classical
attack. -/
theorem public_keys_give_one_way_function (V : Attackers) (h : V.PublicKeysExist .polynomial) :
    OneWayFunctionExists Polynomially := by
  rcases V with _ | ⟨gates, finite, advice⟩
  · exact (CCAEncryptionExists.encryptionExists h).oneWayFunctionExists
  · exact (Shared.Quantum.PostQuantumCCAEncryptionExists.ccaEncryptionExists h
      finite.contains).encryptionExists.oneWayFunctionExists

end NoisyXor

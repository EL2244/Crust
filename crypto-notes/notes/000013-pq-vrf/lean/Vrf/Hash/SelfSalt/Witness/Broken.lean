import Vrf.Hash.SelfSalt.Witness.Birthday
import Vrf.Hash.SelfSalt.Proof.Figures
/-! A last value forks, and the plain chain of short values forks and goes on. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Hash.Bias Function
variable {X Msg V : Type} {w q : ℕ} [Fact (w ≤ 32)] (e : Point w Msg ↪ X)

abbrev pt (j : ℕ) (b : Fin q → Str w) (i : Fin q) : X := e (.link 0 (ix j) 0 (b i))
omit [Fact (w ≤ 32)] in
theorem pt_inj (j) {b : Fin q → Str w} (h : Injective b) : Injective (pt e j b) := fun _ _ k =>
  h (Point.link.inj (e.injective k)).2.2.2
theorem fixed_steps (g j) (b : Fin q → Str w) :
    fixed g (each q fun i => step (oracle e) 0 j 0 (b i)) = .pure (cw ∘ g ∘ pt e j b) := fixed_each_pure fun _ => rfl
omit [Fact (w ≤ 32)] in
theorem fixed_calls (g : X → Node) (p : Fin q → X) : fixed g (each q fun i => (call (p i) : Code X Node)) = .pure (g ∘ p) :=
  fixed_each_pure fun _ => rfl
theorem last_le (j) (b : Fin q ↪ Str w) : 1 - pr (unif (Fin q → Str w)) Injective ≤
    presents (check (oracle e)) (skips · ≤ 0) (fun C => ¬ (values C j).Subsingleton) (lastFork e j b) := by
  rw [presents, rom_pr, ← not_inj, ← mean_cuts fun y => ind (¬ Injective y)]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (le_trans (le_of_eq ?_) (random_le
    (p := (each q fun i => call (pt e (j + 1) b i)) >>= pure) (φ := fun y => ind (¬ Injective (cw (w := w) ∘ y))) fun g => ?_))
  · rw [random, fresh (pt_inj e (j + 1) b.injective) fun _ => rfl]; simp [lazy_pure]
  simp only [lastFork, fixed_seq, fixed_calls, fixed_steps, fixed_pure, PMF.pure_bind, mean_pure, fixed_mapM (fixed_check e g _)]
  by_cases h : Injective (cw (w := w) ∘ g ∘ pt e (j + 1) b)
  · simp [h]
  obtain ⟨c, k, d, y⟩ := twins_some h
  obtain ⟨u, v, l, f, n, s⟩ := fill_spec (at_ e g 0) 0 j ((cw ∘ g ∘ pt e (j + 1) b) c.1) 0
  have a (i) (z : (cw ∘ g ∘ pt e (j + 1) b) i = (cw ∘ g ∘ pt e (j + 1) b) c.1) :
      checkAt e g ⟨0, u, v⟩ ((l ++ [b i]).map .next) = some (l ++ [b i]) :=
    (follow_plain ..).trans (if_pos ((s [b i]).2 ⟨by rw [Nat.zero_add]; exact z, trivial⟩))
  simp only [k, Option.elim, fixed_seq, fixed_fill (fixed_step e g _), f, fixed_pure, PMF.pure_bind, mean_pure, List.map_cons,
    List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, a _ rfl, a _ y.symm]
  refine ind_mono fun _ => ⟨by simp [skips, Move.skips, Function.comp_def], by simp, fun s => d (b.injective
    (s ⟨l ++ [b c.1], by simp, by simp [← n]⟩ ⟨l ++ [b c.2], by simp, by simp [← n]⟩))⟩
theorem fixed_two {g : X → Node} {G : ℕ → V → Code X V} {f : ℕ → V → V} [DecidableEq V] (h : ∀ j a, fixed g (G j a) = .pure (f j a))
    (v x z) (a : f 1 x = v) (b : f 2 z = x) : fixed g (plain G 0 v [x, z]) = .pure (some [x, z]) := by
  simp [plain, fixed_seq, h, a, b, Bias.fixed_map, fixed_pure, PMF.pure_map]
theorem plain_le (b : Fin q ↪ Str w) : pr (unif (Fin q → Str w)) Injective * (1 - pr (unif (Fin q → Str w)) Injective) ≤
    presents (plainCheck e) (fun _ => True) (¬ Sound ·) (plainFork e b) := by
  rw [presents, rom_pr, ← not_inj, pr_mean, ← ENNReal.toReal_mul, ← mean_mul_const,
    ← mean_cuts fun x => ind (Injective x) * _]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (le_trans ?_ (random_le
    (p := (each q fun i => call (pt e 2 b i)) >>= fun x => (each q fun i => call (pt e 1 (cw ∘ x) i)) >>= fun y => pure (x, y))
    (φ := fun r => ind (Injective (cw (w := w) ∘ r.1) ∧ ¬ Injective (cw (w := w) ∘ r.2))) fun g => ?_))
  · rw [random, fresh (pt_inj e 2 b.injective) fun _ => rfl]
    refine mean_mono _ fun x _ => ?_
    by_cases h : Injective (cw (w := w) ∘ x); swap
    · simp [h]
    rw [fresh (pt_inj e 1 h) fun i => dif_neg fun ⟨_, k⟩ => absurd (Point.link.inj (e.injective k)).2.1 (by decide),
      ← mean_cuts fun y => ind (¬ Injective y)]
    simp [h, lazy_pure]
  simp only [plainFork, fixed_seq, fixed_calls, fixed_steps, fixed_pure, PMF.pure_bind, mean_pure]
  by_cases h : Injective (cw (w := w) ∘ g ∘ pt e 2 b) ∧ ¬ Injective (cw (w := w) ∘ g ∘ pt e 1 (cw ∘ g ∘ pt e 2 b)); swap
  · simp [h]
  obtain ⟨c, k, d, y⟩ := twins_some h.2
  have a (i) (u) := fixed_two (g := g) (G := (step (oracle e) 0 · 0)) (fun j a => fixed_step e g 0 j 0 a)
    ((cw ∘ g ∘ pt e 1 (cw ∘ g ∘ pt e 2 b)) c.1) ((cw ∘ g ∘ pt e 2 b) i) (b i) u rfl
  simp only [k, Option.elim, List.mapM_cons, List.mapM_nil, plainCheck, fixed_seq, a _ rfl, a _ y.symm, PMF.pure_bind,
    fixed_pure, mean_pure]
  refine ind_mono fun _ => ⟨trivial, by simp, fun s => d (h.1 ?_)⟩
  exact (s 0).1 ⟨_, _, .head _, rfl⟩ ⟨_, .head _, rfl⟩ ⟨_, .tail _ (.head _), rfl⟩
theorem calls_steps (j) (b : Fin q → Str w) : Calls (each q fun i => step (oracle e) 0 j 0 (b i)) q :=
  Law.calls_mono (calls_each fun _ => calls_step e ..) (by omega)
omit [Fact (w ≤ 32)] in
theorem card_str : Fintype.card (Str w) = 256 ^ w := by simp
theorem catch_holds : Catch := fun _ _ e => by
  have c : (2 ^ 68) ^ 2 = Fintype.card (Str 17) := by rw [card_str]; norm_num
  refine ⟨Embedding.nonempty_of_card_le (by rw [← c, Fintype.card_fin]; norm_num), fun j b =>
    ⟨calls_seq (calls_steps e _ b) fun y => ?_, le_trans ?_ (last_le e j b)⟩⟩
  · cases twins y
    exacts [trivial, Law.calls_map.2 (calls_fill (calls_step e _) ..)]
  linarith [(inj_between c (by norm_num)).2]
omit [Fact (w ≤ 32)] in
theorem fifth {p : ℝ} (h : 1 / 2 ≤ p ∧ p ≤ 5 / 8) : 1 / 5 ≤ p * (1 - p) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)]
theorem plainBreaks : PlainBreaks := by
  refine ⟨?_, fun _ _ e => ?_⟩
  · have k {N : ℕ} (h : N ≤ 2 ^ 66) : heavy 16 N ≤ 1 / 2 ^ 100 := by
      have := choose_le h
      have l : (N : ℝ) ≤ 2 ^ 66 := by exact_mod_cast h
      unfold heavy loads
      calc _ ≤ ((2 ^ 161 * 256 ^ 16 : ℕ) : ℝ) * (2 ^ 66 * (((2 ^ 66 : ℕ) : ℝ) ^ 31 / (Nat.factorial 32 : ℕ)) * (1 / 256 ^ 16) ^ 32) := by
            gcongr; exact this.trans (by gcongr)
        _ ≤ _ := by norm_num [Nat.factorial]
    have a := k (N := 2 ^ 65 + 2) (by norm_num); have b := k (N := 2 ^ 65 + 32) (by norm_num)
    unfold pairBound
    norm_num at a b ⊢; linarith
  have c : (2 ^ 64) ^ 2 = Fintype.card (Str 16) := by rw [card_str]; norm_num
  refine ⟨Embedding.nonempty_of_card_le (by rw [← c, Fintype.card_fin]; norm_num), fun b =>
    ⟨calls_seq (calls_steps e 2 b) fun x => Law.calls_map.2 (calls_steps e 1 x), le_trans ?_ (plain_le e b)⟩⟩
  exact fifth (inj_between c (by norm_num))
end Vrf.Hash.SelfSalt

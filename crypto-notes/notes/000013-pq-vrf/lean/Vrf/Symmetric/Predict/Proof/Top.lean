import Vrf.Symmetric.Predict.Proof.Wrap
import Vrf.Symmetric.Predict.Proof.Thick
import Vrf.Select.Main
/-! # The bound on prediction -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Predict
open Quantum (Tabled)
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K A Pk : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} [Fintype A] [Nonempty A] {Seen : Pk → Type}
  (see : Option (M.Key × A) → (p : Pk) → Seen p) {ν : (z : Z) → PMF (V z)} {E : Env G RG}

abbrev Out (M : Mode V RG K) (A : Type) (Seen : Pk → Type) :=
  ((Prop × M.X × St M No (Saw M Seen)) × M.X × (M.Key → M.X) × M.X) × (M.Key × A) × Keyed.Log (One M) (M.Key × A)
def Won (r : Out M A Seen) : Prop := r.1.1.1 ∨ ¬ (r.1.1.2.2.1.map (·.2.1)).Nodup
def all' (p : M.S × M.R → Low M Seen Prop) (b : Bool) (W : Out M A Seen × (Unit → Equiv.Perm M.X) → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  sample (unif _) >>= fun pk => W <$> (probes M see).game (unif _) b (player' M pk (p pk))
def Near (x : M.In) : Prog (Z ⊕ G) (Two V RG) Prop := sample (unif (M.S × M.R)) >>= fun pk =>
  left (.ask (M.seedAt pk.1) fun a => .ask (M.inputAt pk x) fun b => .ret (M.block _ b = M.block _ a))
theorem fs (g : Table (Two V RG)) (β : Type) (p : PMF β) : fixed g (sample p) = p := PMF.bind_pure _
theorem near_le (ok : M.Ok ν) (x : M.In) : (beside (.random ν) E).Pr (Near x) ≤ 1 / card M.X := by
  refine Env.pr_le_ofReal _ (by positivity) ((law_sample_true ..).le.trans (mean_le _ fun pk _ => ?_))
  rw [Proof.law_left, Env.law_random, ← mean_ind_true]
  simp only [lazy, mean_bind, update_of_ne ((ok.inputs pk).2 x), mean_pure]
  refine mean_le _ fun a _ => ?_
  rw [← mean_map (ν _) (M.block (M.inputAt pk x)) fun v => ind (v = M.block _ a), (ok.hashes pk x).2, mean_ind_eq, ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos)]
  simp
theorem real_le [Fintype M.In] (ok : M.Ok ν) (hE : Whole E) (B : (M.probed see).Player (List (M.In × M.X))) (n : ℕ) :
    (M.probed see).chance (M.world ν E) ((M.probed see).predicts n) B ≤
      (beside (.random ν) E).Pr (all' see (wrapped see n B) true fun r => Won r.1) + card M.In / card M.X := by
  rw [System.chance, Env.Pr, Mode.world, idealPerm, law_table]
  refine (Proof.pr_le_sum (tabled hE) _ (fun o : Option M.In => o.elim (all' see (wrapped see n B) true fun r => Won r.1) Near) fun g => ?_).trans ?_
  swap
  · rw [Fintype.sum_option]
    exact add_le_add_right ((Finset.sum_le_sum fun x _ => near_le ok x).trans_eq (by simp [div_eq_mul_inv])) _
  have nd (z) : NoDraw (M.hash z) := noDraw_map _ (noDraw_call _)
  have nr (x : M.In) : fixed g (Near x) True = mean (unif (M.S × M.R)) fun pk => ind (hx (pk := pk) g x = val g (M.hash (M.seedAt pk.1))) := by
    rw [← mean_ind_true, Near, mean_fixed_sample]; exact mean_congr _ fun _ _ => mean_pure ..
  simp only [Fintype.sum_option, Option.elim, nr]
  simp only [← mean_sum, ← mean_ind_true, all', game_eq', mean_fixed_sample, mean_fixed_map,
    fixed_drop, System.game, Quantum.Code.run, LawfulMonad.bind_assoc, bind_map_left, if_true, pure_bind, fixed_bind_val g (nd _),
    fixed_bind_val g (ok.plain _).1, ← mean_add, Won]
  simp only [← mean_add_const (unif _)]
  rw [mean_unif_prod, mean_comm]
  refine mean_mono _ fun s _ => ?_
  rw [mean_comm, mean_comm (unif M.R), mean_unif_prod]
  refine mean_mono _ fun k _ => ?_
  set c := val g (M.hash (M.seedAt s))
  have e (a : A) := mean_target M (ok.onto g s k) (c + M.inn k) fun r P =>
    mean (fixed g ((wrapped see n B (s, r)).serve (mid M see (s, r) c P true (k, a)) ([], [])))
      (fun x => ind (x.1 ∨ ¬ (x.2.1.map (·.2.1)).Nodup)) + ∑ x, ind (hx (pk := (s, r)) g x = c)
  refine le_trans ?_ (mean_congr _ fun a _ => e a).ge
  rw [mean_comm (unif A)]
  refine mean_mono _ fun P _ => ?_
  have := ok.commits g P s k _ ((Equiv.ofBijective _ (ok.onto g s k)).apply_symm_apply _)
  rw [mean_fixed, (congrArg (fixed · _) (funext fun c => by cases c <;> rfl)).trans this, mean_pure, mean_fixed_sample]
  refine mean_mono _ fun a _ => ?_
  generalize (Equiv.ofBijective _ (ok.onto g s k)).symm _ = r
  by_cases far : ∀ x, hx (pk := (s, r)) g x ≠ c
  · exact le_add_right (coupled see far _ [] [] ([], []) ⟨nofun, nofun, by simp, by simp⟩)
  · obtain ⟨x, h⟩ := not_forall.1 far
    exact le_add_left ((mean_le _ fun _ _ => ind_le_one _).trans ((ind_pos (not_not.1 h)).ge.trans
      (Finset.single_le_sum (f := fun x => ind (hx (pk := (s, r)) g x = c)) (fun _ _ => zero_le) (Finset.mem_univ x))))
variable {p : M.S × M.R → Low M Seen Prop}
theorem ideal_le (hE : Whole E) {Q ε} (lose : ∀ pk g P, ∀ r ∈ (fixed g ((p pk).serve (below M nans (M.inputAt pk) (blank M see) P none) ([], []))).support, ¬ r.1) :
    (beside (.random ν) E).Pr (all' see p false fun r => Won r.1 ∨ Keyed.Bad (unif _) Q ε r.1.2.1 r.1.2.2) ≤
      (beside (.random ν) E).Pr (whole M nans (blank M see) p false fun _ r => Keyed.Bad (unif M.Key) Q ε r.2.1 r.2.2) := by
  refine Proof.pr_le (tabled hE) fun g => ?_
  simp only [← mean_ind_true, all', whole, game_eq, game_eq', mean_fixed, mean_fixed_map, fs, mid_false, Bool.false_eq_true, if_false]
  refine mean_mono _ fun pk _ => ?_
  rw [mean_unif_prod]
  refine mean_mono _ fun k _ => mean_le _ fun a _ => mean_mono _ fun P _ => mean_mono _ fun c _ => mean_mono _ fun t _ =>
    mean_mono _ fun y _ => mean_mono _ fun r hr => ind_mono ?_
  rintro ((h | h) | h)
  · exact (lose _ _ _ r hr h).elim
  · refine .inr (.inr (.inr fun nd => h ?_))
    rw [List.map_cons, List.nodup_cons, List.map_map] at nd
    exact .of_map (fun h : M.X => (⟨(), h + M.inn k⟩ : Sigma (One M))) (by rw [List.map_map]; exact nd.2)
  · exact bad_widen h
theorem spoilt_le (ok : M.Ok ν) (hE : Whole E) {η : ℝ} {m j n : ℕ} (h₁ : ∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ η)
    (h₂ : ((j + 2) * m : ℝ) / card M.Key ≤ η) (hm : m < card M.X) (pk) (hn : Law.Calls req (p pk) n) :
    (probes M see).chance (unif _) (beside (.random ν) E) false (player' M pk (p pk)) (fun r => (probes M see).Spoilt (unif _) η r.2 r.1.2.2) ≤
      M.thick m j n := by
  have t0 : 0 ≤ M.thick m j n := by unfold Mode.thick; positivity
  rw [Keyed.Probes.chance, mass, ← mean_ind, ← law_map_true]
  have X := Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 (Nat.succ_le_of_lt hm))
  refine one_le (tabled hE) t0 fun g => ?_
  simp only [← mean_ind_true, game_eq', mean_fixed, mean_fixed_map, fs, mid_false, Bool.false_eq_true, if_false, mean_coin]
  refine mean_le _ fun k _ => ?_
  rw [mean_comm]
  refine mean_le _ fun c _ => ?_
  rw [mean_comm]
  refine mean_le _ fun t _ => ?_
  refine (mean_mono _ (g' := fun P => (ind (¬ Thin m (P ()) (- M.out ·)) + ind (¬ Thin m (P ()) t)) +
    card M.X * (n.choose (j + 1) * (card M.Key / card M.X) ^ (j + 1))) fun P _ => mean_le _ fun y _ => ?_).trans ?_
  · refine (mean_mono _ fun r _ => (ind_mono (spoilt h₁ h₂)).trans ((ind_or_le _ _).trans (add_le_add_left (ind_or_le _ _) _))).trans ?_
    rw [mean_add, mean_const]
    exact add_le_add_right (few_le g _ _ hn) _
  · have u (f) : mean (unif (Unit → Equiv.Perm M.X)) (fun P => ind (¬ Thin m (P ()) f)) ≤ _ :=
      (mean_unif_congr (Equiv.funUnique Unit _) fun P => ind (¬ Thin m P f)).le.trans (thin_le ok.inn f)
    rw [mean_add_const, mean_add]
    refine (add_le_add_left (add_le_add (u _) (u _)) _).trans (le_of_eq ?_)
    have a : (0 : ℝ) < (card M.X).descFactorial (m + 1) := by exact_mod_cast Nat.pos_of_ne_zero X
    have b : (0 : ℝ) < card M.X := by exact_mod_cast card_pos
    simp (disch := positivity) only [Mode.thick, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    simp only [div_eq_mul_inv]; ring
theorem predicting : Predicting := by
  intro Z G K V RG _ M ν E μ m ε _ ok hE hε _ A Pk _ _ Seen _ see B r q d h q' d' u n g m' j η h₁ h₂ hm c c' hn μ'
  have e0 := hε.nonneg
  have t0 : 0 ≤ M.thick m' j (n + 1) := by unfold Mode.thick; positivity
  have m0 : 0 ≤ μ' := add_nonneg (le_trans (by linarith) (le_max_left _ _)) t0
  set E' := beside (.random ν) E
  have bad := (ideal_le see hE (Q := n + 1 + 1) (ε := ε) (p := wrapped see g B) fun pk t P r hr => by
    rw [wrapped, serve_seq] at hr
    obtain ⟨a, -, hr⟩ := (mem_fixed_bind t).1 hr
    exact never see t P _ _ _ r hr).trans
    (bad_le nans (blank M see) Select.tuples ok hE hε (fun pk => wrapped_hash see (c' pk)) fun pk => wrapped_req see (hn pk))
  have y0 : 0 ≤ M.rare μ (n + 1) (work q' d' (2 * u + g + 3 : ℕ)) + M.fat ν E m := le_trans ENNReal.toReal_nonneg bad
  refine (real_le see ok hE B g).trans (add_le_add_left ?_ _)
  rw [Keyed.Root.two_root, show ((n : ℝ) + 2) = (n + 1 + 1 : ℕ) by push_cast; ring, ← Nat.cast_add]
  refine Keyed.Root.best_root (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) fun a b ha hb => ?_
  have ch (b pk) (W) : (probes M see).chance (unif _) E' b (player' M pk (wrapped see g B pk)) W =
      E'.Pr (W <$> (probes M see).game (unif _) b (player' M pk (wrapped see g B pk))) := by
    rw [Env.Pr, law_map_true, mean_ind]; rfl
  set w : ℝ := 1 + d * a + (n + 1 + 1 : ℕ) * b
  set k : ℝ := μ' * (h + g : ℕ) + 2 * (n + 1 + 1 : ℕ) * ε + 4 * (μ' * (r * q)) / a + 8 * ε * (r * q) / b
  have one (pk) : E'.Pr ((fun r => Won r.1) <$> (probes M see).game (unif _) true (player' M pk (wrapped see g B pk))) ≤ w * k + w *
      E'.Pr ((fun r => Won r.1 ∨ Keyed.Bad (unif _) (n + 1 + 1) ε r.1.2.1 r.1.2.2) <$>
        (probes M see).game (unif _) false (player' M pk (wrapped see g B pk))) := by
    have s := spoilt_le see ok hE h₁ h₂ hm (p := wrapped see g B) pk (wrapped_req see (hn pk))
    have := Keyed.Root.search_lin (unif _) (probes M see) E' _ (n + 1 + 1) η Won (tabled hE) e0
      (player_counted' (A := A) (pk := pk) (wrapped_perm see (g := g) (c pk))) (player_batches' (wrapped_req see (hn pk))) ha hb
    rw [← ch, ← ch, ← mul_add]
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    generalize (probes M see).chance _ _ false _ (fun r => (probes M see).Spoilt _ _ _ _) = z at s ⊢
    have : max (2 * ε) η + z ≤ μ' := add_le_add_right s _
    have a1 : (max (2 * ε) η + z) * (h + g : ℕ) ≤ μ' * (h + g : ℕ) := by gcongr
    have a2 : 4 * ((max (2 * ε) η + z) * (r * q)) / a ≤ 4 * (μ' * (r * q)) / a := by gcongr
    simp only [k]; linarith
  have avg : E'.Pr (all' see (wrapped see g B) true fun r => Won r.1) ≤ w * k + w *
      E'.Pr (all' see (wrapped see g B) false fun r => Won r.1 ∨ Keyed.Bad (unif _) (n + 1 + 1) ε r.1.2.1 r.1.2.2) := by
    have w0 : 0 ≤ w := by positivity
    have k0 : 0 ≤ k := by positivity
    have of {p p' : Prog (Z ⊕ G) (Two V RG) Prop} : E'.Pr p ≤ w * k + w * E'.Pr p' ↔ E'.law p True ≤ .ofReal w * E'.law p' True + .ofReal (w * k) := by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (E'.law p') True), ← ENNReal.ofReal_mul w0, ← ENNReal.ofReal_add
        (mul_nonneg w0 ENNReal.toReal_nonneg) (by positivity), add_comm, ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _)
        (add_nonneg (mul_nonneg w0 ENNReal.toReal_nonneg) (by positivity))]
      rfl
    rw [of, all', all', law_sample_true, law_sample_true, ← mean_mul, ← mean_add_const]
    exact mean_mono _ fun pk _ => of.1 (one pk)
  refine avg.trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [k]; linarith
end Vrf.Symmetric.Ideal.Predict

import Common.Hops.Witness.Attackers
import Vrf.Hash.Lottery.Proof.Shared
import Vrf.Hash.Lottery.Proof.Grind
import Vrf.Hash.Lottery.Witness.Claims
/-! # The witnesses hold -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum.Textbook Vrf.Hash.Bias Function Terms
open scoped ENNReal
theorem first_slot (T : Terms) {out a β} (h : T.gap (out (T.input a β false ⟨0, 0⟩)) = 0) : T.candidate (M := Id) out a β 0 ≠ none := by
  refine Option.ne_none_iff_exists'.2 ⟨⟨0, 0, out (T.input a β true ⟨0, 0⟩)⟩, T.candidate_iff.2 ⟨rfl, rfl, ⟨0, 0⟩, ?_, rfl, ?_⟩⟩
  · rw [Nat.zero_div, start, Nat.zero_mul]; exact .refl
  · rw [show T.skipOf out a β ⟨0, 0⟩ = 0 from h]; exact T.lands_eq.2 ⟨T.lt_ends _, rfl⟩
theorem gap_zero (T : Terms) : T.cap.real - 1 / 2 ^ 256 ≤ pr (unif Node) (T.gap · = 0) := by
  have a := pr_split (unif Node) (fun _ => True) (T.gap · = 0)
  simp only [true_and, Lottery.pr_true] at a
  have b := (pr_mono (unif Node) (E := (¬ T.gap · = 0)) fun y h => T.gap_ge one_pos (Nat.pos_of_ne_zero h)).trans
    (pr_val_real (T.q_pow 1).1 (T.q_pow 1).2).2
  rw [pow_one, Terms.q] at b; linarith
theorem accepts : Accepts := fun X T e a β => by
  intro N t
  let p (seed : Node) : Program X Node Prop := do
    (· ≠ none) <$> T.claim (oracle e) seed (← ChainTree.key (oracle e) T.shape seed) (a seed) β t T.cap
  have f (H seed) : fixed H (p seed) = .pure (T.candidate (M := Id) (T.honest (H ∘ e) seed) (a seed) β 0 ≠ none) := by
    simp only [p, fixed_seq, fixed_key, fixed_map, fixed_claim, PMF.pure_bind, PMF.pure_map, T.claim_cap]; rfl
  have v : .ofReal (pr (unif Node) (T.gap · = 0)) ≤ mean (random (sample (unif Node) >>= p)) fun a => ind (id a) := by
    rw [random_factor e (F := fun g => (unif Node).map fun seed => T.candidate (M := Id) (T.honest g seed) (a seed) β 0 ≠ none) fun H => by
      rw [fixed_seq, fixed_sample]; exact congrArg _ (funext (f H))]
    simp only [Common.mean_map, id]
    rw [mean_comm]
    refine le_mean _ fun seed _ => le_trans ?_ (@mean_honest T (_) seed fun G => ind (T.candidate (M := Id) G (a seed) β 0 ≠ none)).ge
    refine le_trans (le_of_eq ?_) (mean_ind_mono _ fun G _ => first_slot T)
    rw [ofReal_pr, ← mean_unif_congr (Equiv.funUnique Unit Node)]
    exact (mean_comp (s := fun _ : Unit => T.input (a seed) β false ⟨0, 0⟩) (fun _ _ _ => rfl) fun u => ind (T.gap (u default) = 0)).symm
  have := v.trans <| T.clash_rare e (p := p) (φ := fun a => ind (id a)) (φ' := fun a : Prop => ind (id a)) (fun _ => ind_le_one _)
    (ψ := fun seed => do
      let pk ← ChainTree.key (oracle e) T.shape seed
      match ← T.claim (oracle e) seed pk (a seed) β t T.cap with
      | some (y, π) => (· = some y) <$> T.verify (oracle e) pk (a seed) β t T.cap π
      | none => pure False) fun H seed no => by
    simp only [p, fixed_seq, fixed_map, T.fixed_key, T.fixed_claim, PMF.pure_bind, PMF.pure_map, Common.mean_pure]
    split
    · next y π c => rw [fixed_map, T.fixed_verify, ((correct T (H ∘ e) seed).resolve_left no) (a seed) β t _ y π c]; simp [ind_le_one]
    · next c => rw [c]; simp
  have := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by positivity) this
  rw [ENNReal.toReal_ofReal (pr_pos ..), ← pr_mean, show (T.audits : ℝ) = N by simp [audits, N]] at this
  exact sub_le_iff_le_add.2 ((gap_zero T).trans this)
theorem gap_top : S.gap (fun _ => 255) = 0 := by rw [gap_one]; decide +kernel
theorem constant : Constant := by
  unfold Constant
  intro g T z
  have ad : T.allows half ∧ T.admits half z := by decide +kernel
  have c (out : T.In → Node) (h : ∀ x, out x = z) (n : Fin 2) : T.candidate (M := Id) out z (fun _ => z) n = some ⟨n, n, z⟩ := by
    have k (s) : T.skipOf out z (fun _ => z) s = 0 := by rw [skipOf, h]; exact gap_top
    refine T.candidate_iff.2 ⟨rfl, (h _).symm, ⟨n, n⟩, ?_, rfl, by rw [k]; exact T.lands_eq.2 ⟨T.lt_ends _, rfl⟩⟩
    rw [show n.val / T.window = 0 from Nat.div_eq_of_lt n.2, start, Nat.zero_mul]
    fin_cases n
    · exact .refl
    · have := Reach.step (T := T) (skip := T.skipOf out z fun _ => z) (s := ⟨0, 0⟩) .refl
      rwa [k, show T.next ⟨0, 0⟩ 0 = ⟨1, 1⟩ by simp [T, next, lands, small]] at this
  have top (w x i) : top g (T.position w 0).1 [] ((hop g)^[(T.position w 0).2 + 1 + i] x) = z := by
    rw [Nat.add_right_comm, Function.iterate_succ_apply']; rfl
  refine ⟨fun x => (T.verify_iff g).2 ⟨ad.1, rfl, ad.2, 0, ⟨two_pos, top .., nofun⟩, c _ (fun _ => rfl) 0⟩,
    _, (T.claim_iff g).2 ⟨ad.1, ad.2, 1, c _ (fun _ => rfl) 1, rfl⟩, Option.eq_none_iff_forall_ne_some.2 fun y h => ?_⟩
  obtain ⟨-, -, -, n, o, k⟩ := (T.verify_iff g).1 h
  cases (c _ (fun _ => rfl) 1).symm.trans k
  exact o.2.2 0 one_pos (top ..)
theorem refuses : Refuses := fun X e => by
  refine ⟨fun T β => ?_, ?_⟩
  · intro N V V' h
    refine (accepts X T e id β).trans (pr_le_of (random_le fun H => ?_))
    simp only [fixed_seq, fixed_sample, T.fixed_key, T.fixed_claim, PMF.pure_bind, Common.mean_bind, pure_bind, id]
    refine mean_mono _ fun seed _ => ?_
    split
    · next y π c =>
      erw [c]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp only [V, fixed_map, fixed_seq, T.fixed_key, T.fixed_verify, PMF.pure_bind, if_true,
        show ∀ v : Option Node, fixed H (pure v : Program X Node _) = .pure v from fun _ => rfl, PMF.pure_map, Common.mean_pure]
      · exact ind_mono fun _ => nofun
      · refine ind_mono fun k => ?_
        rw [k]; exact fun k => zero_ne (left_eq_add.1 (Option.some.inj k).symm).symm
      · exact ind_mono fun _ => nofun
    · next c => erw [c]
  · intro z
    have pos {α : Type} [Fintype α] [Nonempty α] (a : α) {φ : α → ℝ≥0∞} (h : φ a ≠ 0) : mean (unif α) φ ≠ 0 := fun k =>
      mul_ne_zero (by rw [unif_apply]; simp) h (ENNReal.tsum_eq_zero.1 k a)
    let F (g : Fn) (seed : Node) : Prop := let pk := ChainTree.key (M := Id) g S.shape seed
      ∃ y π, S.claim (M := Id) g seed pk z (fun _ => z) (1 : Fin 2) half = some (y, π) ∧
        S.verify (M := Id) g pk z (fun _ => z) (1 : Fin 2) half π ≠ some y
    rw [errs, errsWith, pr_mean, random_factor e (F := fun g => (unif Node).map (F g)) fun H => ?_]
    · refine ENNReal.toReal_pos (@pos _ (_) (_) (fun _ => z) _ ?_) (mean_ne_top _ fun _ => mean_ind_le_one _ _)
      obtain ⟨π, a, b⟩ := constant.2
      rw [Common.mean_map]
      exact pos z (by rw [id, ind_pos (show F _ z from ⟨z, π, a, b.trans_ne nofun⟩)]; exact one_ne_zero)
    · simp only [fixed_seq, fixed_sample, fixed_key, PMF.pure_bind, pure_bind]
      refine congrArg _ (funext fun seed => ?_)
      erw [fixed_claim, PMF.pure_bind]
      split
      · next y π c =>
        erw [fixed_map, fixed_verify, PMF.pure_map]
        exact congrArg PMF.pure (propext ⟨fun k => ⟨y, π, c, k⟩, fun ⟨_, _, a, k⟩ => by cases c.symm.trans a; exact k⟩)
      · next c => exact congrArg PMF.pure (eq_false fun ⟨_, _, a, _⟩ => by cases c.symm.trans a).symm
theorem forks : Forks := by
  refine ⟨.inl ⟨((), 5), 0, 1, by simp, by simp, fun h => absurd (congrFun h 0) (by decide)⟩, .inr ⟨0, by decide +kernel⟩, ?_⟩
  rintro (⟨t, y, y', a, b, c⟩ | ⟨w, h⟩)
  · simp only [List.mem_map, Prod.mk.injEq] at a b
    obtain ⟨_, -, -, rfl⟩ := a; obtain ⟨_, -, -, rfl⟩ := b; exact c rfl
  · have := h.trans_le ((Finset.card_filter_le ..).trans (List.toFinset_card_le _))
    simp [eightChains, row] at this
theorem late_map {X K B Show Show' : Type} (β : K → PMF B) (last : K × B → Show' → Program X Node Prop) (f : Show → Show')
    (A : Owner X Node K B Show) : late β last (f <$> A) = late β (fun k σ => last k (f σ)) A := by
  rw [late, late, serve_map, bind_map_left]
theorem shows : Shows := fun X e => by
  intro T A
  unfold Terms.steers steersWith Bias.steers
  rw [late_map, late_map]
  constructor
  · have := (abs_le.1 (fair X e).2).1
    refine le_trans (b := steersWith twoBeacons slotOne (checkWith e plain) A) (by linarith) ?_
    unfold steersWith Bias.steers
    refine late_le _ _ fun f σ g => ?_
    rw [checkWith, fixed_map, fixed_map, fixed_map, fixed_accepted, fixed_verify, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    refine le_of_eq (congrArg (fun l => mean (PMF.pure (Holds _ l)) _) ?_)
    have k (v : Option Node) : (v.map (((0 : Fin 1), 1), ·)).toList = (List.ofFn fun _ : Fin 1 => v.map ((0, 1), ·)).reduceOption := by
      cases v <;> rfl
    exact k _
  · refine le_antisymm ((late_le (last' := fun _ _ => pure False) _ _ fun f σ g => ?_).trans ?_) (pr_pos ..)
    · simp only [fixed_map, fixed_accepted, PMF.pure_map, Common.mean_pure]
      exact (ind_neg fun ⟨_, ⟨_, y, k⟩, a⟩ => by simp [k, acceptedI] at a).le.trans zero_le
    · refine (pr_le_iff le_rfl).2 ((random_le (p' := pure ()) (φ' := fun _ => 0) fun g => ?_).trans (by simp))
      simp only [fixed_seq, Common.mean_bind, Common.mean_const]
      refine mean_le _ fun r _ => ?_
      rcases r with ⟨_, _ | _⟩ <;> simp [fixed, Prog.pure_eq]
theorem second : Second := fun X e => by
  intro T χ W A
  have inj (pk : Node) : Injective ![((0 : Node), (1 : Node)), (pk, 0)] := pair_of fun h => zero_ne (congrArg Prod.snd h).symm
  constructor
  · unfold Terms.steers steersWith Bias.steers
    erw [late_map]
    refine steers_paired e _ fun H pk β π => ?_
    erw [fixed_map, T.fixed_accepted, PMF.pure_map]
    have k (f : Entry 2 Unit × Beacons) (i : Injective f.1.1) (v : Option Node) :
        Holds (fun l => Injective f.1.1 ∧ W f l) [v.map ((1, 1), ·)].reduceOption ↔ v ≠ none := by
      cases v with
      | none => exact ⟨fun ⟨_, ⟨_, y, k⟩, a⟩ => by simp [k] at a, fun k => (k rfl).elim⟩
      | some y => exact ⟨fun _ => nofun, fun _ => ⟨_, ⟨i, y, rfl⟩, List.Subset.refl _⟩⟩
    exact congrArg _ (propext (k _ (inj pk) _))
  · rw [Terms.allowed, late_map]
    refine (allowed_paired e _ W (fun _ b => ∃ y n, ⟨1, n, y⟩ ∈ b) fun pk β L => ?_).trans ?_
    · exact ⟨fun ⟨_, _, ⟨y, k⟩, a⟩ => ⟨y, a ((1, 1), y) (by simp [k])⟩, fun ⟨y, a⟩ => ⟨inj pk, _, ⟨y, rfl⟩, by simp [a]⟩⟩
    · simp only [ideal_half, Common.mean_const]; norm_num
theorem reaches : Reaches := by
  have a : oneChain.gap (fun _ => 255) = 0 := by decide +kernel
  have b : oneChain.gap 0 ≠ 0 := by decide +kernel
  exact ⟨rfl, by decide, by decide, fun _ _ => ⟨⟨_, a⟩, _, b⟩, a,
    grinds oneChain (·.2.beacon) 0 (fun _ _ => 255) 8191 23 rfl (by decide) (by decide) (fun _ _ => ⟨⟨_, a⟩, _, b⟩) a⟩
theorem uniform : Uniform := fun T j h b => by
  rw [pr_map, ← card_node, ← pr_coord ⟨j, h⟩ b]
  exact pr_mono _ fun v k => by simpa [h, eq_comm] using k
theorem not_within {N P x : ℝ} (u v : ℝ) (hN : N ≤ 100) (h0 : 0 ≤ N) (hP : u ^ 2 ≤ P) (hx : x ≤ v ^ 2) (hv : 0 ≤ v)
    (h : v + 3 / 100 < u) (h' : v ^ 2 + 1 / 100 < u ^ 2) (b) : ¬ Bias.Within N (3 / 2 ^ 256) (1 / 2 ^ 256) b P x := by
  have n2 : N ^ 2 ≤ 100 ^ 2 := by gcongr
  have n3 : N ^ 3 ≤ 100 ^ 3 := by gcongr
  cases b <;> simp only [Bias.Within, if_true, Bool.false_eq_true, if_false, not_le]
  · linarith
  · have a : √x ≤ v := Real.sqrt_le_iff.2 ⟨hv, hx⟩
    have b : √(10 * N ^ 3 * (3 / 2 ^ 256)) ≤ 1 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have c : √(N * (1 / 2 ^ 256)) ≤ 1 / 100 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have d : u ≤ √P := Real.le_sqrt_of_sq_le hP
    linarith
theorem bothHalves : BothHalves := fun X e => by
  have l := loseBias X e
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · have key (var E h) (k : Steered e var E h) (hE : E ≤ 2) : ∃ A : Quantum.Attacker Unit _ _ _, A.Caps Sum.isLeft 1 0 0 64 ∧
        A.shadow () = chooser e var ∧ ∀ b, ¬ Bias.Within (64 + (small E half h).checks + 1) (3 / 2 ^ 256) (1 / 2 ^ 256) b
          (steersWith twoBeacons slotOne (checkWith e var) (A.shadow ()))
          ((small E half h).allowed twoBeacons slotOne (A.shadow ()) + (small E half h).slots * (small E half h).slip) := by
      obtain ⟨A, a, b⟩ := Hop.Witness.embeds _ _ _ _ _ (fun _ : Unit => chooser e var) 64 fun _ => k.1
      refine ⟨A, a, by rw [b], fun q => ?_⟩
      have k := k.2
      rw [b]; rw [allowed_half] at k ⊢
      have : (E : ℝ) ≤ 2 := by exact_mod_cast hE
      refine not_within (3 / 4) (71 / 100) (by simp [checks, small, shape, per]; norm_num) (by positivity) (by linarith) ?_
        (by norm_num) (by norm_num) (by norm_num) q
      calc _ = 1 / 2 + 2 * (4 * E * (E + 1) / 2 ^ 256 : ℝ) := by simp [small, slip]
        _ ≤ 1 / 2 + 2 * (4 * 2 * (2 + 1) / 2 ^ 256) := by gcongr
        _ ≤ _ := by norm_num
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [key _ _ _ l.1 one_le_two, key _ _ _ l.2.1 le_rfl, key _ _ _ l.2.2 le_rfl]
  · obtain ⟨A, a, b⟩ := Hop.Witness.embeds _ _ _ _ _ (fun _ : Unit => twins e 1) 64 fun _ => calls_paired e _
    refine ⟨A, a, by rw [b], fun q => ?_⟩
    have := unnamed e; have := small_margin
    rw [b, allowed_twins]
    exact not_within (2 / 3) (51 / 100) (by simp [checks, small, shape, per]; norm_num) (by positivity) (by linarith)
      (by simp only [small, slip]; norm_num) (by norm_num) (by norm_num) (by norm_num) q
  · obtain ⟨A, a, b⟩ := Hop.Witness.embeds _ _ _ _ _ (fun _ : Unit => forker e) 16 fun _ => (loseUnique X e).1
    refine ⟨A, a, by rw [b], ?_⟩
    rw [b]; refine lt_of_lt_of_le ?_ (loseUnique X e).2
    rw [show (small 2 half).checks = 12 by decide]; norm_num
theorem sizes : Sizes := ⟨by norm_num, by norm_num⟩
theorem lives : Lives := ⟨⟨half⟩, ⟨oneBeacon⟩, ⟨⟨0, 0⟩⟩, ⟨⟨0, 0, 0⟩⟩, ⟨⟨0, true, 0, 0⟩⟩, ⟨⟨bytes, encoded⟩⟩,
  fun T => ⟨⟨⟨0, T.size.1⟩, half, 0, []⟩, ⟨T.position 0 0⟩⟩⟩
theorem witnesses : Accepts ∧ Refuses ∧ Constant ∧ Forks ∧ Shows ∧ Second ∧ Reaches ∧ Uniform ∧ BothHalves ∧ Sizes ∧ Lives :=
  ⟨accepts, refuses, constant, forks, shows, second, reaches, uniform, bothHalves, sizes, lives⟩
end Vrf.Hash.Lottery.Witness

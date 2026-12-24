import Vrf.Symmetric.ManyPredict.Proof.Thick
/-! # The bound on prediction for many owners -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Ideal.Many.Predict
open Quantum (Tabled)
open Classical Common Qrom Function Vole Fintype
open Vrf.Core hiding Played
open Ideal.Predict (No nans Meets near_le fs few_le)
open scoped ENNReal
variable {Z G K A Pk : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m : ℕ} [Fintype A] [Nonempty A] {Seen : Pk → Type}
  (see : Option (Sec M m × A) → (p : Pk) → Seen p) (e : M.R ≃ M.X) {ν : (z : Z) → PMF (V z)} {E : Env G RG}

abbrev Out (M : Mode V RG K) (m : ℕ) (A : Type) (Seen : Pk → Type) :=
  ((Prop × State M m Seen) × Start M m) × (Sec M m × A) × Keyed.Log (One M) (Sec M m × A)
def Won (r : Out M m A Seen) : Prop := r.1.1.1 ∨ Twice r.1.1.2.1
def all' (p : Pks M m → Low M m Seen Prop) (b : Bool) (W : Out M m A Seen × (Unit → Equiv.Perm M.X) → Prop) : Prog (Z ⊕ G) (Two V RG) Prop :=
  W <$> (probes see).game (unif _) b (player' e p)
variable (ok : M.Ok ν) (two : 1 < card M.Key)
include ok two
theorem real_le [Fintype M.In] (hE : Whole E) (B : (owners see).Player (List (Entry M m × M.X))) (n : ℕ) :
    (owners see).chance (M.world ν E) ((owners see).predicts n) B ≤
      (beside (.random ν) E).Pr (all' see e (wrapped see n B) true fun r => Won r.1) + m * card M.In / card M.X := by
  rw [System.chance, Env.Pr, Mode.world, idealPerm, law_table]
  refine (Proof.pr_le_sum (tabled hE) _ (fun o : Option (Entry M m) => o.elim (all' see e (wrapped see n B) true fun r => Won r.1) fun x => Ideal.Predict.Near x.2)
    fun g => ?_).trans ?_
  swap
  · rw [Fintype.sum_option]
    exact add_le_add_right ((Finset.sum_le_sum fun x _ => near_le ok x.2).trans_eq (by simp [div_eq_mul_inv])) _
  let c (s : M.S) := val g (M.hash (M.seedAt s))
  let str (P : Equiv.Perm M.X) (y : M.S × M.Key) := (Equiv.ofBijective _ (ok.onto g y.1 y.2)).symm (P (c y.1 + M.inn y.2))
  let pk (P : Equiv.Perm M.X) (s : Fin m → M.S) (k : Sec M m) : Pks M m := fun i => (s i, str P (s i, k i))
  have key (P) : fixed (join g (both P)) M.keyed.keygen = (unif (M.S × M.Key)).map fun y => ((y.1, str P y), y.2) := by
    have c (s k) : fixed (join g (both P)) (M.commit s k) = .pure (str P (s, k)) :=
      (congrArg (fixed · _) (funext fun c => by cases c <;> rfl)).trans
        (ok.commits g P s k _ ((Equiv.ofBijective _ (ok.onto g s k)).apply_symm_apply _))
    ext y
    simp only [← mean_ind_eq, mean_fixed_sample, mean_fixed_map, c, mean_pure, mean_map, mean_unif_prod]
  have nr (x : Entry M m) : fixed g (Ideal.Predict.Near x.2) True = mean (unif (Fin m → M.S)) fun s => mean (unif (Sec M m)) fun k => mean (unif A) fun _ =>
      mean (unif _) fun P => ind (hx (pk := pk P s k) g x = c (s x.1)) := by
    let φ (s : M.S) (r : M.R) := ind (M.block _ (g (.inl (M.inputAt (s, r) x.2))) = c s)
    rw [← mean_ind_true, Ideal.Predict.Near, mean_fixed_sample, mean_unif_prod]
    refine .trans (mean_congr _ fun s _ => mean_congr _ fun r _ => mean_pure ..) (.trans ?_ (mean_congr _ fun s _ =>
      (mean_coord x.1 fun k => mean (unif A) fun _ => mean (unif _) fun P => φ (s x.1) (str P (s x.1, k))).symm))
    rw [mean_coord x.1 fun s => mean (unif M.Key) fun k => mean (unif A) fun _ => mean (unif _) fun P => φ s (str P (s, k))]
    refine mean_congr _ fun s _ => (mean_const (unif M.Key) _).symm.trans (mean_congr _ fun k _ => ?_)
    rw [mean_const, ← mean_target M (ok.onto g s k) (c s + M.inn k) fun r _ => φ s r]
    simp only [mean_const]; rfl
  have won : fixed g (all' see e (wrapped see n B) true fun r => Won r.1) True = mean (unif (Fin m → M.S)) fun s => mean (unif (Sec M m)) fun k =>
      mean (unif A) fun a => mean (unif _) fun P => mean (fixed g ((wrapped see n B (pk P s k)).serve
        (mid see (pk P s k) (fun i => c (s i)) P true (k, a)) ([], []))) fun r => ind (r.1 ∨ Twice r.2.1) := by
    simp only [← mean_ind_true, all', game_eq' see e _ ok.inn two, mean_fixed_sample, mean_fixed_map, if_true, pure_bind, _root_.map_bind, fixed_pre ok,
      Functor.map_map, mean_unif_prod, Won]
    refine .trans (mean_congr _ fun k _ => (mean_congr _ fun a _ => mean_comm ..).trans (mean_comm ..)) ((mean_comm ..).trans ?_)
    refine mean_congr _ fun s _ => mean_congr _ fun k _ => mean_congr _ fun a _ => ?_
    rw [← mean_unif_congr (Equiv.funUnique Unit (Equiv.Perm M.X))]
    refine mean_congr _ fun P _ => ?_
    have : named e s (fun i => twist e ((seen g s).2 i) (k i) (P () ((seen g s).1 i + M.inn (k i)))) = pk (P ()) s k := funext fun i => by
      rw [named, twist_eq e (T := (seen g s).2 i) (ok.onto g (s i) (k i))]; exact congrArg _ (e.symm_apply_apply _)
    rw [this]; rfl
  simp only [Fintype.sum_option, Option.elim, nr, won, ← mean_sum, ← mean_add]
  simp only [← mean_ind_true, mean_fixed_sample, fixed_drop, System.game, Quantum.Code.run, LawfulMonad.bind_assoc, bind_map_left, pure_bind]
  simp only [mean_fixed _ (each ..), Math.fixed_each, key, each_map, mean_map, ← unif_pi, mean_pairs, mean_fixed_sample]
  rw [mean_comm]
  refine mean_mono _ fun s _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun k _ => ?_
  rw [mean_comm]
  refine mean_mono _ fun a _ => mean_mono _ fun P _ => ?_
  by_cases far : ∀ x, hx (pk := pk P s k) g x ≠ c (s x.1)
  · exact le_add_right (coupled see far _ [] [] ([], []) ⟨nofun, nofun, by simp, by simp⟩)
  · obtain ⟨x, h⟩ := not_forall.1 far
    exact le_add_left ((mean_le _ fun _ _ => ind_le_one _).trans ((ind_pos (not_not.1 h)).ge.trans
      (Finset.single_le_sum (f := fun x => ind (hx (pk := pk P s k) g x = c (s x.1))) (fun _ _ => zero_le) (Finset.mem_univ x))))
variable {p : Pks M m → Low M m Seen Prop}
theorem fixed_ideal (g) (W) : fixed g (all' see e p false W) True = mean (unif _) fun pk => mean (unif _) fun k => mean (unif _) fun P =>
    mean (fixed g ((p pk).serve (below nans (blank see) pk P none) ([], []))) fun r => let y := seen g fun i => (pk i).1
      mean (unif A) fun a => ind (W (((r, fun i => (pk i).1, y, fun i => e (pk i).2), (k, a),
        widen (firsts e y (fun i => e (pk i).2) ++ r.2.1.map logged)), fun _ => P)) := by
  simp only [← mean_ind_true, all', game_eq' see e _ ok.inn two, mean_fixed_sample, mean_fixed_map, Bool.false_eq_true, if_false, _root_.map_bind,
    fixed_pre ok, Functor.map_map, mean_unif_prod, mid_false, mean_pairs]
  refine .trans (mean_congr _ fun k _ => (mean_congr _ fun a _ => mean_comm ..).trans (mean_comm ..)) ((mean_comm ..).trans ?_)
  refine mean_congr _ fun s _ => ?_
  rw [mean_comm (unif (Fin m → M.R))]
  refine mean_congr _ fun k _ => .trans (mean_congr _ fun a _ => mean_comm ..) ((mean_comm ..).trans ?_)
  rw [← mean_unif_congr (Equiv.piCongrRight fun _ : Fin m => e)]
  refine mean_congr _ fun r _ => (mean_comm ..).trans ?_
  rw [← mean_unif_congr (Equiv.funUnique Unit (Equiv.Perm M.X))]
  refine mean_congr _ fun P _ => (mean_comm ..).trans ?_
  have : named e s (Equiv.piCongrRight (fun _ => e) r) = fun i => (s i, r i) := funext fun i => by simp [named]
  rw [this]; rfl
theorem ideal_le (hE : Whole E) {Q ε} (lose : ∀ pk g P, ∀ r ∈ (fixed g ((p pk).serve (below nans (blank see) pk P none) ([], []))).support, ¬ r.1) :
    (beside (.random ν) E).Pr (all' see e p false fun r => Won r.1 ∨ Keyed.Bad (unif _) Q ε r.1.2.1 r.1.2.2) ≤
      (beside (.random ν) E).Pr (whole nans (blank see) e p false fun r => Keyed.Bad (unif _) Q ε r.2.1 r.2.2) := by
  refine Proof.pr_le (tabled hE) fun g => ?_
  rw [fixed_ideal see e ok two, fixed_whole _ _ _ _ ok, fixed_keyless _ _ ok]
  refine mean_mono _ fun pk _ => mean_mono _ fun k _ => mean_mono _ fun P _ => mean_mono _ fun r hr => mean_le _ fun a _ => ind_mono ?_
  rintro ((h | h) | h)
  · exact (lose _ _ _ r hr h).elim
  · refine .inr (.inr (.inr fun nd => h ?_))
    rw [List.map_append, List.nodup_append, List.map_map] at nd
    exact .of_map (fun y : Fin m × M.X => (⟨(), y.2 + M.inn (k y.1)⟩ : Sigma (One M))) (by rw [List.map_map]; exact nd.2.1)
  · exact bad_widen (s := (k, a)) h
omit ok two in
theorem kept (g pk P) {n} {q : Low M m Seen Prop} (hq : Law.Calls (req (M := pool M m)) q n) (s : State M m Seen) (nd : (s.1.map (·.1)).Nodup) :
    ∀ r ∈ (fixed g (q.serve (below nans (blank see) pk P none) s)).support, r.2.1.length ≤ s.1.length + n ∧ (r.2.1.map (·.1)).Nodup := by
  induction q generalizing s n with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨Nat.le_add_right .., nd⟩
  | draw d f ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hq b hb) s nd r hr
  | ask x f ih =>
    have more {a b : ℕ} {r : Prop × State M m Seen} {Y : Prop} (h : r.2.1.length ≤ a + (n - b) ∧ Y) (u : a + (n - b) ≤ s.1.length + n) :
      r.2.1.length ≤ s.1.length + n ∧ Y := ⟨h.1.trans u, h.2⟩
    rcases x with (z | x) | x | a | x
    iterate 2 exact fun r hr => more (ih _ (hq.2 _) s nd r hr) (by omega)
    · simp only [Prog.serve, below, owner]
      split
      · exact fun r hr => more (ih _ (hq.2 _) (s.1, _ :: s.2) nd r hr) (by dsimp only; omega)
      · next he =>
        intro r hr
        obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        refine more (ih _ (hq.2 _) (s.1 ++ [(x, _, _)], _) (by simpa [List.nodup_append, nd] using he) r hr) ?_
        have := hq.1
        simp only [List.length_append, List.length_singleton, req, Bool.toNat_true] at this ⊢; omega
    · exact a.elim
    · exact fun r hr => more (ih _ (hq.2 _) s nd r hr) (by omega)
def Loose (T j : ℕ) (P : Equiv.Perm M.X) (t : Fin m → M.Key → M.X) (l : Cache M m) : Prop :=
  ¬ Thin T P (aims t) ∨ ∃ h, j < l.countP (Meets (M := pool M m) P h ·)
variable [∀ z, Fintype (V z)]
def odd (r μ f : ℕ) : Fin 2 ⊕ Fin m → Pks M m → Sec M m → (Prop × State M m Seen) × Pre M m → Prop := Sum.elim
  ![fun pk _ _ => Seeds pk r, fun pk _ x => Has (Crowd M (μ + 1)) (points pk x.2.1 x.1.2.1)] fun i pk _ x => Fat M f (x.2.2 i (pk i).2)
def rest (p : Pks M m → Low M m Seen Prop) (T j : ℕ) : Prog (Z ⊕ G) (Two V RG) Prop :=
  all' see e p false fun x => Loose T j (x.2 ()) (fun i => x.1.1.2.2.1.2 i (e.symm (x.1.1.2.2.2 i))) x.1.1.1.2.1
theorem spoilt_split (ap : M.Apart) {η : ℝ} {T j n r μ f : ℕ} (h₁ : ∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ η)
    (h₂ : M.checkShare m n T j r μ f ≤ η) (hn : ∀ pk, Law.Calls (req (M := pool M m)) (p pk) n) (g) :
    fixed g (all' see e p false fun r => (probes see).Spoilt (unif _) η r.2 r.1.2.2) True ≤
      ∑ o : Option _, fixed g (o.elim (rest see e p T j) fun i => keyless nans (blank see) p (odd r μ f i)) True := by
  simp only [Fintype.sum_option, Option.elim, rest, fixed_ideal see e ok two, fixed_keyless _ _ ok, ← mean_sum, ← mean_add, Equiv.symm_apply_apply]
  refine mean_mono _ fun pk _ => mean_mono _ fun k _ => mean_mono _ fun P _ => mean_mono _ fun x hx => ?_
  have u := kept see g pk P (hn pk) ([], []) (by simp) x hx
  rw [mean_const, mean_const]
  refine (ind_mono fun s => ?_).trans ((ind_or_le ..).trans (add_le_add le_rfl (ind_exists_mem_le _ _)))
  rcases spoilt ok ap e h₁ h₂ g pk (by simpa using u.1) u.2 s with w | w | w | w | ⟨i, w⟩
  exacts [.inl (.inl w), .inl (.inr w), .inr ⟨.inl 0, by simp, w⟩, .inr ⟨.inl 1, by simp, w⟩, .inr ⟨.inr i, by simp, w⟩]
theorem rest_le (hE : Whole E) {T j n : ℕ} (hT : T < card M.X) (hn : ∀ pk, Law.Calls (req (M := pool M m)) (p pk) n) :
    (beside (.random ν) E).Pr (rest see e p T j) ≤ card M.X * (card M.X + m) * card M.Key ^ (2 * (T + 1)) / (card M.X).descFactorial (T + 1) +
      card M.X * n.choose (j + 1) * (card M.Key / card M.X) ^ (j + 1) := by
  have X : (0 : ℝ) < card M.X := by exact_mod_cast card_pos
  have D : (0 : ℝ) < (card M.X).descFactorial (T + 1) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 (Nat.succ_le_of_lt hT)))
  refine one_le (tabled hE) (by positivity) fun g => ?_
  rw [rest, fixed_ideal see e ok two]
  refine mean_le _ fun pk _ => mean_le _ fun _ _ => ?_
  let t (i : Fin m) := (seen g fun i => (pk i).1).2 i (e.symm (e (pk i).2))
  have u (P) : mean (fixed g ((p pk).serve (below nans (blank see) pk P none) ([], []))) (fun r => mean (unif A) fun _ => ind (Loose T j P t r.2.1)) ≤
      ind (¬ Thin T P (aims t)) + card M.X * (n.choose (j + 1) * (card M.Key / card M.X) ^ (j + 1)) := by
    simp only [mean_const]
    refine (mean_ind_or_le _ _ _).trans (add_le_add (mean_const ..).le ?_)
    rw [below_none]; exact few_le (M := pool M m) g (pts pk) P (hn pk)
  refine (mean_mono _ fun P _ => u P).trans ?_
  rw [mean_add_const]
  refine (add_le_add_left (thin_le ok.inn (aims t)) _).trans (le_of_eq ?_)
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_natCast,
    card_sum, card_fin, Nat.cast_add]
  simp only [div_eq_mul_inv]; ring
theorem spoilt_le (ap : M.Apart) (hE : Whole E) {η : ℝ} {T j n r μ f q d h : ℕ} (h₁ : ∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ η)
    (h₂ : M.checkShare m n T j r μ f ≤ η) (hT : T < card M.X) (c : ∀ pk, Counted (mark (M := pool M m)) (onH (M := pool M m)) 1 q d h (p pk))
    (hn : ∀ pk, Law.Calls (req (M := pool M m)) (p pk) n) :
    (beside (.random ν) E).Pr (all' see e p false fun r => (probes see).Spoilt (unif _) η r.2 r.1.2.2) ≤
      M.thickAny m n T j r μ (work q d (h + m + 1 : ℕ)) + m * M.fat ν E f := by
  set E' := beside (.random ν) E
  have tab : Tabled E' fun _ => true := tabled hE
  let ev := odd (M := M) (m := m) (Seen := Seen) r μ f
  have a := Proof.pr_le_sum tab _ _ (spoilt_split see e ok two ap h₁ h₂ hn)
  have a₀ := rest_le see e ok two hE (j := j) hT hn
  have a₁ : E'.Pr (keyless nans (blank see) p (ev (.inl 0))) ≤ m.choose (r + 1) / card M.S ^ r := one_le tab (by positivity) fun g => by
    rw [fixed_keyless _ _ ok]
    simp only [ev, odd, Sum.elim_inl, Matrix.cons_val, mean_const]
    refine (pile_le _ r (p := (card M.S : ℝ≥0∞)⁻¹) fun _ b => by simp only [mean_unif_prod, mean_const, mean_ind_eq, unif_apply, le_refl]).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by have := card_pos (α := M.S); positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, pow_succ', mul_assoc, ← mul_assoc (card M.S : ℝ≥0∞), ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
      div_eq_mul_inv, ENNReal.inv_pow]
  have W : 0 ≤ work q d (h + m + 1 : ℕ) := sq_nonneg _
  have a₂ : E'.Pr (keyless nans (blank see) p (ev (.inl 1))) ≤ work q d (h + m + 1 : ℕ) ^ (μ + 1) * (card M.Key / card M.X) ^ μ :=
    E'.pr_le_ofReal (by positivity) ((law_sample_true ..).le.trans (mean_le _ fun pk _ => (law_sample_true ..).le.trans (mean_le _ fun _ _ =>
      (has_of Select.tuples hE (idle_counted nans (blank see) ok pk (c pk)) (fun x => points pk x.2.1 x.1.2.1) (M.seedAt (Classical.arbitrary _)) (fun x y hy => by
        obtain ⟨⟨i | i, _⟩, -, rfl⟩ := List.mem_map.1 hy
        exacts [ok.seeds _, ok.hashes _ _]) (idle_reads nans (blank see) pk) _ (crowd_mass (M := M) μ)).trans (by rw [add_comm m h]))))
  have a₃ (i) : E'.Pr (keyless nans (blank see) p (ev (.inr i))) = M.fat ν E f := Proof.pr_eq tab fun g => by
    rw [fixed_keyless _ _ ok, ← mean_ind_true, LawfulMonad.bind_assoc, mean_fixed_sample]
    simp only [ev, odd, Sum.elim_inr, mean_const, fixed_bind_val g (ok.plain _).1]
    exact (mean_coord i fun y => ind (Fat M f (val g (M.target y)))).trans (congrArg _ (funext fun _ => (mean_pure _ _).symm))
  simp only [Fintype.sum_option, Option.elim, sum_sum_type, Fin.sum_univ_two, show ∀ i, E'.Pr (keyless nans (blank see) p (odd r μ f (.inr i))) = _ from a₃, Finset.sum_const, Finset.card_univ, card_fin, nsmul_eq_mul] at a
  rw [Mode.thickAny]; linarith
omit ok two
theorem predicting : PredictingAny := by
  intro Z G K V RG _ M ν E m μ r t f ε ok ap hE hε two A Pk _ _ Seen _ see S B c q d h q' d' u n g T j r' μ' η h₁ h₂ hT b₁ b₂ hn W η'
  have e0 : 0 ≤ ε := le_trans (by positivity) hε.2.1
  let g₀ : Table (Two V RG) := fun
    | .inl z => (ν z).support_nonempty.some | .inr x => (E.answer x E.start.support_nonempty.some).support_nonempty.some.1
  let e : M.R ≃ M.X := .ofBijective _ (ok.onto g₀ (Classical.arbitrary _) 0)
  set E' := beside (.random ν) E
  have hw : work q' d' (2 * u + g + 1 + m + 1 : ℕ) = W := by simp only [W]; congr 2; omega
  have bad := (ideal_le see e ok two hE (Q := n + 1 + m) (ε := ε) (p := wrapped see g B) fun pk t P r hr => by
    rw [wrapped, serve_seq] at hr
    obtain ⟨a, -, hr⟩ := (mem_fixed_bind t).1 hr
    exact never see t P _ _ _ r hr).trans
    (bad_le nans (blank see) Select.tuples ok ap hE hε e (fun pk => wrapped_hash see (b₂ pk)) fun pk => wrapped_req see (hn pk))
  have s := spoilt_le see e ok two ap hE h₁ h₂ hT (fun pk => wrapped_hash see (g := g) (b₂ pk)) fun pk => wrapped_req see (hn pk)
  rw [hw] at bad s
  have z0 := E'.pr_nonneg (all' see e (wrapped see g B) false fun r => (probes see).Spoilt (unif _) η r.2 r.1.2.2)
  have x0 : 0 ≤ max (2 * ε) η := le_trans (by linarith) (le_max_left _ _)
  have m0 : 0 ≤ η' := by simp only [η']; linarith
  have y0 : 0 ≤ M.rare μ (n + 1) W + M.piles m r t + m * M.fat ν E f := by
    have : 0 ≤ W := sq_nonneg _
    have : 0 ≤ M.fat ν E f := ENNReal.toReal_nonneg
    unfold Mode.rare Mode.piles; positivity
  refine (real_le see e ok two hE B g).trans (add_le_add_left ?_ _)
  rw [Keyed.Root.two_root, show ((n : ℝ) + 2) = (n + 1 + 1 : ℕ) by push_cast; ring, ← Nat.cast_add h g]
  refine Keyed.Root.best_root (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) fun a b ha hb => ?_
  have ch (b) (W) : (probes see).chance (unif _) E' b (player' e (wrapped see g B)) W = E'.Pr (all' see e (wrapped see g B) b W) := by
    rw [Env.Pr, all', law_map_true, mean_ind]; rfl
  have := Keyed.Root.search_lin (unif _) (probes see) E' _ (n + 1 + m) η Won (tabled hE) e0
    (player_counted' (A := A) e (wrapped_perm see (g := g) b₁)) (player_batches' e fun pk => wrapped_req see (hn pk)) ha hb
  simp only [ch] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  generalize E'.Pr (all' see e (wrapped see g B) false fun r => (probes see).Spoilt (unif _) η r.2 r.1.2.2) = z at s z0 ⊢
  have : max (2 * ε) η + z ≤ η' := by simp only [η']; linarith
  have a1 : (max (2 * ε) η + z) * (h + g : ℕ) ≤ η' * (h + g : ℕ) := by gcongr
  have a2 : 4 * ((max (2 * ε) η + z) * (c * q)) / a ≤ 4 * (η' * (c * q)) / a := by gcongr
  change E'.Pr _ ≤ _ at bad
  push_cast at bad a1 ⊢
  generalize E'.Pr _ = y at bad ⊢
  linarith
end Vrf.Symmetric.Ideal.Many.Predict

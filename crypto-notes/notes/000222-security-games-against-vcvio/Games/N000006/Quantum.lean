import Games.N000006.QApprox
import Games.Layer.Coins
/-! In note 000006, a program with complex amplitudes and its rational form play every game alike, up to `ε`. -/
open Sylvanite Sylvanite.Quantum Faest Finset Matrix
namespace Games.N000006
variable {m d N : ℕ} {α β γ σ κ Y : Type} {RY : Y → Type} {M : Reg Query} {S : Faest.Sig}

theorem qbind_assoc (p : QProg S m d α) (f : α → QProg S m d β) (g : β → QProg S m d γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by induction p <;> simp only [QProg.bind, *]

theorem unif_toReal (n) (f : Fin (n + 1) → PMF Bool) :
    (((PMF.uniformOfFintype (Fin (n + 1))).bind f) true).toReal = (∑ i, (f i true).toReal) / (n + 1) := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), sum_div]
  exact sum_congr rfl fun i _ => by simp [div_eq_inv_mul, ENNReal.toReal_add]

theorem form_classical (H) (p : Prog (RO m) Bool) (v : Vec d) : form H (.ofProg p) v v = nrm v * ((dice p).eval H true).toReal := by
  induction p with
  | pure b => cases b <;> simp [QProg.ofProg, form, dice, Comp.eval, nrm]
  | query q k ih => exact ih _
  | unif n k ih => simp only [QProg.ofProg, form, dice, Comp.eval, ih, unif_toReal, ← mul_sum, mul_div_assoc]

theorem emb_normalize (φ : M.W → ℂ) (ψ : Ket M.W) : emb N φ = fun j => √(∑ w, ‖φ w‖ ^ 2) * emb N (Quantum.normalize φ ψ).1 j := by
  funext j
  unfold Quantum.normalize
  by_cases h : ∑ w, ‖φ w‖ ^ 2 = 0
  · erw [dif_pos h]
    have : φ = 0 := funext fun w => by simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h w (mem_univ w)
    simp [this, emb, pack, part]
  · erw [dif_neg h]
    have : √(∑ w, ‖φ w‖ ^ 2) ≠ 0 := by rwa [Real.sqrt_ne_zero (by positivity)]
    simp only [emb, pack, part]; split_ifs <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im, mul_div_cancel₀ _ this]

section
variable (hash : Query → Comp Y RY (BitVec m)) (h : ∀ y : Y, σ → Prog (RO m) (RY y × σ)) (J : α × σ → Prog (RO m) Bool)

/-- The note's form of a game: `h` answers the classical queries and `J` judges. -/
def close (p : QProg ⟨Y, RY⟩ m d α) (s : σ) : QProg (RO m) m d Bool :=
  (p.simulate (S := ⟨Y, RY⟩) h (fun _ _ => none) s).bind fun r => .ofProg (J r)

/-- The same game from the state `ψ`, in the model of note 000005. -/
noncomputable def play (c : QDice m M Y RY α) (ψ : Ket M.W) (s : σ) : Comp Query (fun _ => BitVec m) Bool :=
  (((dice c).sim (step hash) ψ).sim (fun y s => dice (h y s)) s).bind fun r => dice (J (r.1.1, r.2))

theorem form_near_gate (H) {δ} (hδ : 0 < δ) {U} (hU : ∀ v, nrm (app U v) ≤ nrm v) (p : QProg ⟨Y, RY⟩ m d α) (s) {v : Vec d} (hv : nrm v ≤ 1) :
    |form H (close h J (near δ U p) s) v v - form H (close h J p s) (app U v) (app U v)| ≤ 3 * δ := by
  rw [near, dif_pos ⟨hU, hδ⟩]
  have G := (exists_gate U hU hδ).choose_spec
  exact form_near H _ hδ ((short_real G.1 v).trans hv) ((hU v).trans hv) ((G.2 v).trans (mul_le_of_le_one_right (sq_nonneg _) hv))

theorem close_branch {ι} (room : ι → Fin (N + 1)) (k : ι → QProg ⟨Y, RY⟩ m (dim M N) α) (last l s) :
    close h J (branch N room k last l) s = branch N room (fun i => close h J (k i) s) (close h J last s) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (QProg.measure _) (funext fun r => by cases r; exacts [ih, rfl])

variable (hro : ∀ q s, (hash q).sim (fun y s => dice (h y s)) s = .query q fun r => .pure (r, s))
include hro

theorem sim_readAll (l : List Query) (s) : ∃ S : Finset Query, ∀ {γ} (f : (Query → BitVec m) × σ → Comp Query (fun _ => BitVec m) γ),
    (∀ T, S ⊆ T → (∀ H', Within T (f (H', s))) → Within T (((readAll hash l).sim (fun y s => dice (h y s)) s).bind f)) ∧
    ∀ H, ∃ H', (∀ q ∈ l, H' q = H q) ∧ (((readAll hash l).sim (fun y s => dice (h y s)) s).bind f).eval H = (f (H', s)).eval H := by
  induction l with
  | nil => exact ⟨∅, fun f => ⟨fun _ _ h => h _, fun H => ⟨_, by simp, rfl⟩⟩⟩
  | cons q l ih =>
    obtain ⟨S, ih⟩ := ih
    refine ⟨insert q S, fun f => ?_⟩
    simp only [readAll, bind, pure, sim_bind, hro, Comp.bind, bind_assoc, Comp.sim]
    refine ⟨fun T hT hf => ⟨hT (mem_insert_self ..), fun r => (ih _).1 T ((subset_insert ..).trans hT) fun _ => hf _⟩, fun H => ?_⟩
    obtain ⟨H', e, e'⟩ := (ih fun o => f (Function.update o.1 q (H q), o.2)).2 H
    refine ⟨_, fun x hx => ?_, e'⟩
    by_cases c : x = q
    · subst c; simp
    · rw [Function.update_of_ne c]; exact e x (by simpa [c] using hx)

omit hro in
theorem play_query (q : Quantum.Query (fun _ => BitVec m) M) (k) (ψ s) : play hash h J (.query (.inl (.query q)) k) ψ s =
    ((readAll hash M.D.toList).sim (fun y s => dice (h y s)) s).bind fun r => play hash h J (k ()) (ψ.perm (q.σ r.1)) r.2 := by
  simp only [play, dice, Comp.sim, step, Functor.map, sim_bind, bind_assoc, Function.comp, Comp.bind]

theorem within_play (c : QDice m M Y RY α) (s) : ∃ S, ∀ ψ, Within S (play hash h J c ψ s) := by
  classical
  induction c generalizing s with
  | pure a =>
    obtain ⟨S, hS⟩ := within_dice (I := Unit) (J (a, s)) (f := fun b _ => .pure b) fun _ => ⟨∅, fun _ => trivial⟩
    exact ⟨S, fun _ => by have := hS (); rwa [bind_pure] at this⟩
  | unif n k ih =>
    choose S hS using fun i => ih i s
    exact ⟨univ.biUnion S, fun ψ i => (hS i ψ).mono (subset_biUnion_of_mem S (mem_univ i))⟩
  | query x k ih =>
    rcases x with (I | q) | y
    · choose S hS using fun i : Fin I.n => ih i s
      exact ⟨univ.biUnion S, fun ψ o => (hS o.1 o.2).mono (subset_biUnion_of_mem S (mem_univ o.1))⟩
    · obtain ⟨S, hS⟩ := ih () s
      obtain ⟨T, hT⟩ := sim_readAll hash h hro M.D.toList s
      exact ⟨T ∪ S, fun ψ => play_query hash h J q k ψ s ▸ (hT _).1 _ subset_union_left fun _ => (hS _).mono subset_union_right⟩
    · obtain ⟨S, hS⟩ := within_dice (h y s) (f := fun o ψ => play hash h J (k o.1) ψ o.2) fun o => ih o.1 o.2
      exact ⟨S, fun ψ => by simpa only [play, dice, Comp.sim, step, Functor.map, Comp.ask, Comp.bind, Function.comp, bind_assoc] using hS ψ⟩

omit hro
/-- From each state, `p` wins as often as `c` up to `ε`. -/
def Near (H : Query → BitVec m) (c : QDice m M Y RY α) (p : QProg ⟨Y, RY⟩ m (dim M N) α) (ε : ℝ) : Prop := ∀ (ψ : Ket M.W) s,
  |form H (close h J p s) (emb N ψ.1) (emb N ψ.1) - ((play hash h J c ψ s).eval H true).toReal| ≤ ε

theorem play_act (H) (I : Instr M.W) (k ψ s) : ((play hash h J (.query (.inl (.act I)) k) ψ s).eval H true).toReal = ∑ i, (∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2) *
    ((play hash h J (k i) (Quantum.normalize (I.K i *ᵥ ψ.1) ψ) s).eval H true).toReal := by
  change (((I.born ψ).bind fun o => (play hash h J (k o.1) o.2 s).eval H) true).toReal = _
  rw [Instr.born, PMF.bind_map, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]; rfl

variable {hash h J} {H : Query → BitVec m} {ε : ℝ}

theorem Near.pure (hε : 0 ≤ ε) (a : α) : Near (M := M) (N := N) hash h J H (.pure a) (.pure a) ε := fun ψ s => by
  rw [show close h J (.pure a) s = .ofProg (J (a, s)) from rfl, form_classical, (nrm_emb N _).trans ψ.2, one_mul]
  exact (abs_eq_zero.2 (sub_self _)).trans_le hε

theorem Near.unif {n k} {p : _ → QProg ⟨Y, RY⟩ m (dim M N) α} (ih : ∀ i, Near hash h J H (k i) (p i) ε) : Near hash h J H (.unif n k) (.unif n p) ε :=
  fun ψ s => (congrArg (|_ - ·|) (unif_toReal n _)).trans_le (avg_near fun i => ih i ψ s)

theorem Near.act (hε : 0 < ε) {I : Instr M.W} (hI : I.n ≤ N + 1) {k p} (last) (ih : ∀ i, Near hash h J H (k i) (p i) (ε / 2)) :
    Near hash h J H (.query (.inl (.act I)) k) (near (ε / 6) (spread N I) (branch N (fun i : Fin I.n => Fin.ofNat _ i) p last (List.finRange I.n))) ε := fun ψ s => by
  have near := form_near_gate h J H (show 0 < ε / 6 by positivity) (spread_short N I hI)
    (branch N (fun i : Fin I.n => Fin.ofNat _ i) p last (List.finRange I.n)) s ((nrm_emb N _).trans ψ.2).le
  have room (i : Fin I.n) : (Fin.ofNat (N + 1) i).val = i := Nat.mod_eq_of_lt (i.2.trans_le hI)
  have kr (i : Fin I.n) : kraus N I (Fin.ofNat (N + 1) i) = I.K i := by simp only [kraus, room, i.2, dif_pos]
  rw [close_branch, emb, app_spread, form_branch _ _ _ _ _ _ ((List.nodup_finRange _).map fun i j e => Fin.ext (by rw [← room, e, room]))
    _ fun a ha => by
      rw [kraus, dif_neg fun lt => ha (List.mem_map.2 ⟨⟨a, lt⟩, List.mem_finRange _, Fin.ext (room _)⟩), zero_mulVec],
    ← Fin.sum_univ_def] at near
  simp only [kr, if_pos] at near
  refine (abs_sub_le _ _ _).trans ((add_le_add near (?_ : _ ≤ ε / 2)).trans_eq (by ring))
  rw [play_act, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ i, (∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2) * (ε / 2) = _ by rw [← sum_mul, I.sum_sq, ψ.2, one_mul]))
  rw [emb_normalize _ ψ, form_smul, Real.sq_sqrt (by positivity), ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (ih i _ s) (by positivity)

theorem Near.ask {y k} {p : _ → QProg ⟨Y, RY⟩ m (dim M N) α} (ih : ∀ r, Near hash h J H (k r) (p r) ε) :
    Near hash h J H (.query (.inr y) k) (.query y p) ε := fun ψ s => by
  have := mean_near H (h y s) fun o => ih o.1 ψ o.2
  rw [← form_ofProg, ← mean_eval, ← eval_bind] at this
  simpa only [close, QProg.simulate, qbind_assoc, play, dice, Comp.sim, step, Functor.map, Comp.ask, Comp.bind, Function.comp, bind_assoc] using this

theorem Near.prepared (hε : 0 < ε) {c : QDice m M Y RY α} {p} (hp : Near hash h J H c p (ε / 2)) (s) :
    |form H (close h J (near (ε / 6) (prepare N M) p) s) (cast (qinit _)) (cast (qinit _)) - ((play hash h J c M.init s).eval H true).toReal| ≤ ε := by
  have one : nrm (emb N M.init.1) = 1 := (nrm_emb N _).trans M.init.2
  have pos : 0 < dim M N := Nat.pos_of_ne_zero fun z => by
    rw [nrm, sum_eq_zero fun i _ => (i.cast z).elim0] at one; exact zero_ne_one one
  have first (v) : app (prepare N M) v = fun i => v ⟨0, pos⟩ * emb N M.init.1 i := funext fun i => by
    rw [app, sum_eq_single ⟨0, pos⟩] <;> simp +contextual [prepare, mul_comm, Fin.ext_iff]
  have short (v) : nrm (app (prepare N M) v) ≤ nrm v := by
    have : nrm (app (prepare N M) v) = v ⟨0, pos⟩ * v ⟨0, pos⟩ * nrm (emb N M.init.1) := by
      simp only [first, nrm, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, one, mul_one]
    exact single_le_sum (f := fun w => v w * v w) (fun _ _ => mul_self_nonneg _) (mem_univ _)
  have init : nrm (cast (qinit (dim M N))) ≤ 1 := by rw [nrm, sum_eq_single ⟨0, pos⟩] <;> simp +contextual [cast, qinit, Fin.ext_iff]
  have near := form_near_gate h J H (show 0 < ε / 6 by positivity) short p s init
  simp only [first, cast, qinit, if_pos, Rat.cast_one, one_mul] at near
  exact (abs_sub_le _ _ _).trans ((add_le_add near (hp M.init s)).trans_eq (by ring))

include hro
theorem Near.query {q : Quantum.Query (fun _ => BitVec m) M} (hq : Twice q) {k p e} (ih : Near hash h J H (k ()) p ε) :
    Near hash h J H (.query (.inl (.query q)) k) (.qquery (fun j => (q.at' ((idx M N).symm j).1.1).getD ⟨.H0, []⟩)
      (fun y j => let b := (idx M N).symm j; idx M N ((q.σ (fun _ => y) b.1.1, b.1.2), b.2)) e p) ε := fun ψ s => by
  obtain ⟨H', e, e'⟩ := ((sim_readAll hash h hro M.D.toList s).choose_spec fun r => play hash h J (k ()) (ψ.perm (q.σ r.1)) r.2).2 H
  rw [play_query, e']
  convert ih (ψ.perm (q.σ H')) s using 2
  have : (fun j => emb N ψ.1 (idx M N ((q.σ (fun _ => H ((q.at' ((idx M N).symm j).1.1).getD ⟨.H0, []⟩)) ((idx M N).symm j).1.1,
      ((idx M N).symm j).1.2), ((idx M N).symm j).2))) = emb N (ψ.perm (q.σ H')).1 := by
    funext j; obtain ⟨⟨⟨w, b⟩, a⟩, rfl⟩ := (idx M N).surjective j
    have : (q.σ H').symm w = q.σ H' w := (Equiv.symm_apply_eq _).2 (hq _ _).symm
    have rd : q.σ (fun _ => H ((q.at' w).getD ⟨.H0, []⟩)) w = q.σ H' w :=
      q.reads _ _ w fun x hx => by rw [hx, e x (mem_toList.2 (q.dom w x hx))]; rfl
    simp only [emb, pack, Equiv.symm_apply_apply, rd]; split <;> simp [Ket.perm, this]
  rw [← this]; rfl

theorem steps_near (c : QDice m M Y RY α) (hc : Plain N c) (hε : 0 < ε) : Near hash h J H c (steps N c ε) ε := by
  induction c generalizing ε with
  | pure a => exact .pure hε.le a
  | unif n k ih => exact .unif fun i => ih i (hc i) hε
  | query x k ih =>
    rcases x with (I | q) | y
    · exact .act hε hc.1 _ fun i => ih i (hc.2 i) (half_pos hε)
    · rw [steps, dif_pos hc.1]; exact .query hro hc.1 (ih () hc.2 hε)
    · exact .ask fun r => ih r (hc r) hε
end

/-- In each game that passes on the hash queries, and for each hash function, `p` wins as often as `c` up to `ε`. -/
def Follows (hash : Query → Comp Y RY (BitVec m)) (c : QDice m M Y RY α) (p : QProg ⟨Y, RY⟩ m d α) (ε : ℝ) : Prop :=
  ∀ (σ : Type) (h : ∀ y : Y, σ → Prog (RO m) (RY y × σ)) J, (∀ q s, (hash q).sim (fun y s => dice (h y s)) s = .query q fun r => .pure (r, s)) → ∀ H s,
    |form H (close h J p s) (cast (qinit _)) (cast (qinit _)) - ((play hash h J c M.init s).eval H true).toReal| ≤ ε

theorem approx_follows (hash) {c : QDice m M Y RY α} (hc : Plain N c) {ε} (hε : 0 < ε) : Follows hash c (approx N c ε) ε :=
  fun _ _ _ hro _ => (steps_near hro c hc (half_pos hε)).prepared hε

theorem follows_near (hash : Query → Comp Y RY (BitVec m)) (gen : Prog (RO m) κ) (h : κ → ∀ y : Y, σ → Prog (RO m) (RY y × σ))
    (J : κ → α × σ → Prog (RO m) Bool) (hro : ∀ k q s, (hash q).sim (fun y s => dice (h k y s)) s = .query q fun r => .pure (r, s))
    (c : κ → QDice m M Y RY α) (p : κ → QProg ⟨Y, RY⟩ m d α) (s : κ → σ) {ε : ℝ} (hp : ∀ k, Follows hash (c k) (p k) ε) :
    |probQROM ((QProg.ofProg gen).bind fun k => close (h k) (J k) (p k) (s k)) -
      (rom (unif _) ((dice gen).bind fun k => ((den hash (dice (c k))).sim (fun y s => dice (h k y s)) (s k)).bind fun r => dice (J k r)) true).toReal| ≤ ε := by
  classical
  have e (k) : (((den hash (dice (c k))).sim (fun y s => dice (h k y s)) (s k)).bind fun r => dice (J k r)) = play hash (h k) (J k) (c k) M.init (s k) := by
    simp only [den, play, Functor.map, sim_bind, bind_assoc, Function.comp, Comp.bind, Comp.sim]
  obtain ⟨S, hS⟩ := within_dice (I := Unit) gen (f := fun k _ => play hash (h k) (J k) (c k) M.init (s k)) fun k =>
    (within_play hash (h k) (J k) (hro k) (c k) (s k)).imp fun _ h _ => h _
  obtain ⟨T, hT⟩ := within_dice (I := Unit) (((QProg.ofProg gen).bind fun k => close (h k) (J k) (p k) (s k)).weight (qinit _))
    (f := fun b _ => .pure b) fun _ => ⟨∅, fun _ => trivial⟩
  simp only [bind_pure, e] at hT ⊢
  rw [probQROM_eq _ ((hT ()).mono (subset_union_right (s₁ := S))), rom_within ((hS ()).mono subset_union_left), PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), sum_div, ← sum_sub_distrib]
  have pos : (0 : ℝ) < Fintype.card (↥(S ∪ T) → BitVec m) := Nat.cast_pos.2 Fintype.card_pos
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (ε / Fintype.card (↥(S ∪ T) → BitVec m)) fun g _ => ?_).trans_eq ?_)
  · rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div, ← sub_div, abs_div, abs_of_pos pos,
      form_ofProg, eval_bind, mean_eval]
    gcongr
    exact mean_near _ _ fun k => hp k _ (h k) (J k) (hro k) _ (s k)
  · rw [card_univ, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']

theorem approx_near_from (hash : Query → Comp Y RY (BitVec m)) (gen : Prog (RO m) κ) (h : κ → ∀ y : Y, σ → Prog (RO m) (RY y × σ))
    (J : κ → α × σ → Prog (RO m) Bool) (hro : ∀ k q s, (hash q).sim (fun y s => dice (h k y s)) s = .query q fun r => .pure (r, s))
    (c : κ → QDice m M Y RY α) (hc : ∀ k, Plain N (c k)) (s : κ → σ) {ε : ℝ} (hε : 0 < ε) :
    |probQROM ((QProg.ofProg gen).bind fun k => close (h k) (J k) (approx N (c k) ε) (s k)) -
      (rom (unif _) ((dice gen).bind fun k => ((den hash (dice (c k))).sim (fun y s => dice (h k y s)) (s k)).bind fun r => dice (J k r)) true).toReal| ≤ ε :=
  follows_near hash gen h J hro c _ s fun k => approx_follows hash (hc k) hε

/-- In a game that draws `k`, serves the program by `h k` and judges by `J k`, the rational form wins as often as the program with complex
amplitudes, up to `ε`. -/
theorem approx_near (hash : Query → Comp Y RY (BitVec m)) (gen : Prog (RO m) κ) (h : κ → ∀ y : Y, σ → Prog (RO m) (RY y × σ))
    (J : κ → α × σ → Prog (RO m) Bool) (hro : ∀ k q s, (hash q).sim (fun y s => dice (h k y s)) s = .query q fun r => .pure (r, s))
    (c : κ → QDice m M Y RY α) (hc : ∀ k, Plain N (c k)) (s : σ) {ε : ℝ} (hε : 0 < ε) :
    |probQROM ((QProg.ofProg gen).bind fun k => close (h k) (J k) (approx N (c k) ε) s) -
      (rom (unif _) ((dice gen).bind fun k => ((den hash (dice (c k))).sim (fun y s => dice (h k y s)) s).bind fun r => dice (J k r)) true).toReal| ≤ ε :=
  approx_near_from hash gen h J hro c hc (fun _ => s) hε

end Games.N000006

import Vrf.Hash.Audit.Proof.Hashed
/-! Heads that are only cut can be forked by a birthday search. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Msg α : Type}

theorem desc_le (M n : ℕ) (hM : 0 < M) : (M.descFactorial n : ℝ) ≤ M ^ n * Real.exp (-(n * (n - 1) / (2 * M))) := by
  have p : (0 : ℝ) < M := by exact_mod_cast hM
  induction n with
  | zero => simp
  | succ n ih =>
    have a : ((M - n : ℕ) : ℝ) ≤ M * Real.exp (-(n / M)) := by
      rcases le_total n M with h | h
      · have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(n / M : ℝ))) p.le
        rw [Nat.cast_sub h]; refine le_trans (le_of_eq ?_) this; field_simp; ring
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    refine (mul_le_mul a ih (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_succ']; congr 2; push_cast; field_simp; ring
theorem apart_cut (a b q : ℕ) : mean (unif (Fin q → Str (a + b))) (fun y => ind (Injective fun i => cut a (y i) (Nat.le_add_right a b))) ≤
    .ofReal (Real.exp (-(q * (q - 1) / 2 ^ (8 * a + 1)))) := by
  rw [← mean_unif_congr ((Equiv.arrowProdEquivProdArrow _ (fun _ => Str a) fun _ => Str b).symm.trans
    (Equiv.piCongrRight fun _ => Fin.appendEquiv a b)), mean_unif_prod]
  have (u : Str a) (v : Str b) : cut a (Fin.appendEquiv a b (u, v)) (Nat.le_add_right a b) = u := funext fun i => Fin.append_left u v i
  simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, this, mean_const]
  have c : ∑ u : Fin q → Str a, ind (Injective u) = (Fintype.card (Str a)).descFactorial q := by
    have := Fintype.card_embedding_eq (α := Fin q) (β := Str a)
    rw [Fintype.card_fin, ← Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding ..), Fintype.card_subtype] at this
    rw [← this, Finset.card_filter]; push_cast; exact Finset.sum_congr rfl fun _ _ => by unfold ind; congr
  rw [mean_unif, c, show Fintype.card (Fin q → Str a) = Fintype.card (Str a) ^ q by simp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal (div_le_of_le_mul₀ (by positivity) (by positivity) ((desc_le _ q Fintype.card_pos).trans_eq ?_))
  rw [Nat.cast_pow, card_str, mul_comm, pow_succ']
theorem apart_le (q : ℕ) : mean (unif (Fin q → Node)) (fun y => ind (Injective fun i => cut 16 (y i))) ≤
    .ofReal (Real.exp (-(q * (q - 1) / 2 ^ 129))) := apart_cut 16 16 q
theorem third {q : ℝ} (c : q = 2 ^ 64) : Real.exp (-(q * (q - 1) / 2 ^ 129)) ≤ 2 / 3 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by rw [c]; norm_num))
  rw [c]; norm_num
theorem law_play_left {Salt : Type} {k : Kind} (g : X → Node) (s : Salt) (p : Prog X (Nodes X) α) (o) :
    lawWith (play (k := k) g s) (left p) o = (fixed g p).map (·, o) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, o) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
variable {h hh} (e : Pt (.table h hh) Half Msg ↪ X) {q : ℕ} (x : Fin q ↪ Half)
def apart : Prog X (Nodes X) Prop := (fun y => Injective fun i => cut 16 (y i)) <$> each q fun i => head (oracle e) 0 (0, 0) (x i)
theorem apart_rom : (rom X).Pr (apart e x) ≤ Real.exp (-(q * (q - 1) / 2 ^ 129)) := by
  refine Env.pr_le_ofReal _ (by positivity) (le_trans (le_of_eq ?_) (apart_le q))
  let f (i : Fin q) : X := e (.wide (.leaf 0 (ix 0) (x i)))
  have inj : Injective f := fun i j t => by
    have := e.injective t; injection this with this; injection this with _ _ this; exact x.injective this
  let T (U : Fin q → Node) : Tb X Node := fun z => if t : ∃ i, f i = z then some (U t.choose) else none
  have yes (U i) : T U (f i) = some (U i) := by
    have t : ∃ j, f j = f i := ⟨i, rfl⟩
    simp only [T]; rw [dif_pos t, inj t.choose_spec]
  rw [rom, Env.law_random, ← Hop.Moment.fill_all inj (fun _ => rfl) (fun _ => rfl) T yes (fun U z n => dif_neg fun ⟨i, t⟩ => n i t),
    ← mean_ind_true, mean_bind]
  refine (congrArg₂ mean (by congr!) (funext fun U => ?_))
  rw [show T U = fun z => (T U z).or none by simp, lazy_known, apart, via_map, via_each]
  simp only [show ∀ i, head (oracle e) 0 (0, 0) (x i) = call (f i) from fun _ => rfl, via_call, yes, Option.elim, each_pure]
  exact mean_pure ..
/-- The hash of the cut scheme, as a function. -/
def flat {k : Kind} (g : Pt k Half Msg → Node) : Pt k Half Msg → Node
  | .narrow s a y => if 2 ^ k.h ≤ a.1 then y else g (.narrow s a y)
  | p => g p
theorem twins_win (E) (hE : Quantum.Tabled E All) : 1 ≤ forks (truncated (oracle e)) E (twins e x) + E.Pr (apart e x) := by
  refine le_trans (by simp [Env.Pr, Env.law_pure]) (tabled_le₂ hE (p := pure True) fun g => ?_)
  have H := sim_oracle e g
  have H' (p) : (Sim.fixed g).rel (truncated (oracle e) p) (flat (fun p => g (e p)) p : Id Node) := by
    cases p <;> try rfl
    simp only [truncated, flat]; split <;> rfl
  have Y : fixed g (each q fun i => head (oracle e) 0 (0, 0) (x i)) = .pure fun i => head (M := Id) (fun p => g (e p)) 0 (0, 0) (x i) :=
    (sim_each _ fun i => sim_head _ H 0 (0, 0) (x i)).trans (congrArg _ (each_pure' _))
  rw [desk, fixed_around (unif Half) g (t := fun s m => audit (M := Id) (flat fun p => g (e p)) m.1 m.2 s)
    (fun s m => by rw [fixed_map, sim_audit _ H', PMF.pure_map]), apart, fixed_map, Y, PMF.pure_map]
  by_cases t : ∃ i j, i ≠ j ∧ cut 16 (head (M := Id) (fun p => g (e p)) 0 (0, 0) (x i)) = cut 16 (head (M := Id) (fun p => g (e p)) 0 (0, 0) (x j))
  swap; · exact (pure_true_le fun _ i j c => by_contra fun n => t ⟨i, j, n, c⟩).trans le_add_self
  refine le_trans ?_ le_self_add
  rw [← PMF.bind_const (unif Half) (fixed g (pure True))]
  refine bind_true_le _ fun s _ => ?_
  simp only [twins, lawWith_seq]
  erw [law_play_left, Y]
  simp only [PMF.pure_map, PMF.pure_bind, dif_pos t, lawWith_seq]
  erw [show ∀ m o, lawWith (play g s) (right (call (R := fun _ => Half) m)) o = .pure (s, o.or (some m)) from fun _ _ => PMF.pure_bind ..]
  rw [PMF.pure_bind]; erw [law_play_left]
  simp only [PMF.pure_bind, show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H' s) join h, PMF.pure_map, lawWith_pure,
    Option.none_or, Option.elim, show ∀ a b, fixed g _ = _ from sim_forked _ H']
  have a := implied_path (nar (flat fun p => g (e p)) s) join h (fun _ => head (M := Id) (fun p => g (e p)) 0 (0, 0) (x t.choose)) 0
  obtain ⟨n, c⟩ := t.choose_spec.choose_spec
  refine pure_true_le fun _ => ⟨(opens_iff ..).2 ⟨path_length .., a⟩, (opens_iff ..).2 ⟨path_length .., Eq.trans ?_ a⟩,
    fun w => n (x.injective (Prod.mk.inj w).1)⟩
  have l : 2 ^ h ≤ (addr h 0 0).1 := by
    have : 2 ^ h ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hh
    simp only [addr, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by simp; omega)]; simp
  exact congrArg (climbI _ 0 0 · _) ((congrArg (cut 16 ·) (if_pos l)).trans (c.symm.trans (congrArg (cut 16 ·) (if_pos l)).symm))
theorem twins_calls : Law.Calls Sum.isLeft (twins e x ()) (q + 2 ^ (h + 1)) := by
  have c (p) : Law.Calls All (truncated (oracle e) p) 1 := by
    cases p <;> try exact calls_call (R := Nodes X) All _
    simp only [truncated]; split; exacts [trivial, calls_call (R := Nodes X) All _]
  refine calls_seq (calls_left (Law.calls_mono (Prog.Calls.each (a := 1) (f := fun i => head (oracle e) 0 (0, 0) (x i))
    fun i => Prog.Calls.call_one (R := Nodes X) _).law (mul_one q).le)) fun y => ?_
  split; swap; · trivial
  exact Law.calls_mono (calls_seq (a := 0) ⟨le_rfl, fun _ => trivial⟩ fun s => calls_seq (b := 0) (calls_left
    ((Cost.calls (Nodes X) All).siblings (a := 1) (b := 1) (fun _ _ _ _ => Law.calls_map.2 (c _)) (fun _ => Law.calls_map.2 (c _)) _ _))
    fun _ => trivial) (by rw [pow_succ]; omega)
theorem truncated_holds : Truncated := fun X Msg h hh e q x => by
  have a := twins_win e x _ (tabled_rom X)
  have b := apart_rom e x
  refine ⟨twins_calls e x, by linarith, fun c => ?_⟩
  have := third (q := q) (by rw [c]; norm_num)
  linarith
end Vrf.Hash.Audit

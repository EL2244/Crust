import Vrf.Hash.SelfSalt.Statement.Broken
import Vrf.Hash.SelfSalt.Proof.Late
import Vrf.Hash.SelfSalt.Witness.Pins
/-! Broken uses and variants lose the games on bias, outsiders and secrecy. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core Vrf.Hash.Bias
variable {X Msg : Type} {w : ℕ} [Fact (w ≤ 32)] (e : Point w Msg ↪ X)

omit [Fact (w ≤ 32)] in
theorem sure {p : Code X Prop} (h : ∀ g, ∀ a ∈ (fixed g p).support, a) : (rom X).Pr p = 1 := by
  refine le_antisymm (Env.pr_le_one ..) ?_
  rw [rom_pr]
  have := random_le (p := (pure () : Code X Unit)) (p' := p) (φ := fun _ => 1) (φ' := ind) fun g => by
    rw [mean_const, ← mean_const (fixed g p) 1]; exact mean_mono _ fun a ha => (ind_pos (h g a ha)).ge
  rw [mean_const] at this
  simpa using ENNReal.toReal_mono (mean_ne_top _ ind_le_one) this

theorem one_slot (g) : checkAt e g ⟨0, at_ e g 0 1 0 0, 0⟩ [.next 0] = some [0] := (follow_next ..).trans (if_pos rfl)
theorem one_jump (g) : checkAt e g ⟨0, at_ e g 0 1 (at_ e g 0 2 0 0) 0, at_ e g 0 2 0 0⟩ [.jump 0 0 0] = some [0, 0] :=
  (follow_jump ..).trans (if_pos rfl)
theorem noBeacon : NoBeacon := fun w _ X Msg e m => by
  refine ⟨fun k β C hC => ((menu w 2 2 Unit 0 1 () {y | cw y = (k 1).u}).1 k β C hC).trans ?_,
    ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ => trivial, sure fun g a ha => ?_⟩
  · rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (pr_cut_eq _) (by norm_num)
  simp only [early, output, oracle, fixed_seq, fixed_step, fixed_pure, fixed_sample, fixed_mapM (fixed_shown e 2 _ _ _ g),
    show ∀ x, fixed g (call x : Code X Node) = .pure (g x) from fun _ => rfl, PMF.pure_bind, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at ha
  obtain ⟨β, -, rfl⟩ := ha
  simp [shownAt, one_jump, skips, Move.skips, foretold, outOf, List.reduceOption]
omit [Fact (w ≤ 32)] in
theorem pr_two {ι V : Type} [Fintype ι] [k : Fintype (ι → Node)] (a b : V → ι) (h : ∀ x y, b y ≠ a x) (S S' : Finset V)
    (c : (S.card : ℝ) ≤ 31) (c' : (S'.card : ℝ) ≤ 31) (E : Set (ι → Node)) (hE : ∀ R ∈ E, ∃ x ∈ S, ∃ y ∈ S', R (a x) = R (b y)) :
    pr (unif (ι → Node)) (· ∈ E) ≤ 31 * (31 * (1 / 2 ^ 256)) := by
  obtain rfl : k = Pi.instFintype := Subsingleton.elim ..
  have one (x y : V) : pr (unif (ι → Node)) (fun R => R (a x) = R (b y)) ≤ 1 / 2 ^ 256 := by
    rw [pr_le_iff (by positivity), ← Delay.mean_redraw (a x), ← mean_const (unif (ι → Node)) (.ofReal _)]
    refine mean_mono _ fun R _ => ?_
    simp only [Function.update_self, Function.update_of_ne (h x y)]
    refine (pr_le_iff (by positivity)).1 ((pr_eq_value _).trans_le ?_)
    simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  exact (pr_mono _ hE).trans ((pr_exists _ _ _ fun x _ => (pr_exists _ _ _ fun y _ => one x y).trans
    (mul_le_mul_of_nonneg_right c' (by positivity))).trans (mul_le_mul_of_nonneg_right c (by positivity)))
omit [Fact (w ≤ 32)] in
/-- In the ideal game the outputs of two accounts are rarely equal. -/
theorem equal_allowed : Allowed 1 (equal (w := w)) (31 * (31 * (1 / 2 ^ 256))) := fun k β C hC => by
  have c (i) : (((values (C i) 0).toFinite.toFinset.card : ℕ) : ℝ) ≤ 31 := by
    have := (hC i 0).2
    rw [(values (C i) 0).toFinite.encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  refine @pr_two (Fin 2 × Fin 1 × Str w × Unit) _ _ (_) (fun x => (0, 0, x, ())) (fun x => (1, 0, x, ())) (by simp) _ _ (c 0) (c 1) _ ?_
  rintro R ⟨l, a, y, b, b'⟩
  obtain ⟨⟨i, t, x, d⟩, hc, u⟩ := List.mem_map.1 b
  obtain ⟨⟨i', t', x', d'⟩, hc', u'⟩ := List.mem_map.1 b'
  simp only [Prod.mk.injEq] at u u'
  obtain ⟨rfl, rfl, -, u⟩ := u
  obtain ⟨rfl, rfl, -, u'⟩ := u'
  exact ⟨x, (Set.Finite.mem_toFinset _).2 (a _ hc), x', (Set.Finite.mem_toFinset _).2 (a _ hc'), u.trans u'.symm⟩
theorem noAccount : NoAccount := fun w _ X Msg e inp => by
  refine ⟨fun k β C hC => (equal_allowed k β C hC).trans (by norm_num), ⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial,
    sure fun g a ha => ?_⟩
  simp only [twice, fixed_seq, fixed_step, fixed_pure, fixed_sample, fixed_mapM (fixed_shown e 1 _ _ _ g), PMF.pure_bind,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨β, -, rfl⟩ := ha
  simp [shownAt, one_slot, skips, Move.skips, equal, outOf, List.reduceOption]
theorem lax_le {n N s j} {i : Fin n} (hj : j < N) (hw : 0 < w) {last : Str w → Move (Str w)} (c : ∀ z, (last z).skips ≤ s)
    (v : ∀ k z l, lax (X := X) k (List.map .next l ++ [last z]) = pure (some (l ++ [z]))) :
    intrudes e lax n N s (forge i j last) = 1 := sure fun g a ha => by
  simp only [forge, v, fixed_seq, fixed_pure, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  have l := (mem_keygen e (mem_each hk i)).2
  refine ⟨by simpa [skips, Move.skips, Function.comp_def] using c _, _, rfl, by simp; omega, fun p => ?_⟩
  have := List.prefix_iff_getElem?.1 p j (by simp at l ⊢; omega)
  simp at l
  have l' : j + 2 < (k i).2.length := by omega
  simp [List.getElem_append_right, show min j ((k i).2.length - 2) = j by omega, add_comm 2 j, List.getElem?_eq_getElem l'] at this
  exact absurd (congrFun this ⟨0, hw⟩) (show ¬ (1 : Fin 256) = 0 by decide)
theorem laxLoses : LaxLoses := fun _ _ _ _ e _ _ _ _ _ hj hw =>
  ⟨lax_le e hj hw (fun _ => le_rfl) fun _ _ _ => by simp [lax, Function.comp_def],
   lax_le e hj hw (fun _ => le_rfl) fun _ _ _ => by simp [lax, Function.comp_def]⟩
theorem bareLoses : BareLoses := fun w _ X Msg e m => by
  refine ⟨fun k => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_⟩
  have run (b g) : fixed g (((bare e 1 2).test (fun _ => unif Node) b).run (peer e m) ()) =
      (fixed g (bare e 1 2).start).bind fun y => (if b then .pure (g (e (.output (y.1 0) (ix 2) 0 m))) else unif Node).map fun u =>
        (u = g (e (.output (y.1 0) (ix 2) 0 m))) := by
    rw [Quantum.Code.run, fixed_seq]
    simp only [System.test, Bias.fixed_map, PMF.bind_map]
    refine congrArg _ (funext fun y => ?_)
    have fresh (r) : System.Fresh (S := bare e 1 2) [⟨.act (0, 0), r⟩] (0, 1, m) := by
      refine ⟨?_, by simp⟩
      rintro ⟨l, hl, t, ht, le⟩
      have := hl.subset ht
      simp [System.acts] at this
      subst this; simp at le
    have z (x) : fixed g (call x : Code X Node) = .pure (g x) := rfl
    have bnd {α β} (p : Code X α) (f : α → Code X β) : p.bind f = p >>= f := rfl
    have ret {α} (a : α) : fixed g (.ret a : Code X α) = .pure a := rfl
    cases b <;> simp [peer, Prog.serve, System.tested, System.host, bnd, fixed_seq, Bias.fixed_map, z, ret, output, oracle,
      fixed_sample, fresh, PMF.map, Function.comp_def]
  rw [System.pseudorandom, sure (fun g a ha => ?_)]
  · refine sub_le_sub_left ?_ 1
    rw [rom_pr]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((random_le (p' := (pure () : Code X Unit))
      (φ' := fun _ => .ofReal (1 / 2 ^ 256)) fun g => ?_).trans (mean_const ..).le)
    rw [run, mean_const, mean_bind, ← mean_const (fixed g (bare e 1 2).start) (.ofReal _)]
    refine mean_mono _ fun y _ => ?_
    rw [if_neg (by simp), mean_map]
    refine (pr_le_iff (by positivity)).1 ((pr_eq_value _).trans_le ?_)
    simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  · rw [run] at ha
    simp [PMF.pure_map] at ha
    exact ha
end Vrf.Hash.SelfSalt

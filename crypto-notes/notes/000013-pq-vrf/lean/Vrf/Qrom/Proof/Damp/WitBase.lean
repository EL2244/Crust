import Vrf.Qrom.Witness.Damp
import Vrf.Qrom.Proof.Damp.Counts
/-! # The finder's chances on a pair of functions, and the first two witnesses -/
noncomputable section
namespace Vrf.Qrom.Damp.Witness
open Classical Common Matrix Quantum Quantum.Reset Quantum.Puncture Quantum.Phases
open Textbook (M pr pr_nonneg Pair Alg)
open Textbook.Witness (spot)
open scoped ENNReal
variable {X : Type} {D : Pair Unit X Bool} {A : Alg Unit X Bool Bool} {q d n n' : ℕ}

theorem sits (F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) q d n) (b : Bool) :
    Sits (game D b Bool) .closed A (fun _ => true) (fun _ => true) (fun _ => true) 0 q d n :=
  ⟨F, fun x w _ => ⟨.ret (D.F b w x), trivial, rfl⟩, fun x => x.elim⟩
theorem twin (D : Pair Unit X Bool) : Twin (game D false Bool) (game D true Bool).host (fun _ => true) (fun _ => true) 0 :=
  ⟨fun x w _ => ⟨.ret (D.F true w x), trivial, rfl⟩, fun _ _ u => (u rfl).elim⟩
theorem holds (F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) q d n) {J : ℕ} (hJ : Real.log d ≤ J) :
    Holds D A q d n J := ⟨(sits F false).fits, twin D, hJ⟩
theorem over_eq {β : Type} (B : Over (game D false Bool) β) (V : β → Prop) (c : ℝ≥0∞)
    (at' : ∀ g e, (⟨B.shadow (), Textbook.ind V⟩ : Term _ (game D false Bool).V).at .closed g e = c) :
    chance (game D false Bool) .closed () B V = c.toReal := by
  have le := lift Env.closed (game D false Bool).ν (∅ : Finset Unit) ⟨B.shadow (), Textbook.ind V⟩ (fun _ => ⟨.ret (), 0⟩) 0 0 c
    fun g e => by simp [at']
  have ge := lift Env.closed (game D false Bool).ν ({()} : Finset Unit) ⟨.ret (), 0⟩ (fun _ => ⟨B.shadow (), Textbook.ind V⟩) 1 c 0
    fun g e => by rw [Finset.sum_singleton, at']; simp [Term.at]
  simp only [Finset.sum_empty, Finset.sum_singleton, add_zero, zero_add, Pi.one_apply, one_mul] at le ge
  rw [← le_antisymm le (le_add_self.trans ge), val_pr, ENNReal.toReal_ofReal (pr_nonneg _ _)]; rfl
/-- The empty table, the two hosts, the pass at a cell, and the two masses of a run. -/
def void : (z : (game D false Bool).Z) → (game D false Bool).V z := fun _ => ()
abbrev pairHosts (D : Pair Unit X Bool) := hosts (game D false Bool) (game D true Bool).host
def ws (d J : ℕ) (j : Bool ⊕ Fin J) : ℝ := 1 - 2 * Real.sigmoid (odds d J j)
def stop {S : Regs} (D : Pair Unit X Bool) (w : ℝ) (t : Tree S X (fun _ => Bool) Bool) (s : D.Ω) (ψ : S.Basis → ℂ) : ℝ≥0∞ :=
  run (tab .closed void) (sure .closed void) (pairHosts D) (game D false Bool).last w stopped t s ψ ()
def odd {S : Regs} (D : Pair Unit X Bool) (w : ℝ) (t : Tree S X (fun _ => Bool) Bool) (s : D.Ω) (ψ : S.Basis → ℂ) : ℝ≥0∞ :=
  wt (tab .closed void) (sure .closed void) (pairHosts D) w t s ψ ()
/-- The weight of each kind of find. -/
def kind : Option Bool → Bool → ℝ≥0∞ | none, _ => 1 | some b, c => if c = b then 1 else 0
theorem found_eq (F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) q n' n) (d J b) :
    found D A d J b = (∑' s, D.ω s * ∑ j, grid d J j * (kind b false * stop D (ws d J j) (A.tree ()) s A.start +
      kind b true * (.ofReal (1 - ws d J j ^ 2) * odd D (ws d J j) (A.tree ()) s A.start))).toReal := by
  refine over_eq _ _ _ fun g e => ?_
  have : Textbook.ind (fun r : Option (Bool × X × D.Ω) => match b with | some b => ∃ y, r = some (b, y) | none => r ≠ none) =
      finds (kind b) := funext fun r => by rcases b with _ | b <;> rcases r with _ | ⟨c, y⟩ <;> simp [Textbook.ind, finds, kind]
  obtain rfl : g = void := funext fun z => z.elim
  refine (congrArg (fun φ => Term.at _ ⟨_, φ⟩ _ _) this).trans ((at_finder (sits F false) (twin D) d J (kind b) _ e).trans ?_)
  exact (tsum_bind_mul' _ _ _).trans (tsum_congr fun w => congrArg _ (tsum_pure_mul' _ _))
theorem stop_zero {S : Regs} {t : Tree S X (fun _ => Bool) Bool} {ok q d} (ht : t.Caps (fun _ => true) ok q d 0) (w s ψ) :
    stop D w t s ψ = 0 := by
  unfold stop
  induction t generalizing ψ q d with
  | ret a => simp [run, stopped]
  | draw p k ih => exact (tsum_support_congr p fun b hb => ih b (ht b hb) ψ).trans (by simp)
  | ask x k ih => exact absurd ht.1 (by simp)
  | act m op k ih => exact Finset.sum_eq_zero fun i _ => ih i (ht.2 i) _
  | layer l f k ih => exact ih ht.2.2.2 _
theorem odd_layer {S : Regs} (w l) (c : S.X → X) (u : Bool → S.V) (t : Tree S X (fun _ => Bool) Bool) (s ψ) :
    odd D w (.layer l (fun x => .ask (c x) fun r => .ret (u r)) t) s ψ =
      M (od l (fun b x => u (D.F b s (c x))) ψ) + odd D w t s (pass l (fun b x => u (D.F b s (c x))) w ψ) := by
  have : both (S := S) (sure .closed void) (pairHosts D) (fun x => .ask (c x) fun r => .ret (u r)) s () =
      fun b x => u (D.F b s (c x)) := funext fun b => funext fun x => by cases b <;> exact sure_of _ rfl
  exact congrArg (fun v => M (od l v ψ) + odd D w t s (pass l v w ψ)) this
/-- A layer of signs, where world false marks no point. -/
theorem odd_single {N : ℕ} {D : Pair Unit (Fin N) Bool} {s} (h : ∀ x, D.F false s x = false) (w : ℝ) (t) (a : Fin N → ℝ) :
    odd (S := Hiding.Wit.regs N) D w (.layer {0} Hiding.Wit.single t) s (Hiding.Wit.vec a) =
      .ofReal (∑ x, if D.F true s x then a x ^ 2 else 0) + odd D w t s (Hiding.Wit.vec fun x => if D.F true s x then w * a x else a x) := by
  refine (odd_layer (S := Hiding.Wit.regs N) w _ id (fun r => if r then 1 else 0) t s _).trans ?_
  have e : (1 / 2 : ℂ) = (1 / 2 : ℝ) := by norm_num
  simp only [pass, ev, od, id]
  erw [Hiding.Wit.shift_vec (D.F false s), Hiding.Wit.shift_vec (D.F true s)]
  simp only [e, Hiding.Wit.vec_sub, Hiding.Wit.vec_add, Hiding.Wit.smul_vec, M, Hiding.Wit.mass_vec, h]
  congr 3 <;> funext x <;> cases D.F true s x <;> simp only [Bool.false_eq_true, if_true, if_false] <;> ring
theorem odd_last {S : Regs} (w) (u : S.Basis → ℂ) (res s ψ) : odd D w (Hiding.Wit.last u res) s ψ = 0 := by
  simp [odd, Hiding.Wit.last, wt]
theorem sum_grid (d J : ℕ) : ∑ j, grid d J j = 1 := (tsum_fintype _).symm.trans (PMF.tsum_coe _)
theorem ws_abs (d J j) : |ws d J j| < 1 := by
  have := Real.sigmoid_pos (odds d J j); have := Real.sigmoid_lt_one (odds d J j)
  rw [abs_lt, ws]; constructor <;> linarith
/-- With no classical call, finds are in layers, with a chance below each bound on the cells. -/
theorem found_le (F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) q n' 0) (d J) (B : Bool ⊕ Fin J → ℝ) (h0 : ∀ j, 0 ≤ B j)
    (hB : ∀ s j, .ofReal (1 - ws d J j ^ 2) * odd D (ws d J j) (A.tree ()) s A.start ≤ .ofReal (B j)) :
    found D A d J (some false) = 0 ∧ found D A d J (some true) = found D A d J none ∧
      found D A d J none ≤ ∑ j, (grid d J j).toReal * B j := by
  simp only [found_eq F, stop_zero (F.2 ()), kind]
  refine ⟨by simp, by simp, ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg (h0 j)) ?_⟩
  rw [← psum_const D.ω (.ofReal _), ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg (h0 j)]
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), mul_zero, zero_add, one_mul]
  exact mul_le_mul_right (hB s j) _
theorem apart_eq {x : Bool → ℝ} (h : ∀ b s, (fixed (D.F b s) (A.shadow ()) true).toReal = x b) : apartBy D A = |x false - x true| := by
  have value (b : Bool) : pr (Env.closed.law ((game D b Bool).run A.shadow ())) (·.2 = true) = x b := by
    have e (s) : avg ((fixed (D.F b s) (A.shadow (D.z s))).map (s, ·)) (Textbook.ind fun r => r.2 = true) = .ofReal (x b) := by
      rw [Textbook.avg_map, ← h b s, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; exact Textbook.avg_true _
    obtain ⟨s, -⟩ := D.ω.support_nonempty
    rw [law_game, Textbook.pr_eq, avg_bind]
    simp only [e, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ENNReal.toReal_ofReal (h b s ▸ ENNReal.toReal_nonneg)
  rw [← value, ← value]; rfl
theorem xor_two (v : ZMod 2) : v + v = 0 := by revert v; decide

theorem spot_iff (s x : Fin 8) : spot.F true s x = true ↔ s = x := by simp [spot, eq_comm]
theorem met : Met := by
  unfold Met
  intro A
  have F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) 1 1 0 := (Weak.Witness.sits false).counts
  have w0 (j) : ws 1 0 j = 0 := by rcases j with (_ | _) | j <;> first | exact j.elim0 | simp [ws, odds]
  have o (s : spot.Ω) : odd spot 0 (A.tree ()) s A.start = .ofReal (1 / 8) := by
    refine (odd_single (D := spot) (s := s) (fun _ => rfl) 0 (Hiding.Wit.last _ _) (Hiding.Wit.flat 8)).trans ?_
    rw [odd_last, add_zero, Finset.sum_eq_single (show Fin 8 from s) (fun x _ hx => by simp [spot, hx]) fun u => (u (Finset.mem_univ _)).elim]
    exact congrArg _ ((if_pos ((spot_iff _ _).2 rfl)).trans (by simp [Hiding.Wit.flat]))
  have f (b) : found spot A 1 0 b = (kind b true * .ofReal (1 / 8)).toReal := by
    simp only [found_eq F, stop_zero (F.2 ()), w0, o, ← Finset.sum_mul, sum_grid, psum_const]; simp
  have e : √(1 / 8 : ℝ) < 7 / 16 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨holds F (by simp), xor_two, ?_, by simp [f, kind], by simp [f, kind], by simp [f, kind], by rw [Nat.cast_one, Real.log_one]; linarith, e⟩
  refine (congrArg₂ (|· - ·|) Puncture.Witness.marked.2.2.2.1 Puncture.Witness.marked.2.2.2.2.1).trans ?_
  norm_num [abs_of_nonneg]
theorem classical : Classical := by
  unfold Witness.Classical
  intro A
  have one : mass (Wit.first 1) = 1 := Wit.mass_first (by norm_num)
  have F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) 0 0 1 := ⟨one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have o (w) (s : spot.Ω) : odd spot w (A.tree ()) s A.start = 0 := by simp [odd, A, Phases.Witness.caller, wt]
  have r (w) (s : spot.Ω) : stop spot w (A.tree ()) s A.start = Textbook.ind (· = (0 : Fin 8)) s := by
    have : differ (tab .closed void) (pairHosts spot) 0 s () ↔ s = (0 : Fin 8) :=
      ⟨fun u => by_contra fun n => u (congrArg (fun b => PMF.pure ((b, s), ())) (Bool.eq_false_iff.2 (mt (spot_iff s 0).1 n)).symm),
        fun u v => by simpa [spot, u] using congrArg (·.1.1) (pure_inj v)⟩
    simp [stop, A, Phases.Witness.caller, run, this, stopped, M, one, Textbook.ind]
    congr
  have p : (∑' s, spot.ω s * Textbook.ind (· = (0 : Fin 8)) s).toReal = 1 / 8 :=
    (Textbook.pr_eq _ _).symm.trans ((Textbook.Witness.pr_point (0 : Fin 8)).trans (by norm_num))
  refine ⟨holds F (by simp), xor_two, ?_, by simp [found_eq F, o, kind], ?_⟩
  · have v (b) : pr (Env.closed.law ((game spot b Bool).run A.shadow ())) (·.2 = true) =
        (∑' s, spot.ω s * Textbook.ind (spot.F b · 0 = true) s).toReal := by
      rw [law_game, Textbook.pr_eq, avg_bind]
      exact congrArg _ (tsum_congr fun s => congrArg _ ((Textbook.avg_map _ _ _).trans (avg_pure _ _)))
    refine (congrArg₂ (|· - ·|) (v false) (v true)).trans ?_
    have : (spot.F true · 0 = true) = (· = (0 : Fin 8)) := funext fun s => propext (spot_iff s 0)
    erw [this, p]; simp [spot, Textbook.ind]
  · simp only [found_eq F, o, r, kind, ← Finset.sum_mul, sum_grid, mul_zero, add_zero, if_true, one_mul]; exact p
end Vrf.Qrom.Damp.Witness

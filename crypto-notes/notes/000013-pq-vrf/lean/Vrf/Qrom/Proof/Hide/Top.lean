import Vrf.Qrom.Proof.Hide.Core
import Vrf.Qrom.Proof.Hide.Unread
import Vrf.Qrom.Proof.Plant.Top
import Quantum.Textbook.Proof.Hiding
import Quantum.Proof.HideGameBase
/-! # The hiding lemma: from each table to a mixture of tables

A weighted sum of chances is the mean of one program that draws first, so a linear bound on each table passes to a
mixture with no measurability. -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Function MeasureTheory
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono mean_add mean_le
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {E : Env Z V}

/-- F is the mean of some program on each table, and x its mean in E. -/
def Rep (E : Env Z V) (F : Table V → ℝ≥0∞) (x : ℝ≥0∞) : Prop :=
  ∃ (β : Type) (p : Prog Z V β) (φ : β → ℝ≥0∞), (∀ g, mean (fixed g p) φ = F g) ∧ mean (E.law p) φ = x
namespace Rep
variable {F F' : Table V → ℝ≥0∞} {x x' : ℝ≥0∞}
theorem prog (p : Prog Z V Prop) : Rep E (fun g => fixed g p True) (E.law p True) :=
  ⟨_, p, ind, fun _ => mean_ind_true _, mean_ind_true _⟩
theorem const (c : ℝ≥0∞) : Rep E (fun _ => c) c := ⟨Unit, .ret (), fun _ => c, fun _ => mean_const _ _, mean_const _ _⟩
theorem mul (c : ℝ≥0∞) (r : Rep E F x) : Rep E (fun g => c * F g) (c * x) :=
  let ⟨β, p, φ, a, b⟩ := r; ⟨β, p, fun y => c * φ y, fun g => by rw [mean_mul, a], by rw [mean_mul, b]⟩
theorem halves (u v : ℝ≥0∞) : mean (unif Bool) (fun b => 2 * cond b u v) = u + v := by
  rw [mean_mul, mean_unif]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, cond_true,
    Finset.sum_singleton, cond_false, Fintype.card_bool, Nat.cast_ofNat]
  exact ENNReal.mul_div_cancel (by simp) (by simp)
theorem add (r : Rep E F x) (r' : Rep E F' x') : Rep E (fun g => F g + F' g) (x + x') := by
  obtain ⟨β, p, φ, a, b⟩ := r
  obtain ⟨β', p', φ', a', b'⟩ := r'
  refine ⟨β ⊕ β', .draw (unif Bool) fun c => cond c (.inl <$> p) (.inr <$> p'), fun y => 2 * Sum.elim φ φ' y, fun g => ?_, ?_⟩
  · beta_reduce
    rw [fixed, mean_bind, ← halves, ← a, ← a']
    refine congrArg _ (funext fun c => ?_)
    cases c <;> simp only [cond, Law.map_eq, mean_fixed_bind, mean_fixed_ret, mean_mul, Sum.elim_inl, Sum.elim_inr]
  · rw [← halves, ← b, ← b']
    simp only [Env.law, lawWith, mean_bind, mean_map]
    rw [mean_comm]
    refine congrArg _ (funext fun c => ?_)
    cases c <;> simp only [cond, lawWith_map, mean_map, mean_mul, Sum.elim_inl, Sum.elim_inr]
theorem sum {ι : Type} (s : Finset ι) {F : ι → Table V → ℝ≥0∞} {x : ι → ℝ≥0∞} (r : ∀ i, Rep E (F i) (x i)) :
    Rep E (fun g => ∑ i ∈ s, F i g) (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (r i).add ih
theorem le (hE : Tabled E all) (r : Rep E F x) (r' : Rep E F' x') (h : ∀ g, F g ≤ F' g) : x ≤ x' := by
  obtain ⟨M⟩ := hE
  obtain ⟨β, p, φ, a, rfl⟩ := r
  obtain ⟨β', p', φ', a', rfl⟩ := r'
  refine (M.mean β p φ).trans_le ((lintegral_mono fun ω => ?_).trans (M.mean β' p' φ').ge)
  refine (Env.mean_law _ p φ).trans_le (le_trans (mean_mono _ fun s _ => ?_) (Env.mean_law _ p' φ').ge)
  obtain ⟨g, e⟩ := still_fixed (M.still ω) s
  rw [e, e, mean_map, mean_map]
  exact (a g).trans_le ((h g).trans (a' g).ge)
end Rep

namespace Games
variable (G : Games R V) {a o : Q → Bool}
/-- The hosts and the value of hit on a table. -/
def tabHost (g : Table V) (b : Bool) (x : Q) (s : G.σ) : PMF (R x × G.σ) := fixed g (G.host b x s)
def hits (g : Table V) (s : G.σ) (x : Q) : Prop := fixed g (G.hit s x) = .pure True
variable {G}
theorem hit_eq (ok : G.Ok a o) (g s x) : fixed g (G.hit s x) = .pure (G.hits g s x) := by
  have e := Hiding.Game.fixed_ev g _ (ok.2.1 s x)
  generalize Hiding.Game.ev g _ (ok.2.1 s x) = y at e
  rw [hits, e]
  exact congrArg _ (propext ⟨fun h => by rw [eq_true h], fun h => (Hiding.Game.pure_inj h).symm ▸ trivial⟩)
theorem on_still (ok : G.Ok a o) (g b) : Still a (G.tabHost g b) := fun x s hx => by
  obtain ⟨f, hf, e⟩ := ok.1 b x s hx
  exact ⟨_, by rw [tabHost, e, Hiding.Game.fixed_map', Hiding.Game.fixed_ev g f hf, PMF.pure_map]⟩
theorem on_agree (ok : G.Ok a o) (g s x) (h : (a x ∧ ¬ o x) ∨ ¬ G.hits g s x) : G.tabHost g true x s = G.tabHost g false x s :=
  ok.2.2 g x s (h.imp id fun n => by rw [hit_eq ok, eq_false n])
theorem on_watch (ok : G.Ok a o) (g) :
    (fun x u => fixed g (G.watch a x u)) = Stop.noting (G.tabHost g false) fun s x => ¬ a x ∧ G.hits g s x := by
  funext x u
  have e : G.watch a x u = (if a x then pure False else G.hit u.1 x).bind fun e =>
      (G.host false x u.1).bind fun r => .ret (r.1, r.2, u.2 ∨ e) := by
    unfold Games.watch; split <;> rfl
  have : fixed g (if a x then pure False else G.hit u.1 x) = .pure (¬ a x ∧ G.hits g u.1 x) := by
    split_ifs with h
    · simp only [h, not_true, false_and]; rfl
    · simp only [h, hit_eq ok]; simp
  rw [e, fixed_bind', this, PMF.pure_bind, fixed_bind']; rfl
/-- A run under the watch, then a test, on a table. -/
theorem watched (ok : G.Ok a o) (g) (p : Prog Q R α) (f : α × G.σ × Prop → Prog Z V Prop) :
    fixed g (G.start.bind fun s => (p.serve (G.watch a) (s, False)).bind f) True = mean (fixed g G.start) fun s =>
      Quantum.mean (Stop.noting (G.tabHost g false) fun s x => ¬ a x ∧ G.hits g s x) p (s, False) fun r => fixed g (f r) True := by
  simp only [← mean_ind_true, mean_fixed_bind, fixed_serve, on_watch ok]; rfl
theorem named (ok : G.Ok a o) {ε : ℝ} (hid : G.Hidden E a o ε) (h0 : 0 ≤ ε) (P : Prog Q R (Option Q)) :
    ∃ p : Prog Z V Prop, E.law p True ≤ .ofReal ε ∧ ∀ g, mean (fixed g G.start) (fun s => Quantum.mean
      (Stop.noting (G.tabHost g false) fun s x => ¬ a x ∧ G.hits g s x) P (s, False) (Stop.score a o (G.hits g))) ≤ fixed g p True := by
  rcases isEmpty_or_nonempty Q with e | ⟨⟨x₀⟩⟩
  · refine ⟨.ret False, ?_, fun g => le_trans (mean_le _ fun s _ => Quantum.mean_le _ _ _ fun y => ?_) zero_le⟩
    · rw [← mean_ind_true]; simp [Env.law, lawWith]
    · exact (ind_neg fun ⟨x, _⟩ => e.false x).le
  · refine ⟨_, (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) h0).2 (hid ((·.getD x₀) <$> P)), fun g => ?_⟩
    refine le_trans (mean_mono _ fun s _ => ?_) (watched ok g _ _).ge
    rw [Quantum.mean_map]
    refine Quantum.mean_mono _ _ _ fun y => ?_
    simp only [bind_eq, fixed_bind', hit_eq ok, PMF.pure_bind, ← mean_ind_true]
    refine le_trans (ind_mono ?_) (mean_pure _ _).ge
    rintro ⟨x, hx, u⟩
    rw [Option.mem_def.1 hx]; exact u
end Games

theorem hide : Hide := by
  rintro Q Z α R V G E p out a o j q d h ε h0 hE ok hid ⟨B, hB, same⟩
  let game (b) : Prog Z V Prop := G.start.bind fun s => (p.serve (G.host b) s).bind fun r => out r.1 r.2
  let evt : Prog Z V Prop := G.start.bind fun s => (p.serve (G.watch a) (s, False)).bind fun r => .ret r.2.2
  have atGame (g b) : fixed g (game b) True = mean (fixed g G.start) fun s =>
      Quantum.mean (G.tabHost g b) (B.shadow ()) s fun r => fixed g (out r.1 r.2) True := by
    simp only [game, ← mean_ind_true, mean_fixed_bind, fixed_serve, same _ _]; rfl
  have atEvt (g) : fixed g evt True = mean (fixed g G.start) fun s => Quantum.mean
      (Stop.noting (G.tabHost g false) fun s x => ¬ a x ∧ G.hits g s x) (B.shadow ()) (s, False) fun r => ind r.2.2 := by
    rw [Games.watched ok]
    simp only [Quantum.mean, same _ _, ← mean_ind_true, mean_fixed_ret]
  choose nc c1 c2 using fun i => Games.named ok hid h0 (Hiding.atCall o some (B.tree ()) B.start i)
  choose ns s1 s2 using fun i k => Games.named ok hid h0 (Hiding.atSlot (Stop.pick o · k) (B.tree ()) B.start i)
  set P := fun b => G.chance E b p out
  set β := G.event E a p
  have P0 (b) : 0 ≤ P b := ENNReal.toReal_nonneg
  have P1 (b) : P b ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one _ _).trans ENNReal.ofReal_one.ge)
  have β0 : 0 ≤ β := ENNReal.toReal_nonneg
  have key {K L x y x' y' : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
      (leaf : Textbook.Leaf B.S (.ofReal K) (.ofReal L) (.ofReal x) (.ofReal y) (.ofReal x') (.ofReal y')) (e : Bool) :
      P e + (x + y) ≤ K * (P (!e) + (h * ε + β)) + (x' + y') + d * (4 * L * (j * q * ε)) := by
    refine Textbook.limit (by positivity) fun c hc => ?_
    have all := Rep.le hE ((Rep.prog (game e)).add (.const (.ofReal x + .ofReal y)))
      ((((Rep.prog (game !e)).add ((Rep.sum (Finset.range h) fun i => .prog (nc i)).add (.prog evt))).mul (.ofReal K)).add
        (.const (.ofReal x' + .ofReal y')) |>.add (((Rep.sum (Finset.range q) fun i => Rep.sum (Finset.range j) fun k =>
          .prog (ns i k)).mul (.ofReal (4 * (c + d)))).mul (.ofReal L))) fun g => by
      rw [atGame, atGame, atEvt, ← mean_add_const]
      refine (mean_mono _ fun s _ => Stop.perState leaf (Games.on_still ok g) (Games.on_agree ok g) (hB.2 ()) hB.1
        (fun _ => PMF.coe_le_one _ _) e s hc).trans ?_
      simp only [mean_add, mean_mul, mean_sum, mean_const]
      gcongr
      exacts [le_rfl, c2 _ g, le_rfl, s2 _ _ g]
    have u (b) : E.law (game b) True = .ofReal (P b) := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
    have v : E.law evt True = .ofReal β := (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
    have t1 : ∑ i ∈ Finset.range h, E.law (nc i) True ≤ .ofReal (h * ε) :=
      (Finset.sum_le_sum fun i _ => c1 i).trans (by simp [ENNReal.ofReal_mul])
    have t2 : ∑ i ∈ Finset.range q, ∑ k ∈ Finset.range j, E.law (ns i k) True ≤ .ofReal (j * q * ε) :=
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => s1 i k).trans (by
        rw [mul_comm (j : ℝ), mul_assoc]; simp [ENNReal.ofReal_mul])
    rw [u, u, v] at all
    have all' := all.trans (add_le_add (add_le_add_left (mul_le_mul_right (add_le_add_right (add_le_add_left t1 _) _) _) _)
      (mul_le_mul_right (mul_le_mul_right t2 _) _))
    have := P0 e; have := P0 (!e)
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at all'
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 all').trans (le_of_eq (by ring))
  have r : √(4 * (j * q * d * ε)) = 2 * √(j * q * d * ε) := by
    rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have root (e : Bool) : √(P e) ≤ √(P (!e) + (h * ε + β)) + 2 * √(j * q * d * ε) := by
    rw [← r]
    refine sqrt_le_of_linear (add_nonneg (P0 _) (by positivity)) (by positivity) fun t ht => ?_
    have := key (K := 1 + t) (L := 1 + 1 / t) (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl
      (by simpa only [ENNReal.ofReal_zero] using Textbook.leaf_root ht) e
    linarith
  have add (e : Bool) : P e - P (!e) ≤ 2 * √(j * q * d * ε) + (h * ε + β) := by
    have := Reset.le_of_all_t (a := P e - P (!e) - (h * ε + β)) (u := 1) (v := j * q * d * ε) zero_le_one (by positivity)
      fun t ht => by
        have := key (K := 1) (L := 1 / (4 * t)) (y := 1 / 2) (x' := 1 / 2 + t / 2) (y' := t / 2) zero_le_one (by positivity)
          le_rfl (by norm_num) (by positivity) (by positivity)
          (by simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_one] using Textbook.leaf_add ht) e
        have e : d * (4 * (1 / (4 * t)) * (j * q * ε)) = j * q * d * ε / t := by field_simp
        linarith
    rw [one_mul] at this; linarith
  have gap := abs_sub_le_iff.2 ⟨add true, add false⟩
  refine ⟨⟨gap, root true, root false⟩, ?_⟩
  rw [work_mul h0, Real.sqrt_sq (by positivity)]
  have s0 := Real.sqrt_nonneg (j * q * d * ε)
  by_cases one : h * ε ≤ 1
  · have : h * ε ≤ √(h * ε) := Real.le_sqrt_of_sq_le (by nlinarith [show 0 ≤ h * ε by positivity])
    exact gap.trans (by linarith)
  · have : 1 ≤ √(h * ε) := Real.one_le_sqrt.2 (not_le.1 one).le
    exact (abs_sub_le_iff.2 ⟨by linarith [P1 true, P0 false], by linarith [P1 false, P0 true]⟩ : |P true - P false| ≤ 1).trans
      (by linarith)
end Vrf.Qrom

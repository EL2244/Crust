import Vrf.Vole.AesHide.Proof.Weigh
import Vrf.Vole.AesHide.Proof.Good
import Vrf.Vole.AesHide.Proof.Counts
import Vrf.Math.Tables
/-! # The simulated run, weighted by its hidden cells, is below the real run -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G α σ : Type} {RG : G → Type} {E : Env G RG} {t : ℕ} {ω : Ω P}

theorem weight_append (a b : List (Cell P)) : weight (a ++ b) ω = weight a ω * weight b ω := by
  simp only [weight, List.map_append, List.prod_append, Nat.cast_mul, List.forall_mem_append, ind_and]; ac_rfl
theorem weight_hiddenAll (l : List (Made P)) : mean (hiddenAll l) (weight · ω) = (l.map (·.W ω)).prod := by
  induction l with
  | nil => simp [hiddenAll, weight]
  | cons m l ih => simp only [hiddenAll, mean_bind, mean_map, weight_append, mean_mul, ih, mean_mul_const, List.map_cons, List.prod_cons, Made.W]
/-- The weight of a state on tables. -/
def State.W (u : State P σ) (ω : Ω P) : ℝ≥0∞ := ind (¬ u.Stuck) * (u.ms.map (·.W ω)).prod
/-- Each simulated proof was made on these tables for a request that was served. -/
def State.From (u : State P σ) (ω : Ω P) : Prop := ∀ s m, (s, some m) ∈ u.made → (s, m.w) ∈ u.b.L ∧ P.R.Holds (say s) m.w ∧
  ∃ (x : Drawn P) (i : Fin (2 ^ 32)) (c : P.G.Chal), (faker P).found x.1 = some (i, c) ∧ m = Cipher.made ω s m.w x i c
theorem State.held {u : State P σ} (h : u.W ω ≠ 0) : ¬ u.Stuck ∧ ∀ s m, (s, some m) ∈ u.made → m.Held ω := by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h
  refine ⟨fun x => a (ind_neg (not_not.2 x)), fun s m hm => by_contra fun x => b (List.prod_eq_zero ?_)⟩
  exact List.mem_map.2 ⟨m, List.mem_filterMap.2 ⟨_, hm, rfl⟩, Made.W_eq_zero x⟩
theorem State.patched_eq {u : State P σ} (h : u.W ω ≠ 0) (z) : fixed (tab ω) (u.patched t z) = .pure (tab ω z) := by
  unfold State.patched
  rcases e : (system P t).set (u.sim t) z with _ | v
  · rfl
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some e
  obtain ⟨⟨s, m⟩, hm, rfl⟩ := List.mem_map.1 hy
  rcases m with _ | m
  · cases e
  obtain ⟨k, r, hh⟩ := (State.held h).2 s m hm
  obtain ⟨-, a, -, -, b⟩ := (cells_hold ω).1 hh
  refine congrArg PMF.pure ?_
  replace e : (faker P).install m.plan m.h z = some v := e
  rcases z with z | z | ⟨k, x⟩
  · cases z <;> first | cases e | skip
    simp only [faker, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; exact (b _).symm
  · cases e
  · simp only [faker, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e; exact congrArg (Core.both · x) a.symm
theorem State.check_mem {u : State P σ} {g s w π r} (h : r ∈ (fixed g (u.check t s w π)).support) :
    r.1 = π ∧ r.2.b = u.b.served s w π ∧ r.2.made = u.made := by
  rcases π with _ | π
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, rfl⟩
  · rw [State.check, fixed_map] at h
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨rfl, rfl, rfl⟩
theorem served_L (b : Both P σ) (s w π) : (b.served s w π).L = (s, w) :: b.L := by unfold Both.served; split <;> rfl
theorem mean_fake (s w) (φ : Option (Made P) → ℝ≥0∞) :
    mean (fixed (tab ω) (fake s w)) φ =
      mean (unif (Drawn P)) fun x => φ (((faker P).found x.1).map fun y => made ω s w x y.1 y.2) := by
  rw [fake, fixed_bind, Math.fixed_sample, mean_bind]
  refine mean_congr _ fun x _ => ?_
  rcases (faker P).found x.1 with _ | y
  · exact mean_pure _ _
  · simp only [fixed_map, mean_map, Option.map_some]
    exact (congrArg (mean · _) ((fixed_eq_val _ (p := rest s w x y.1 y.2) (noDraw_rest s w x y.1 y.2)).trans
      (congrArg _ (val_rest ω s w x y.1 y.2)))).trans (mean_pure _ _)
variable (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1))
include St ok ex gr
theorem step_le (c : Call P G) {u : State P E.σ} (fr : u.From ω) (F : Reply P RG c × State P E.σ → ℝ≥0∞)
    (ψ : Reply P RG c × Both P E.σ → ℝ≥0∞) (hF : ∀ r, r.2.From ω → F r ≤ r.2.W ω * ψ (r.1, r.2.b)) :
    mean (fixed (tab ω) (step E t c u)) F ≤ u.W ω * mean (realStep E t (tab ω) c u.b) ψ := by
  have chk (v : State P E.σ) (s w π) (fr : ∀ s' m, (s', some m) ∈ v.made → (s', m.w) ∈ (s, w) :: v.b.L ∧ P.R.Holds (say s') m.w ∧
      ∃ (x : Drawn P) (i : Fin (2 ^ 32)) (c : P.G.Chal), (faker P).found x.1 = some (i, c) ∧ m = made ω s' m.w x i c) (F : Option _ × State P E.σ → ℝ≥0∞)
      (ψ : Option (Proof (ops P)) × Both P E.σ → ℝ≥0∞)
      (hF : ∀ r, r.2.From ω → F r ≤ r.2.W ω * ψ (r.1, r.2.b)) :
      mean (fixed (tab ω) (v.check t s w π)) F ≤ v.W ω * ψ (π, v.b.served s w π) := mean_le _ fun r hr => by
    obtain ⟨a, b, c⟩ := State.check_mem hr
    refine (hF r fun s' m hm => by rw [b, served_L]; exact fr s' m (c ▸ hm)).trans_eq ?_
    rw [a, b]; simp only [State.W, State.ms, State.Stuck, c]
  cases c with
  | other x =>
    simp only [step, realStep, fixed_map, Math.fixed_sample, mean_map, ← mean_mul]
    exact mean_mono _ fun r _ => hF _ fr
  | hash z =>
    simp only [step, realStep, fixed_map, mean_map, mean_pure]
    by_cases h : u.W ω = 0
    · exact mean_le _ fun v _ => (hF _ fr).trans (mul_eq_zero_of_left h _).le |>.trans zero_le
    · rw [State.patched_eq h, mean_pure]; exact hF _ fr
  | prove s w =>
    simp only [step, realStep, mean_pure]
    split
    swap
    · exact (mean_pure _ _).trans_le (hF _ fr)
    rename_i ad
    split
    · rename_i y hy
      refine (chk u s w _ (fun s' m hm => (fr s' m hm).imp_left (.tail _)) F ψ hF).trans ?_
      by_cases h : u.W ω = 0
      · rw [h, zero_mul, zero_mul]
      obtain ⟨s', m⟩ := y
      obtain rfl : s' = s := of_decide_eq_true (List.find?_some (p := fun y : P.St × Option (Made P) => decide (y.1 = s)) hy)
      have hm := List.mem_of_find?_eq_some hy
      rcases m with _ | m
      · exact ((State.held h).1 ⟨_, hm, rfl⟩).elim
      obtain ⟨a, b, x, i, c, f, e⟩ := fr _ m hm
      obtain rfl : m.w = w := congrArg Prod.snd (ad.2 trivial _ a (.inl rfl))
      obtain ⟨k, r, hh⟩ := (State.held h).2 _ m hm
      rw [e] at hh
      rw [held St ok ex gr b f hh, ← e]; rfl
    · rw [fixed_bind, mean_bind, mean_fake]
      refine le_trans (mean_mono _ fun x _ => ?_) ((mean_mul _ _ _).trans_le (mul_le_of_le_one_right' (weigh (ω := ω) St ok ex gr ad.1)))
      refine (chk _ s w _ (fun s' m hm => ?_) F ψ hF).trans ?_
      · rcases List.mem_cons.1 hm with e | hm
        · obtain ⟨rfl, e⟩ := Prod.mk.inj e
          obtain ⟨y, f, rfl⟩ := Option.map_eq_some_iff.1 e.symm
          exact ⟨.head _, ad.1, x, y.1, y.2, f, rfl⟩
        · exact (fr s' m hm).imp_left (.tail _)
      rcases f : (faker P).found x.1 with _ | y
      · rw [State.W, ind_neg (not_not.2 ⟨_, .head _, rfl⟩), zero_mul, zero_mul]; exact zero_le
      by_cases hh : (made ω s w x y.1 y.2).Held ω
      · obtain ⟨k, r, hh⟩ := hh
        rw [held St ok ex gr ad.1 f hh]
        simp only [State.W, State.ms, State.Stuck, Option.map_some, List.filterMap_cons, List.map_cons, List.prod_cons,
          List.exists_mem_cons_iff, reduceCtorEq, false_or, Option.elim_some]
        exact le_of_eq (by ac_rfl)
      · simp only [State.W, State.ms, Option.map_some, List.filterMap_cons, List.map_cons, List.prod_cons, Made.W_eq_zero hh,
          zero_mul, mul_zero, zero_le]
theorem run_le (B : Adv P RG α) {u : State P E.σ} (fr : u.From ω) (φ : α × Both P E.σ → ℝ≥0∞) :
    mean (fixed (tab ω) (B.serve (step E t) u)) (fun r => r.2.W ω * φ (r.1, r.2.b)) ≤
      u.W ω * mean (lawWith (realStep E t (tab ω)) B u.b) φ := by
  induction B generalizing u with
  | ret a => exact (mean_pure _ _).trans_le (by simp [lawWith])
  | draw l k ih =>
    refine (mean_bind ..).trans_le ?_
    rw [lawWith, mean_bind, ← mean_mul]
    exact mean_mono _ fun b _ => ih b fr
  | ask c k ih =>
    refine ((congrArg (mean · _) (fixed_bind _ (step E t c u) _)).trans (mean_bind ..)).trans_le ?_
    rw [lawWith, mean_bind]
    exact step_le St ok ex gr c fr _ _ fun r fr' => ih r.1 fr'
end Vrf.Vole.Cipher

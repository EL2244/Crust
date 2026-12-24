import Vrf.Qrom.Proof.Normal.ProbeTree
/-! # The hybrid bound with one measured query -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Common Quantum Quantum.Reset Quantum.Puncture Matrix
open Quantum.Textbook (M pr pr_nonneg leaf_add limit)
open scoped ENNReal

section Tables
variable {G β ε : Type} {RG : G → Type} {E : (y : G) → ε → PMF (RG y × ε)} {a : G → Bool}
/-- The table that the host holds in the state e. -/
def tableAt (E : (y : G) → ε → PMF (RG y × ε)) (e : ε) (y : G) : RG y := (E y e).support_nonempty.some.1
theorem law_tableAt (hs : Still a E) {f : Prog G RG β} {k} (u : Law.Plain a f k) (e) :
    lawWith E f e = (fixed (tableAt E e) f).map (·, e) := by
  induction f generalizing k with
  | ret b => exact (PMF.pure_map (·, e) b).symm
  | draw p f ih => exact u.elim
  | ask y f ih =>
    obtain ⟨r, er⟩ := hs y e u.1
    have : (E y e).support_nonempty.some = (r, e) := by
      have := (E y e).support_nonempty.some_mem
      generalize (E y e).support_nonempty.some = z at this
      rw [er] at this; exact (PMF.mem_support_pure_iff _ _).1 this
    rw [lawWith, er, PMF.pure_bind, fixed, tableAt, this]; exact ih r (u.2.2 r)
end Tables
theorem gap_real {g T : ℝ} (d : ℕ) (h1 : g ≤ 1) (hT : 0 ≤ T) (key : ∀ t > (0 : ℝ), ∀ x > (0 : ℝ), g ≤ t + max 1 ((x + d) / t) * T) :
    (d = 0 → g ≤ T ∧ g ≤ √T) ∧ (1 ≤ d → g ≤ 2 * √(d * T)) := by
  refine ⟨fun z => ?_, fun p => ?_⟩
  · have : g ≤ T := le_of_forall_pos_le_add fun t ht => by
      have := key t ht t ht
      rw [z, Nat.cast_zero, add_zero, div_self ht.ne', max_self] at this; linarith
    refine ⟨this, ?_⟩
    by_cases b : T ≤ 1
    · exact this.trans (Real.le_sqrt_of_sq_le (by nlinarith))
    · exact h1.trans (Real.one_le_sqrt.2 (by linarith))
  · have p' : (1 : ℝ) ≤ d := by exact_mod_cast p
    have := le_of_all_t (a := g) (u := 1) (v := d * T) zero_le_one (by positivity) fun t ht => by
      by_cases b : t ≤ d
      · have := limit (x := g) (y := t) (z := T / t) (d := d) (by positivity) fun x hx => by
          have := key t ht x hx
          rw [max_eq_right ((le_div_iff₀ ht).2 (by linarith))] at this
          exact this.trans (le_of_eq (by ring))
        exact this.trans (le_of_eq (by ring))
      · have : 0 ≤ d * T / t := by positivity
        linarith
    rwa [one_mul] at this

variable {I Q α I' Q' α' β : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
theorem meets_prober (F : A.Meets c (Law.Plain o · 1) q d n) (hp : Law.Pointwise o (Sum.elim a fun _ => true) k L.host) (N) :
    (prober L A c N).Meets (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · k) q d 0 :=
  ⟨F.1, fun _ _ _ => caps_after_none fun y => caps_probe _ c (F.2 y.1) (served hp) _ _⟩
variable {h : Host L} {w : Q → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool} {m : ℕ}
/-- The prober, and then the test. -/
abbrev tested (A : Attacker I Q R α) (i : I') (c : Q → Bool) (N : ℕ) (w : Q → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) Bool) :=
  (prober L A c N).shadow i >>= fun r => r.elim (pure false) fun y => w y.1 y.2
theorem linear (F : Puncture.Fits L E A o c a k q d n) (tw : Damp.Twin L h o a k) (hw : ∀ x s, Law.Plain (Sum.elim a fun _ => true) (w x s) m)
    (hd : ∀ g x s, o x → fixed g (L.host x s) ≠ fixed g (h x s) → c x ∧ fixed g (w x s) = .pure true) {N} (hN : q + n ≤ N) (P) :
    ∀ t > (0 : ℝ), ∀ x > (0 : ℝ), Damp.gap L E i A h P ≤ t + max 1 ((x + d) / t) * (N * pr (E.law (aside L.ν (tested A i c N w))) (· = true)) := by
  intro t ht x hx
  have H (b : Bool) : Law.Pointwise o (Sum.elim a fun _ => true) k (cond b h L.host) := by cases b; exacts [F.pointwise, tw.1]
  have aux (X lo hi B S : ℝ≥0∞) (le : hi + lo ≤ S) : X + lo + B + .ofReal (1 / (4 * t)) * (.ofReal (4 * (x + d)) * hi) ≤
      X + .ofReal (max 1 ((x + d) / t)) * S + B := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show 1 / (4 * t) * (4 * (x + d)) = (x + d) / t by field_simp]
    have := (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right 1 ((x + d) / t))) hi)
      (le_mul_of_one_le_left' (a := lo) (ENNReal.one_le_ofReal.2 (le_max_left 1 ((x + d) / t))))).trans
      ((mul_add ..).symm.trans_le (mul_le_mul_right le _))
    exact le_trans (le_of_eq (by ring)) (add_le_add_left (add_le_add_right this X) B)
  have one (s : Bool) : pr (E.law ((withHost L (cond s h L.host)).run A.shadow i)) P ≤ pr (E.law ((withHost L (cond (!s) h L.host)).run A.shadow i)) P +
      (t + max 1 ((x + d) / t) * (N * pr (E.law (aside L.ν (tested A i c N w))) (· = true))) := by
    let U : Term R' L.V := ⟨tested A i c N w, Textbook.ind (· = true)⟩
    have := F.lift3 (full A i (cond s h L.host) P) (full A i (cond (!s) h L.host) P) U U 1 (.ofReal (max 1 ((x + d) / t)) * N) 0
      (.ofReal (1 / 2)) (.ofReal (1 / 2 + t / 2) + .ofReal (t / 2)) fun E F g e => by
        let Φ (r : Option (Q × L.σ) × E.σ) : ℝ≥0∞ :=
          mean (tab E g) (r.1.elim (pure false) fun y => w y.1 y.2) r.2 fun r => Textbook.ind (· = true) r.1
        have eU : N * U.at E g e = ∑' r, first L E i g e r * ∑ j ∈ Finset.range N,
            (probe L.host c (A.tree r.1.1) r.1.2 j).form (tab E g) (sure E g) Φ A.start r.2 := by
          rw [Textbook.wsum_sum, ← draw_sum, Term.at, Quantum.mean_bind]
          refine congrArg _ ((mean_eq_form (tab E g) (sure E g) Φ ((meets_prober F.counts F.pointwise N).2 i)
            (fun f e u => law_sure E F.still g u e) F.counts.1 e).trans ?_)
          simp only [prober, Tree.form, form_after]
        let J (b : Bool) := joined (cond b h L.host) (tab E g)
        have hb (u : L.σ × E.σ) (y) (ne : J true y u ≠ J false y u) : c y ∧ 1 ≤ Φ (some (y, u.1), u.2) := by
          have oy : o y := by
            by_contra z; exact ne (by simp only [J, joined, cond, tw.2 y _ z])
          have pl (b) : Law.Plain (Sum.elim a fun _ => true) (cond b h L.host y u.1) k := by
            obtain ⟨f, p, e⟩ := H b y u.1 oy; rw [e]; exact (plain_map _).2 p
          obtain ⟨cy, ew⟩ := hd (tableAt (tab E g) u.2) y u.1 oy fun z => ne (by
            simp only [J, joined, law_tableAt (still_tab E F.still g) (pl _)]; simp only [cond, z])
          refine ⟨cy, ?_⟩
          simp only [Φ, Option.elim, Quantum.mean, law_tableAt (still_tab E F.still g) (hw _ _), ew, PMF.pure_map, tsum_pure_mul']
          simp [Textbook.ind]
        rw [at_full F (H s), at_full F (H !s), zero_mul, add_zero, one_mul, mul_assoc, eU, ← psum_const (first L E i g e) (.ofReal (1 / 2)),
          ← psum_const (first L E i g e) (.ofReal (1 / 2 + t / 2) + _)]
        simp only [← wsum_mul, ← wsum_add]
        refine wsum_le fun r _ => ?_
        have core := Stop.core (leaf_add ht) J (fun b => valued (cond b h L.host) (sure E g)) (bad := fun u y => J true y u ≠ J false y u)
          (hit := fun u f => valued h (sure E g) u f ≠ valued L.host (sure E g) u f) (fun _ _ => not_not.1) (fun _ _ => not_not.1)
          (φ := fun y => avg (lawWith (tab E g) (L.last y.1 y.2.1) y.2.2) fun r => Textbook.ind P r.1)
          (fun _ => Textbook.avg_le_one _ fun _ => Textbook.ind_le _ _) s (A.tree r.1.1) A.start A.start (r.1.2, r.2) x hx (F.counts.2 _)
        have wt := weights_probe L.host c (tab E g) (sure E g) hb (hit := fun u f => valued h (sure E g) u f ≠ valued L.host (sure E g) u f)
          (fun u f pf ne => by
            cases f with
            | ret b => exact (ne rfl).elim
            | draw p k => exact pf.elim
            | ask y k =>
              refine ⟨y, k, rfl, (hb u y fun z => ne ?_).2⟩
              have l (b) : lawWith (tab E g) (Prod.fst <$> (Prog.ask y k).serve (cond b h L.host) u.1) u.2 =
                  (J b y u).bind fun r => .pure (Skip.out (k r.1), r.2.2) := by
                rw [Prog.serve, Law.map_eq, Law.bind_assoc, lawWith_bind, show J b y u = PMF.map _ _ from rfl, PMF.bind_map]
                refine congrArg _ (funext fun r => ?_)
                have := pf.2.2 r.1.1
                cases hk : k r.1.1 with
                | ret b => simp only [Function.comp, hk]; rfl
                | draw p k => rw [hk] at this; exact this.elim
                | ask y k' => rw [hk] at this; exact absurd this.2.1 (by simp)
              have := (l true).trans ((congrArg (PMF.bind · _) z).trans (l false).symm)
              simp only [valued, sure]; simp only [cond] at this; simp only [this])
          (F.counts.2 r.1.1) hN A.start r.1.2 r.2
        simp only [Bool.cond_self, sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, M_start F, mul_one, one_mul, zero_mul] at core
        rw [form_joined, form_joined]
        refine core.trans (aux _ _ _ _ _ wt)
    rw [val_full F (H s), val_full F (H !s), val_pr, zero_mul, add_zero, one_mul, ← ENNReal.ofReal_natCast] at this
    have p1 := pr_nonneg (E.law ((withHost L (cond s h L.host)).run A.shadow i)) P
    have p2 := pr_nonneg (E.law ((withHost L (cond (!s) h L.host)).run A.shadow i)) P
    have p3 := pr_nonneg (E.law (aside L.ν (tested A i c N w))) (· = true)
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at this
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (one false), sub_le_iff_le_add'.2 (one true)⟩
theorem gap_le_one (P) : Damp.gap L E i A h P ≤ 1 := abs_sub_le_iff.2
  ⟨(sub_le_self _ (pr_nonneg _ _)).trans (pr_le_one _ _), (sub_le_self _ (pr_nonneg _ _)).trans (pr_le_one _ _)⟩
theorem probes : Probes := by
  intro _ _ _ _ _ _ _ _ L E i A o c a k q d n F mark
  refine ⟨meets_prober F.counts F.pointwise _, fun m N u j _ => ?_, fun h w m P tw hw hd => ?_⟩
  · refine (congrArg (Law.Calls _ · _) (skel_after _ _)).mpr ?_
    exact Law.calls_bind.2 ((Law.calls_bind.1 u).imp fun y _ u => calls_probe _ c _ _ _ u)
  intro p
  have p0 : 0 ≤ p := pr_nonneg _ _
  have T0 : 0 ≤ (q + n) * p := by positivity
  have key := gap_real d (gap_le_one P) (T := (q + n) * p) T0 (by exact_mod_cast linear (i := i) F tw hw hd le_rfl P)
  have two (y : ℝ) : 2 * √y = √(4 * y) := by
    rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  rcases Nat.eq_zero_or_pos d with rfl | pd
  · refine ⟨(key.1 rfl).2.trans_eq (by simp), ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | pn
    · have F' : Puncture.Fits L E A o c a k 0 0 0 := ⟨⟨F.counts.1, fun y => caps_flat c (F.counts.2 y)⟩, F.pointwise, F.tabled⟩
      have := (gap_real 0 (gap_le_one P) (by simp) (linear (i := i) F' tw hw hd le_rfl P)).1 rfl
      simpa using this.1
    · have : (1 : ℝ) ≤ n := by exact_mod_cast pn
      rw [two]; exact (key.1 rfl).2.trans (Real.sqrt_le_sqrt (by push_cast; nlinarith))
  · have n0 : 0 ≤ n * ((q + n) * p) := by positivity
    exact ⟨(key.2 pd).trans (by rw [two]; exact Real.sqrt_le_sqrt (by nlinarith)),
      (key.2 pd).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) zero_le_two)⟩
end Vrf.Qrom.Normal

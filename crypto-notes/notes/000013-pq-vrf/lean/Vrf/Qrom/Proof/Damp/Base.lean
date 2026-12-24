import Vrf.Qrom.Statement.Damp
import Quantum.Phases.Proof.Points
/-! # The finder's run on fixed tables, as a run on the attacker's own registers -/
noncomputable section
namespace Vrf.Qrom.Damp
open Classical Common Matrix Quantum Quantum.Reset Quantum.Puncture Quantum.Phases
open Quantum.Textbook (M M_op M_shift pr pr_nonneg measure_keeps)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-! ## One layer -/
section
variable (l : Finset (Fin S.K)) (v : Bool → S.X → S.V)
/-- The parts of a layer that are even and odd under the exchange of the two oracles. -/
def ev (ψ : S.Basis → ℂ) : S.Basis → ℂ := (1 / 2 : ℂ) • (shift l (v false) ψ + shift l (v true) ψ)
def od (ψ : S.Basis → ℂ) : S.Basis → ℂ := (1 / 2 : ℂ) • (shift l (v false) ψ - shift l (v true) ψ)
/-- The layer when the qubit has not changed, at w = 1 - 2 p. -/
def pass (w : ℝ) (ψ : S.Basis → ℂ) : S.Basis → ℂ := ev l v ψ + (w : ℂ) • od l v ψ
end
theorem two_bits {N : Type} [AddCommMonoid N] (F : Bits S → N) (hF : ∀ c, c ≠ allBits false → c ≠ allBits true → F c = 0) :
    ∑ c, F c = F (allBits false) + F (allBits true) := by
  rw [← Finset.sum_subset (Finset.subset_univ {allBits false, allBits true}) fun c _ h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact hF c h.1 h.2, Finset.sum_pair all_ne]
theorem turn_false (p : ℝ) (x : S.Basis → ℂ) :
    onBits (turn p) *ᵥ copy false x = ((√(1 - p) : ℝ) : ℂ) • copy false x + ((√p : ℝ) : ℂ) • copy true x := by
  have ne := all_ne (S := S)
  unfold copy; rw [onBits_copy, two_bits _ fun c a b => by simp [turn, a, b]]
  simp [turn, ne.symm]
theorem turn_true (p : ℝ) (x : S.Basis → ℂ) :
    onBits (turn p) *ᵥ copy true x = ((√p : ℝ) : ℂ) • copy false x - ((√(1 - p) : ℝ) : ℂ) • copy true x := by
  have ne := all_ne (S := S)
  unfold copy; rw [onBits_copy, two_bits _ fun c a b => by simp [turn, a, b]]
  simp [turn, ne.symm, sub_eq_add_neg]
theorem turn_keeps {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : ∑ _i : Fin (0 + 1), (onBits (S := S) (turn p))ᴴ * onBits (turn p) = 1 := by
  have ne := all_ne (S := S)
  have a : ((√p : ℝ) : ℂ) * (√p : ℝ) = p := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have b : ((√(1 - p) : ℝ) : ℂ) * (√(1 - p) : ℝ) = 1 - p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; rfl
  rw [Fin.sum_univ_one, onBits_conj, onBits_mul, ← onBits_one]
  congr 1
  ext c c'
  simp only [mul_apply, conjTranspose_apply]
  by_cases f : c = allBits false
  · subst f
    rw [two_bits _ fun x u v => by simp [turn, u, v]]
    by_cases f' : c' = allBits false
    · subst f'; simp [turn, ne.symm, a, b]
    by_cases t' : c' = allBits true
    · subst t'; simp [turn, ne.symm, ne]; ring
    · simp [turn, ne.symm, f', t', one_apply, Ne.symm f']
  by_cases t : c = allBits true
  · subst t
    rw [two_bits _ fun x u v => by simp [turn, u, v]]
    by_cases f' : c' = allBits false
    · subst f'; simp [turn, ne.symm]; ring
    by_cases t' : c' = allBits true
    · subst t'; simp [turn, ne.symm, a, b]
    · simp [turn, ne.symm, f', t', one_apply, Ne.symm t']
  · rw [Finset.sum_eq_single c (fun x _ u => by simp only [turn]; split_ifs <;> simp_all) (by simp)]
    simp [turn, f, t, one_apply]
theorem copy_add (b : Bool) (x y : S.Basis → ℂ) : copy b (x + y) = copy b x + copy b y := by
  funext z; simp only [copy, Unrolled.beside, Pi.add_apply]; split_ifs <;> simp
/-- Turn, answer, turn back: the bit 0 holds the pass, and the bit 1 the odd part. -/
theorem round {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : Finset (Fin S.K)) (w : (twin S).X → (twin S).V) (ψ : S.Basis → ℂ) :
    onBits (turn p) *ᵥ shift (S := twin S) l w (onBits (turn p) *ᵥ copy false ψ) =
      copy false (pass l (fun b x => w (tag x b)) (1 - 2 * p) ψ) +
        copy true (((2 * (√p * √(1 - p)) : ℝ) : ℂ) • od l (fun b x => w (tag x b)) ψ) := by
  have a : ((√p : ℝ) : ℂ) * (√p : ℝ) = p := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have b : ((√(1 - p) : ℝ) : ℂ) * (√(1 - p) : ℝ) = 1 - p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; rfl
  simp only [turn_false, turn_true, shift_add, shift_smul, shift_copy, mulVec_add, mulVec_smul, pass, ev, od, copy_add,
    copy_smul, copy_sub]
  generalize copy false (shift l (fun x => w (tag x false)) ψ) = x0, copy true (shift l (fun x => w (tag x false)) ψ) = x1,
    copy false (shift l (fun x => w (tag x true)) ψ) = y0, copy true (shift l (fun x => w (tag x true)) ψ) = y1
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (x0 z - y1 z) * b + y0 z * a + y1 z * b
theorem kept (x y : S.Basis → ℂ) :
    Weak.trial (S := twin S) 0 (fun z => (apart z).2 ≠ allBits false) 0 *ᵥ (copy false x + copy true y) = copy false x ∧
    Weak.trial (S := twin S) 0 (fun z => (apart z).2 ≠ allBits false) 1 *ᵥ (copy false x + copy true y) = copy true y := by
  have ne := all_ne (S := S)
  rw [Weak.trial_zero, Weak.trial_one]
  constructor <;> funext z <;> by_cases a : (apart z).2 = allBits false <;>
    simp [Weak.scale, cut, copy, Unrolled.beside, a, ne]

/-! ## Runs -/
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
/-- The hosts answer differently. -/
def differ (x : Q) (s : σ) (e : ε) : Prop := lawWith E (h false x s) e ≠ lawWith E (h true x s) e
abbrev both (f : S.X → Prog Q R S.V) (s : σ) (e : ε) : Bool → S.X → S.V := fun b => adds val (h b) f s e
/-- The mass of the leaves at the pass w. φ weighs the outputs, and none is a classical call at which the hosts differ. -/
def run (w : ℝ) (φ : Option β → ℝ≥0∞) : Tree S Q R α → σ → (S.Basis → ℂ) → ε → ℝ≥0∞
  | .ret a, s, ψ, e => ∑' r, lawWith E (fin a s) e r * (φ (some r.1) * M ψ)
  | .draw p k, s, ψ, e => ∑' b, p b * run w φ (k b) s ψ e
  | .ask x k, s, ψ, e => if differ E h x s e then φ none * M ψ else
      ∑' r, lawWith E (h false x s) e r * run w φ (k r.1.1) r.1.2 ψ r.2
  | .act _ op k, s, ψ, e => ∑ o, run w φ (k o) s (op o *ᵥ ψ) e
  | .layer l f k, s, ψ, e => run w φ k s (pass l (both val h f s e) w ψ) e
/-- The mass of the odd parts at the layers. -/
def wt (w : ℝ) : Tree S Q R α → σ → (S.Basis → ℂ) → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, s, ψ, e => ∑' b, p b * wt w (k b) s ψ e
  | .ask x k, s, ψ, e => if differ E h x s e then 0 else ∑' r, lawWith E (h false x s) e r * wt w (k r.1.1) r.1.2 ψ r.2
  | .act _ op k, s, ψ, e => ∑ o, wt w (k o) s (op o *ᵥ ψ) e
  | .layer l f k, s, ψ, e => M (od l (both val h f s e) ψ) + wt w k s (pass l (both val h f s e) w ψ) e
/-- The environment holds tables for the hosts' answers to oracle calls. -/
structure Tables (o : Q → Bool) : Prop where
  sure : ∀ b x s e, o x → ∃ r, lawWith E (h b x s) e = .pure ((r, s), e)
  same : ∀ x s, ¬ o x → h true x s = h false x s
  value : ∀ f f' e, lawWith E f e = lawWith E f' e → val e f = val e f'
variable {E val h} {o : Q → Bool}
theorem pure_inj {γ : Type} {a b : γ} (e : PMF.pure a = PMF.pure b) : a = b :=
  Set.singleton_injective (by simpa only [PMF.support_pure] using congrArg PMF.support e)
theorem law_pick (T : Tables E val h o) (s e) : ∀ L : List Q, (∀ x ∈ L, o x) →
    ∃ r, lawWith E (pick h s L) e = .pure (r, e) ∧ (∀ x ∈ r, x ∈ L ∧ differ E h x s e) ∧ ((∃ x ∈ L, differ E h x s e) → r ≠ none)
  | [], _ => ⟨none, rfl, by simp, by simp⟩
  | x :: L, hL => by
    obtain ⟨r0, e0⟩ := T.sure false x s e (hL x (by simp))
    obtain ⟨r1, e1⟩ := T.sure true x s e (hL x (by simp))
    obtain ⟨r, er, a, b⟩ := law_pick T s e L fun y hy => hL y (by simp [hy])
    have d : differ E h x s e ↔ r0 ≠ r1 := by
      rw [differ, e0, e1]; exact not_congr ⟨fun u => congrArg (·.1.1) (pure_inj u), fun u => by rw [u]⟩
    simp only [pick, bind_eq, lawWith_bind, e0, e1, PMF.pure_bind]
    by_cases c : r0 = r1
    · rw [if_pos c]
      refine ⟨r, er, fun y hy => ⟨by simp [(a y hy).1], (a y hy).2⟩, fun ⟨y, hy, u⟩ => b ⟨y, ?_, u⟩⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (d.1 u c).elim
      · exact hy
    · rw [if_neg c]
      exact ⟨some x, rfl, fun y hy => by cases hy; exact ⟨by simp, d.2 c⟩, fun _ => by simp⟩
theorem mem_points {l : Finset (Fin S.K)} {f : S.X → Prog Q R S.V} {z x} :
    x ∈ points l f z ↔ ∃ u ∈ l, ∃ k, f (z.1 u).1 = .ask x k := by
  simp only [points, List.mem_filterMap, Finset.mem_toList]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  cases f (z.1 u).1 with
  | ret _ => simp
  | draw _ _ => simp
  | ask y k => exact ⟨fun e => by cases e; exact ⟨k, rfl⟩, fun ⟨_, e⟩ => by cases e; rfl⟩
theorem marked {l : Finset (Fin S.K)} {f : S.X → Prog Q R S.V} (hf : ∀ x, Law.Plain o (f x) 1) (zs : List (twin S).Basis) :
    ∀ x ∈ zs.flatMap (points l f), o x := fun x hx => by
  obtain ⟨z, -, hz⟩ := List.mem_flatMap.1 hx
  obtain ⟨u, -, k, e⟩ := mem_points.1 hz
  have := hf (z.1 u).1; rw [e] at this; exact this.1
/-- A slot whose two values differ queries a point at which the hosts differ. -/
theorem differ_of (T : Tables E val h o) {f : Prog Q R S.V} (u : Law.Plain o f 1) {s e}
    (n : val e (Prod.fst <$> f.serve (h false) s) ≠ val e (Prod.fst <$> f.serve (h true) s)) :
    ∃ x k, f = .ask x k ∧ differ E h x s e := by
  cases f with
  | ret b => exact (n rfl).elim
  | draw p k => exact u.elim
  | ask x k =>
    refine ⟨x, k, rfl, fun c => n (T.value _ _ _ ?_)⟩
    simp only [lawWith_map, Prog.serve, lawWith_bind, c]
    congr 2; funext r
    have := u.2.2 r.1.1
    cases hk : k r.1.1 with
    | ret b => rfl
    | draw p k => rw [hk] at this; exact this.elim
    | ask y k' => rw [hk] at this; exact absurd this.2.1 (by simp)
/-- The weight of a find in a layer (true) or at a classical call. -/
def finds (c : Bool → ℝ≥0∞) : Option (Bool × Q × σ) → ℝ≥0∞ | none => 0 | some y => c y.1
/-- The weight on classical calls at which the hosts differ. -/
def stopped : Option β → ℝ≥0∞ | none => 1 | some _ => 0
theorem measure_apply (n) (ψ : S.Basis → ℂ) (z) :
    (Textbook.measure S n *ᵥ ψ) z = if (Fintype.equivFin S.Basis z).castSucc = n then ψ z else 0 := by
  rw [Textbook.measure, mulVec_diagonal]; split_ifs <;> simp
theorem found (T : Tables E val h o) {l : Finset (Fin S.K)} {f : S.X → Prog Q R S.V} (hf : ∀ x, Law.Plain o (f x) 1) (s e c) (a : ℂ) (ψ) :
    ∑ n, fm (S := twin S) E val (after (pick h s ((Finset.univ.filter fun z => (Fintype.equivFin _ z).castSucc = n).toList.flatMap
      (points l f))) fun r => .ret (r.map (true, ·, s))) (finds c)
        (Textbook.measure (twin S) n *ᵥ copy true (a • od l (both val h f s e) ψ)) e = c true * M (a • od l (both val h f s e) ψ) := by
  rw [M, ← Unrolled.mass_beside apart (allBits true), ← M, ← M_op measure_keeps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨r, er, -, b⟩ := law_pick T s e _ (marked (l := l) hf (Finset.univ.filter fun z => (Fintype.equivFin _ z).castSucc = n).toList)
  rw [fm_after, er, tsum_pure_mul', fm_ret]
  cases r with
  | some x => rfl
  | none =>
    have : Textbook.measure (twin S) n *ᵥ copy true (a • od l (both val h f s e) ψ) = 0 := funext fun z => by
      rw [measure_apply, copy, Unrolled.beside]; split_ifs with u v
      · have : shift l (both val h f s e false) ψ (apart z).1 = shift l (both val h f s e true) ψ (apart z).1 :=
          shift_apply_congr l _ ψ fun i hi => by_contra fun ne => by
            obtain ⟨x, k, ex, dx⟩ := differ_of T (hf _) ne
            exact b ⟨x, List.mem_flatMap.2 ⟨z, by simpa using u, mem_points.2 ⟨i, hi, k, ex⟩⟩, dx⟩ rfl
        simp [od, this]
      all_goals simp
    erw [this]; simp [M]
/-- The finder's chances on tables. No premise on the group is needed here. -/
theorem fm_damp (T : Tables E val h o) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : Bool → ℝ≥0∞) {t : Tree S Q R α} {m q d n}
    (ht : t.Caps m (Law.Plain o · 1) q d n) (s ψ e) :
    fm (S := twin S) E val (damp h o p t s) (finds c) (copy false ψ) e =
      c false * run E val h fin (1 - 2 * p) stopped t s ψ e + c true * (.ofReal (1 - (1 - 2 * p) ^ 2) * wt E val h (1 - 2 * p) t s ψ e) := by
  have mc (x : S.Basis → ℂ) : M (copy false x) = M x := congrArg ENNReal.ofReal (Unrolled.mass_beside apart _ x)
  induction t generalizing s ψ e q d n with
  | ret a => simp [damp, run, wt, fm_ret, finds, stopped]
  | draw ω k ih =>
    simp only [damp, run, wt, fm_draw, ← wsum_mul, ← wsum_add]
    exact tsum_support_congr ω fun b hb => ih b (ht b hb) s ψ e
  | ask x k ih =>
    simp only [damp, run, wt, fm_after]
    by_cases ox : o x
    · obtain ⟨r0, e0⟩ := T.sure false x s e ox
      obtain ⟨r1, e1⟩ := T.sure true x s e ox
      have df : differ E h x s e ↔ r0 ≠ r1 := by
        rw [differ, e0, e1]; exact not_congr ⟨fun u => congrArg (·.1.1) (pure_inj u), fun u => by rw [u]⟩
      simp only [if_pos ox, e0, tsum_pure_mul', fm_after, e1, df]
      by_cases u : r0 = r1
      · simp only [u, if_true, ne_eq, not_true, if_false]; exact ih _ (ht.2 _) _ _ _
      · simp [u, fm_ret, finds, stopped, mc]
    · have : ¬ differ E h x s e := by simp [differ, T.same x s ox]
      simp only [if_neg ox, if_neg this, ← wsum_mul, ← wsum_add]
      exact tsum_congr fun r => congrArg _ (ih _ (ht.2 _) _ _ _)
  | act m op k ih =>
    simp only [damp, run, wt, fm_act, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [copy, Unrolled.widen_mulVec]; exact ih i (ht.2 i) _ _ _
  | layer l f k ih =>
    rw [damp, fm_act, Fin.sum_univ_one, fm_layer, fm_act, Fin.sum_univ_one, round h0 h1, fm_act, Fin.sum_univ_two, (kept _ _).1,
      (kept _ _).2, run, wt]
    have e2 : M (((2 * (√p * √(1 - p)) : ℝ) : ℂ) • od l (both val h f s e) ψ) =
        .ofReal (1 - (1 - 2 * p) ^ 2) * M (od l (both val h f s e) ψ) := by
      rw [M, M, mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (by nlinarith)]
      congr 2
      rw [mul_pow, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]; ring
    refine (congrArg₂ (· + ·) (ih ht.2.2.2 s (pass l (both val h f s e) (1 - 2 * p) ψ) e) ((found T ht.1 s e c _ ψ).trans (congrArg _ e2))).trans ?_
    ring
end Vrf.Qrom.Damp

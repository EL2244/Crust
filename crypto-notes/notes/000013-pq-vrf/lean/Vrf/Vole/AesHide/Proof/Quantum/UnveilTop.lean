import Vrf.Vole.AesHide.Proof.Quantum.Unveil
/-! # The claims of Statement/Unveil.lean -/
noncomputable section
namespace Vrf.Vole.Cipher
open Quantum hiding mean mean_bind mean_map
open Classical Common Nizk Function Quantum.Puncture Quantum.Textbook Qrom
open scoped ENNReal
variable {P : Params} {G α : Type} {RG : G → Type}

theorem plain_left {p : Finder P RG α} {k} (h : Law.Plain wide p k) :
    Law.Plain (Sum.elim wide fun _ : Empty => true) (Core.left p : Prog _ (Two (Checked P RG) fun _ => Unit) α) k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact h.elim
  | ask c f ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem pointwise_cloak (b) : Law.Pointwise oracle (Sum.elim wide fun _ : Empty => true) 2 (cloak (P := P) (RG := RG) b) := by
  intro c u hc
  have one (c : Asked P G) (h : wide (.inl c)) (k) : Law.Plain wide (pass (RG := RG) c) (k + 1) := ⟨h, by omega, fun _ => trivial⟩
  rcases c with c | (z | z) | s
  · exact ⟨_, plain_left (one _ rfl 1), rfl⟩
  · cases z <;> try exact ⟨_, plain_left (one _ rfl 1), rfl⟩
    next s =>
      refine ⟨_, plain_left (k := 2) ?_, via_map ..⟩
      split; · exact one _ rfl 1
      split
      · refine ⟨rfl, by omega, fun r => ?_⟩
        cases r; exacts [trivial, one _ rfl 0]
      · trivial
  · exact ⟨_, plain_left (one _ rfl 1), rfl⟩
  · cases hc
theorem plain_probe (L) (c : Asked P G) : Law.Plain wide (probe (RG := RG) L c) 1 := by
  unfold probe; cases early L c; exacts [trivial, ⟨rfl, by omega, fun _ => trivial⟩]
theorem fixed_probe (g : Table (Checked P RG)) (L c) : fixed g (probe L c) = .pure (decide (Hits g L c)) := by
  unfold probe Hits
  cases early L c <;> simp [check]
variable [Fintype P.St] {A : Foe P RG} {q d h n : ℕ} (hA : A.Meets hashing (Law.Plain oracle · 1) q d h)
include hA in
theorem damp_table (g : Table (Checked P RG)) {J : ℕ} (xor : ∀ v : A.S.V, v + v = 0) (hJ : Real.log d ≤ J) :
    |(fixed g ((cloaked true).run (fun _ => A.shadow ()) ()) True).toReal - (fixed g ((cloaked false).run (fun _ => A.shadow ()) ()) True).toReal| ≤
      (2 + Real.log d) * √((fixed g (damper A d J) True).toReal) := by
  have fits : Puncture.Fits (cloaked false) (.fixed g) A oracle hashing wide 2 q d h := ⟨hA, pointwise_cloak false, Lifting.tabled_fixed _ _⟩
  have tw : Damp.Twin (cloaked (P := P) (RG := RG) false) (cloak true) oracle wide 2 :=
    ⟨pointwise_cloak true, fun c u hc => by cases c <;> first | rfl | exact (hc rfl).elim⟩
  have a := (Damp.main.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ fits _ J id tw xor hJ).2
  have b := Damp.main.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ fits _ d J (fun c u => Core.left (probe u.2 c)) 1 tw
    (fun c u => plain_left (plain_probe ..)) fun g' c u _ ne => by
      obtain ⟨g'', rfl⟩ : ∃ g'', g' = Math.join g'' fun _ => () :=
        ⟨fun c => g' (.inl c), funext fun c => by rcases c with c | c; exacts [rfl, c.elim]⟩
      refine (Math.fixed_via _ _ g'' (fun _ => rfl) _).trans ((fixed_probe ..).trans (congrArg _ (decide_eq_true ?_)))
      by_contra e
      exact ne ((fixed_cloak ..).trans (.trans (by rw [ansAt_off _ _ e]) (fixed_cloak ..).symm))
  rw [← b] at a
  unfold Damp.gap at a
  simp only [Lifting.law_fixed, pr_map, PMF.map_id] at a
  rw [abs_sub_comm, damper, fixed_map]
  exact a
variable [Fintype (Pt P)] {E : Env G RG} (hE : Math.Steady E) {wit : Wits (S := P.S) P.R RG} (hw : ∀ s, NoDraw (wit s))
include hA hE hw in
theorem damp_world {J : ℕ} (xor : ∀ v : A.S.V, v + v = 0) (hJ : Real.log d ≤ J) :
    |(Core.beside E (ideal P)).Pr ((A.shadow ()).via (proving wit (ops P).prove)) - veilPr E wit (guarded (A.shadow ()))| ≤
      (2 + Real.log d) * √(realPr E wit (damper A d J)) := by
  set c : ℝ := 2 + Real.log d
  have hc : 0 ≤ c := add_nonneg zero_le_two (Real.log_natCast_nonneg d)
  have root (x : ℝ) : c * √x = √(c ^ 2 * x) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
  rw [plain_eq hE hw, root, ← add_zero √_]
  refine le_root (mul_nonneg (by positivity) (Env.pr_nonneg ..)) fun t ht => ?_
  have one (a : ℝ) (ha : |a| = 1) := (steady_world hE).three
    (p₁ := (lower wit ((cloaked true).run (fun _ => A.shadow ()) ())).via (proving wit (ops P).prove))
    (p₂ := (veiled (lower wit (guarded (A.shadow ())))).via (proving wit (ops P).prove))
    (p₃ := (lower wit (damper A d J)).via (proving wit (ops P).prove)) (a₁ := a) (a₂ := -a) (a₃ := -(c ^ 2 / (2 * t))) (c := t / 2)
    fun g₀ => by
      have k := damp_table hA (checkedAt wit g₀) xor hJ
      have e : fixed g₀ ((veiled (lower wit (guarded (A.shadow ())))).via (proving wit (ops P).prove)) =
          fixed (checkedAt wit g₀) ((cloaked false).run (fun _ => A.shadow ()) ()) := by
        rw [fixed_veiled hw, fixed_cloaked]
        exact congrArg _ (funext fun T => by rw [guarded, lawWith_map, PMF.map_comp, ← shade_guarded]; rfl)
      simp only [Math.fixed_pr, fixed_real hw, e]
      rw [root] at k
      replace k := k.trans (root_le (mul_nonneg (by positivity) ENNReal.toReal_nonneg) ht)
      rw [mul_div_right_comm, ← one_mul |_|, ← ha, ← abs_mul] at k
      linarith [le_abs_self _ |>.trans k]
  have a := one 1 abs_one; have b := one (-1) (by simp)
  rw [mul_div_right_comm, abs_le]
  constructor <;> simp only [veilPr, realPr] <;> linarith

omit [Fintype (Pt P)] in
theorem then_named {B : Finder P RG (Option (Set (Asked P G) × List P.St))} (c : Counted wide hashed' 1 q d h B) (m : Law.Calls asked' B n) :
    Counted wide hashed' 1 q d h (B >>= named) ∧ Law.Calls asked' (B >>= named) n := by
  have free {o : Chk P G → Bool} (ho : ∀ s, o (.inr s) = false) (r) : Law.Calls o (named (RG := RG) r) 0 :=
    lawCalls_map _ (lawCalls_mono (calls_all (o := o) (f := check) (a := 0) fun s => (Prog.Calls.call (o := o) _).mono (by rw [ho]; rfl)).law (by simp))
  exact ⟨((counting.2.1 _ _ _ B _ _).2 _ _ _ _ c).2.2.1 _ named 0 (free fun _ => rfl), lawCalls_bind m (free fun _ => rfl)⟩
omit [Fintype P.St] [Fintype (Pt P)] in
include hA in
theorem guarded_counts [∀ g, Nonempty (RG g)] (hn : Law.Calls asking (A.tree ()).skel n) :
    Counted wide hashed' 1 q d h (guarded (A.shadow ())) ∧ Law.Calls asked' (guarded (A.shadow ())) n := by
  have rd {β : Type} {o : Asked P G → Bool} {f : Prog (Asked P G) (Told P RG) β} {j} (u : Law.Plain oracle f j) : Reads oracle o f j := by
    induction f generalizing j with
    | ret => trivial
    | draw => exact u.elim
    | ask c k ih => exact ⟨u.1, (Bool.toNat_le _).trans u.2.1, fun r => reads_mono (ih r (u.2.2 r)) (by have := Bool.toNat_le (o c); omega)⟩
  have no {β : Type} {f : Prog (Asked P G) (Told P RG) β} {j} (u : Law.Plain oracle f j) : Law.Calls asking f 0 := by
    induction f generalizing j with
    | ret => trivial
    | draw => exact u.elim
    | ask c k ih =>
      refine ⟨?_, fun r => lawCalls_mono (ih r (u.2.2 r)) (Nat.zero_le _)⟩
      have := u.1
      cases c <;> first | rfl | cases this
  have m : Law.Calls asking (A.shadow ()) n := calls_shadow_skel (hA.2 ()) (fun _ u => no u) hn _
  have ne : ∀ c : Asked P G, Nonempty (Told P RG c) := fun c => by rcases c with c | c | c <;> infer_instance
  refine ⟨?_, lawCalls_map _ (calls_serve_le (fun c l => lawCalls_mono (calls_guard onAsks c l) (by simp)) m _)⟩
  have played : Played oracle hashing 1 q d h A.shadow := ⟨A, ⟨hA.1, fun i => (hA.2 i).mono (fun _ => rd) le_rfl le_rfl le_rfl⟩, fun _ => .refl _⟩
  have := playing.2.1 Unit Unit _ _ Prop Prop _ _ _ ⟨_, fun _ => pure ((), []), guard (P := P) (RG := RG), fun a _ => pure a⟩ _ _ wide hashed'
    1 q d h 1 0 (0 * n) 0 played (fun
      | .other g, s, _ => ⟨pass (.other g), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨pass (.hash z), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩)
    (fun _ => Lifting.own_of_calls (m := asking) (by rintro (x | x | x) hx <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s u, l, _ => lawCalls_mono (calls_guard onHashes (.prove s u) l) (by simp [hashing])
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) m _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [show 0 + 0 * n + 0 + 1 * h = h by ring] at this
  exact this
/-- QuantumHides for finders. -/
theorem veil_sim (H : QuantumHides) [∀ g, Nonempty (RG g)] {ν} (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (hν : 0 < ν)
    (hE : Math.Steady E) (hv : wit.Valid) (off : ∀ s, Leaves (fun y => ∀ x ∈ y, x.1 ∘ .inl ≠ 0 ∧ x.1 ∘ .inl ≠ num 1) (wit s))
    {B : Finder P RG Prop} (c : Counted wide hashed' 1 q d h B ∧ Law.Calls asked' B n) :
    |veilPr E wit B - (Core.beside E (ideal P)).Pr ((served ν B).via (replies wit))| ≤
      quantumErr P ν n (Core.work q d (h + n * npHide P : ℕ)) := by
  have := H P ν G RG E wit _ 1 q d h n ok ex gr hν hE hv off (plays_lower (fun s => (hv s).1) c.1 c.2)
  dsimp only at this
  rwa [(steady_world hE).eq fun g => fixed_served (fun s => (hv s).1) g ν B, Nat.cast_one, one_mul] at this
theorem unveils (H : QuantumHides) : Unveils := fun P _ _ ν G RG _ E wit A q d h n ok ex gr hν hE hv off hA hn => by
  have a := world_root hE (fun s => (hv s).1) (A.shadow ()) (spy A >>= named) (pure True) (c := 4 * d + 1) (c' := 0) (by positivity) fun g T => by
    simpa only [zero_mul, add_zero] using spy_table hA g T
  have b := veil_sim H ok ex gr hν hE hv off (guarded_counts hA hn)
  have c := veil_sim H ok ex gr hν hE hv off (then_named (spy_counts hA hn).1 (spy_counts hA hn).2.2)
  have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 (le_of_abs_le c)) (show (0 : ℝ) ≤ 4 * d + 1 by positivity))
  exact (abs_sub_le _ _ _).trans (by linarith)
theorem measures (H : QuantumHides) : Measures := fun P _ _ ν G RG _ E wit A q d h n ok ex gr hν hE hv off hA hn => by
  have a := world_root hE (fun s => (hv s).1) _ _ _ (c := 4 * d ^ 2) (by positivity) fun g T => seeker_table hA g T
  have b := veil_sim H ok ex gr hν hE hv off (guarded_counts hA hn)
  have c (b k) := sub_le_iff_le_add'.1 (le_of_abs_le
    (veil_sim H ok ex gr hν hE hv off (then_named (seeker_counts hA hn b k).1 (seeker_counts hA hn b k).2.2)))
  rw [Real.sqrt_mul (by positivity), show (4 * d ^ 2 : ℝ) = (2 * d) ^ 2 by ring, Real.sqrt_sq (by positivity)] at a
  have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (c true d)) (show (0 : ℝ) ≤ 2 * d by positivity)
  have := mul_le_mul_of_nonneg_left (c false h) (show (0 : ℝ) ≤ h by positivity)
  exact (abs_sub_le _ _ _).trans (by linarith)
theorem damps (H : QuantumHides) : Damps := fun P _ _ ν G RG _ E wit A q d h n ok ex gr hν hE hv off hA hn J xor hJ => by
  have a := damp_world hA hE (fun s => (hv s).1) xor hJ
  exact ⟨a, (abs_sub_le _ _ _).trans (add_le_add a (veil_sim H ok ex gr hν hE hv off (guarded_counts hA hn)))⟩
theorem finderPins : FinderPins := fun P _ G RG g s => by
  have e (r) : fixed g (named (RG := RG) r) = .pure (∃ y ∈ r, ∃ c ∈ y.1, ∃ s ∈ early y.2 c, g (.inr s) = true) := by
    rw [named, fixed_map, fixed_eq_val _ (noDraw_all (f := check) fun _ => noDraw_call _), PMF.pure_map, val_all]; rfl
  have one (L) : fixed g (named (RG := RG) (some ({.hash (.inl (.salt s))}, L))) = .pure (s ∉ L ∧ g (.inr s) = true) := by
    rw [e]; by_cases a : s ∈ L <;> simp [early, a]
  refine ⟨one, by rw [e]; simp, fun A k hk t => ?_⟩
  rw [spy, hk, spying, shadow_after, fixed_bind, ← bind_eq, fixed_bind, fixed_probe, PMF.pure_bind,
    decide_eq_true (show Hits g [] _ from ⟨s, rfl, t⟩), if_pos rfl]
  exact (PMF.pure_bind ..).trans ((one []).trans (by simp [t]))
end Vrf.Vole.Cipher

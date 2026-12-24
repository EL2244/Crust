import Vrf.Hash.OneInput.Proof.Secret
import Vrf.Hash.OneInput.Proof.Numbers
/-! Honest proofs, the chance of a gap, and the attack on outputs with no counter. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Common.Ahead Vrf.Core Vrf.View Function Finset
open scoped ENNReal
variable {Msg X Z J : Type} {s : Shape Msg} (e : s.Pt ↪ X)

theorem sound : Sound := fun _ s g seed salt c m =>
  ⟨by show proveI .. = none ↔ evalI .. = none; simp [prove_eq, eval_eq], verify_prove s g seed salt c m⟩
/-- Digests under a key and a randomiser that read no digest are uniform. -/
theorem mean_rows' [Fintype X] [Fintype Z] [Nonempty Z] [Fintype J] [DecidableEq J] (ok : s.Ok) (pk : (s.Pt → Node) → Z → Key)
    (r : (s.Pt → Node) → Z → Str s.n) (inv : ∀ g g' z, Off g g' → pk g z = pk g' z ∧ r g z = r g' z) (c : ℕ)
    (idx : J → Msg × Fin s.tries) (inj : Injective idx) (φ : (J → Node) → ℝ≥0∞) :
    mean (unif ((X → Node) × Z)) (fun ω => φ fun j => ω.1 (e (.digest (pk (ω.1 ∘ e) ω.2) (ix c) (r (ω.1 ∘ e) ω.2) (idx j).1 (ix (idx j).2)))) =
      mean (unif (J → Node)) φ := by
  let L := Lens.table (J := J) (fun (ω : (X → Node) × Z) j => e (.digest (pk (ω.1 ∘ e) ω.2) (ix c) (r (ω.1 ∘ e) ω.2) (idx j).1 (ix (idx j).2)))
    (fun ω j j' h => by
      have := e.injective h; simp only [Point.digest.injEq, true_and] at this
      exact inj (Prod.ext this.1 (ok.counter this.2)))
    fun ω w => by
      have off : Off (extend _ w ω.1 ∘ e) (ω.1 ∘ e) := fun p hp => extend_apply' (f := fun j => e (.digest (pk (ω.1 ∘ e) ω.2)
        (ix c) (r (ω.1 ∘ e) ω.2) (idx j).1 (ix (idx j).2))) _ _ _ fun ⟨_, h⟩ => hp _ _ _ _ _ (e.injective h).symm
      simp only [inv _ _ _ off]
  exact (L.redraw _).trans ((mean_congr _ fun ω _ => mean_congr _ fun w _ => congrArg φ (L.get_put ω w)).trans (mean_const ..))
theorem mean_rows [Fintype X] [Fintype Z] [Nonempty Z] [Fintype J] [DecidableEq J] (ok : s.Ok) (seed : Z → Node) (salt : Z → Half) (c : ℕ)
    (idx : J → Msg × Fin s.tries) (inj : Injective idx) (φ : (J → Node) → ℝ≥0∞) :
    mean (unif ((X → Node) × Z)) (fun ω => φ fun j => ω.1 (e (.digest (keyI s (ω.1 ∘ e) (seed ω.2) (salt ω.2)) (ix c)
      (randI s (ω.1 ∘ e) (seed ω.2) c) (idx j).1 (ix (idx j).2)))) = mean (unif (J → Node)) φ :=
  mean_rows' e ok (fun g z => keyI s g (seed z) (salt z)) (fun g z => randI s g (seed z) c) (fun _ _ _ o => ⟨o.key .., o.rand ..⟩) c idx inj φ
theorem mean_none (ok : s.Ok) (m : Msg) : mean (unif (Fin s.tries → Node)) (fun r => ind (chooseI s r m = none)) = .ofReal (miss s) := by
  simp only [choose_none]
  rcases ok.kind with k | k
  · simp only [k.2.2, and_true]
    rw [miss, if_neg fun h => h m (k.2.2 m)]
    exact mean_fails s
  · have this (m : _) : s.given m ≠ none := fun h => by obtain ⟨d, a, -⟩ := k.2.2 m; simp [h] at a
    simp [miss, this]
theorem gap : Gap := fun _ X _ _ s e ok ⟨c, m⟩ => by
  have one (H : X → Node) (k t) : fixed H ((scheme s e).fails true (keyI s (H ∘ e) k t) (k, k) (c, m) ()) =
      .pure (pickI s (H ∘ e) (keyI s (H ∘ e) k t) c (randI s (H ∘ e) k c) m = none) := by
    refine (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_eval e H ..)).trans ((PMF.pure_bind ..).trans ((fixed_bind ..).trans
      ((congrArg (PMF.bind · _) (fixed_map_pure _ (fixed_prove e H ..))).trans ((PMF.pure_bind ..).trans ?_)))))
    cases h : proveI s (H ∘ e) k (keyI s (H ∘ e) k t) c m with
    | none => rw [prove_eq, Option.map_eq_none_iff] at h; simp only [h]; rfl
    | some p =>
      refine (fixed_map_pure _ (fixed_verify e H ..)).trans (congrArg _ (propext ?_))
      rw [(verify_prove s _ k t c m p h).2, eval_eq]; simp
  have two := mean_rows e ok (Z := Half × Node) Prod.snd Prod.fst c (fun t => (m, t)) (fun _ _ h => (Prod.ext_iff.1 h).2)
    fun r => ind (chooseI s r m = none)
  rw [Scheme.gapAt, pr_rom]
  refine (congrArg ENNReal.toReal (Eq.trans ?_ two)).trans ?_
  · simp only [mean_unif_prod]
    refine mean_congr _ fun H _ => (Common.mean_bind ..).trans (mean_congr _ fun t _ => ?_)
    show mean (fixed H (keygen s e t >>= _)) _ = _
    rw [fixed_bind, fixed_keygen, Common.mean_bind, mean_map]
    exact mean_congr _ fun k _ => (congrArg (mean · ind) (one H k t)).trans (mean_pure ..)
  · rw [mean_none ok, ENNReal.toReal_ofReal (miss_nonneg s)]

/-- Two searches end on the same digits. -/
theorem same_digits (hg : ∀ m, s.given m = none) (h : 0 < share s) (m₀ m₁ : Msg) :
    .ofReal ((1 - (1 - share s) ^ s.tries) ^ 2 / share s / 2 ^ 128) ≤ mean (unif (Fin s.tries ⊕ Fin s.tries → Node)) fun r =>
      ind (∃ t t' d, chooseI s (r ∘ .inl) m₀ = some (t, d) ∧ chooseI s (r ∘ .inr) m₁ = some (t', d)) := by
  let f (y : Node) : Option Half := if s.Valid (s.read (cut 16 y)) then some (cut 16 y) else none
  have fst (r : Fin s.tries → Node) (m z) (a : (List.ofFn r).findSome? f = some z) : ∃ t, chooseI s r m = some (t, s.read z) := by
    have : (chooseI s r m).map Prod.snd = ((List.ofFn r).findSome? f).map s.read := by
      rw [choose_eq, hg, Option.map_none, Option.or_none, List.ofFn_eq_map, List.findSome?_map, List.map_findSome?, List.map_findSome?]
      congr 1; funext t; simp only [comp, test, f]; split <;> rfl
    obtain ⟨⟨t, _⟩, b, rfl⟩ := Option.map_eq_some_iff.1 (this.trans (by rw [a]; rfl)); exact ⟨t, b⟩
  obtain ⟨V, hV, cV⟩ : ∃ V : Finset Half, (∀ z, z ∈ V ↔ s.Valid (s.read z)) ∧ (#V : ℝ) = share s * 2 ^ 128 :=
    ⟨_, fun z => mem_filter.trans (and_iff_right (mem_univ z)), (div_mul_cancel₀ _ (by positivity)).symm⟩
  have one (z) (hz : z ∈ V) : mean (unif (Fin s.tries → Node)) (fun r => ind ((List.ofFn r).findSome? f = some z)) =
      .ofReal (1 / 2 ^ 128) * .ofReal ((1 - (1 - share s) ^ s.tries) / share s) := by
    rw [mean_first, ← geom s h, ← mean_invalid, ← inv_half, ← mean_point z, ← mean_cut (by decide) fun w => ind (w = z)]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact mean_congr _ fun y _ => ind_congr (by
        simp only [f, Option.ite_none_right_eq_some, Option.some_inj]; exact ⟨And.right, fun a => ⟨a ▸ (hV z).1 hz, a⟩⟩)
    · simp [f]
  rw [← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ Node).symm, mean_unif_prod]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun r _ => mean_mono _ fun r' _ => show ∑ z ∈ V, ind ((List.ofFn r).findSome? f = some z) *
    ind ((List.ofFn r').findSome? f = some z) ≤ _ from ?_)
  · simp only [mean_sum, mean_mul, mean_mul_const]
    have p : 0 ≤ (1 - (1 - share s) ^ s.tries) / share s :=
      div_nonneg (sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (share_le s)) (by linarith))) h.le
    rw [sum_congr rfl fun z hz => by rw [one z hz], sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), cV]
    congr 1; field_simp
  · cases a : (List.ofFn r).findSome? f with
    | none => simp
    | some z =>
      rw [sum_eq_single z (fun _ _ b => by rw [ind_neg fun c => b (Option.some.inj c).symm, zero_mul]) fun b => ?_, ind_pos rfl, one_mul]
      · exact ind_mono fun b => let ⟨t, u⟩ := fst r m₀ z a; let ⟨t', v⟩ := fst r' m₁ z b; ⟨t, t', _, u, v⟩
      · obtain ⟨y, -, c⟩ := List.exists_of_findSome?_eq_some a
        simp only [f, Option.ite_none_right_eq_some, Option.some_inj] at c
        exact absurd ((hV z).2 (c.2 ▸ c.1)) b
theorem reuse_wins [Fintype X] [Fintype Msg] (ok : s.Ok) (ct : s.counter = false) (hg : ∀ m, s.given m = none) (h : 0 < share s)
    (χ : PMF (Fin 1 → Half)) (c : s.Slot) {m₀ m₁ : Msg} (ne : m₀ ≠ m₁) : (1 - (1 - share s) ^ s.tries) ^ 2 / share s / 2 ^ 128 ≤
      (system s e χ false).chance (rom X) ((system s e χ false).predicts 1) (reuse s e χ c m₀ m₁) := by
  rw [predicts_eq]
  refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => chance_le_one ..)).1 (le_mean _ fun salt _ => (same_digits hg h m₀ m₁).trans ?_)
  rw [← mean_rows e ok (Z := Fin 1 → Node) (· 0) (fun _ => salt 0) c (Sum.elim (m₀, ·) (m₁, ·)) (by
    rintro (_ | _) (_ | _) k <;> simp_all [ne.symm])]
  refine mean_mono _ fun ω _ => ?_
  by_cases w : ∃ t t' d, pickI s (ω.1 ∘ e) (realPub e salt ω 0) c (randI s (ω.1 ∘ e) (ω.2 0) c) m₀ = some (t, d) ∧
      pickI s (ω.1 ∘ e) (realPub e salt ω 0) c (randI s (ω.1 ∘ e) (ω.2 0) c) m₁ = some (t', d)
  swap; · exact (ind_neg w).trans_le zero_le
  obtain ⟨t, t', d, a, b⟩ := w
  refine (ind_le_one _).trans ?_
  rw [reuse, val_ask]
  simp only [realHost, host, ansI, prove_eq, a, Option.map_some, Option.elim_some, val_ask]
  refine (ind_pos ⟨_, List.mem_cons_self, ⟨fun o => ?_, by simp⟩, by simp only [eval_eq, b, Option.map_some, output, ct]; rfl⟩).ge
  simp [opened_iff, Opens, Void, Proved, Corrupt, System.acts, ne.symm] at o
theorem needsCounter : NeedsCounter := fun Msg X _ _ χ => by
  refine ⟨fun e c m₀ m₁ ne => ⟨lt_of_lt_of_le ?_ (reuse_wins e (ok_page (by norm_num) _) rfl (fun _ => rfl) (by rw [share_page]; norm_num) χ c ne),
    fun pk => ⟨Nat.zero_le _, fun ⟨π, _⟩ => ?_⟩, fun pk => ⟨le_rfl, fun ⟨π, _⟩ => ?_⟩⟩, fun e A a b => ?_⟩
  · obtain ⟨l, u⟩ := fail_page (Msg := Msg) 20 false
    change _ < (1 - (1 - share (page Msg 20 false)) ^ 2 ^ 17) ^ 2 / _ / _
    generalize (1 - share (page Msg 20 false)) ^ 2 ^ 17 = p at *
    rw [share_page, div_lt_div_iff_of_pos_right (by positivity), lt_div_iff₀ (by norm_num)]
    norm_num at *; nlinarith
  · cases π
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · cases π
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · refine ((unpredictable Msg X _ e (ok_page (by norm_num) _) rfl 1 χ false 1 1).1 A 1 a b).trans_lt ?_
    have := miss_le (Msg := Msg) 20 true
    rw [δ_page (by norm_num), rest, Bias.pr_false _ fun t h => h (injective_of_subsingleton t), work]
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    change _ + (_ + (_ * 2 ^ 20) ^ 2 / _ + _ : ℝ) < _
    norm_num at *; linarith

theorem be_length (n a) : (be n a).length = n := by simp [be]
theorem be_inj {n a b} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : be n a = be n b) : a = b := by
  have (k) (hk : k ≤ n) : a % 256 ^ k = b % 256 ^ k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have := congrArg Fin.val (List.map_inj_left.1 h k (by simp; omega))
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega)]; exact congrArg (_ + _ * ·) this
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this n le_rfl
theorem pre_append {α : Type} {a b x y : List α} (h : a.length = b.length) : a ++ x <+: b ++ y ↔ a = b ∧ x <+: y :=
  ⟨fun ⟨t, k⟩ => by rw [List.append_assoc] at k; obtain ⟨u, v⟩ := List.append_inj k h; exact ⟨u, t, v⟩,
    fun ⟨u, v⟩ => u ▸ (List.prefix_append_right_inj _).2 v⟩
theorem pre_str {k} {a b : Str k} {x y : Bytes} : .ofFn a ++ x <+: .ofFn b ++ y ↔ a = b ∧ x <+: y := by
  rw [pre_append (by simp), List.ofFn_inj]
theorem pre_be {k N} (h : N ≤ 256 ^ k) {a b : Fin N} {x y : Bytes} : be k a ++ x <+: be k b ++ y ↔ a = b ∧ x <+: y := by
  rw [pre_append (by simp [be_length])]
  exact and_congr_left' ⟨fun u => Fin.ext (be_inj (a.2.trans_le h) (b.2.trans_le h) u), fun u => u ▸ rfl⟩
theorem pre_nodes {v} {a b : Fin v → Node} {x y : Bytes} : (List.ofFn fun i => List.ofFn (a i)).flatten ++ x <+:
    (List.ofFn fun i => List.ofFn (b i)).flatten ++ y ↔ a = b ∧ x <+: y := by
  induction v with
  | zero => simp [Subsingleton.elim a b]
  | succ v ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i => List.ofFn (b i)), List.flatten_cons, List.flatten_cons, List.append_assoc,
      List.append_assoc, pre_str, ih, ← and_assoc, funext_iff (f := a), Fin.forall_fin_succ, funext_iff (f := fun i : Fin v => a i.succ)]
theorem pre_msg {a b x y : Bytes} (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64) :
    be 8 a.length ++ (a ++ x) <+: be 8 b.length ++ (b ++ y) → a = b ∧ x <+: y := fun h => by
  obtain ⟨u, v⟩ := (pre_append (by simp [be_length])).1 h
  exact (pre_append (be_inj (by omega) (by omega) u)).1 v
theorem encoded : Encoded := fun v n p p' a b h => by
  rw [← List.append_nil p.bytes, ← List.append_nil p'.bytes] at h
  cases p <;> cases p' <;> simp only [Point.bytes, List.cons_append, List.append_assoc, List.cons_prefix_cons, pre_str, pre_nodes,
    pre_be (k := 4) (N := 2 ^ 32) (by norm_num), pre_be (k := 2) (N := 65536) (by norm_num), Fin.reduceEq, false_and, true_and] at h
  · rw [h.1, h.2.1]
  · rw [h.1]
  · rw [h.1, h.2.1]
  · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  · rw [h.1, h.2.1]
  · obtain ⟨u, v⟩ := pre_msg a b h.2.2.2
    rw [h.1, h.2.1, h.2.2.1, u, ((pre_be (by norm_num)).1 v).1]
  · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, (pre_msg a b h.2.2.2.2.2).1]
end Vrf.Hash.OneInput

import Vrf.Vole.AesHide.Proof.Quantum.OffsetGames
import Vrf.Vole.AesHide.Proof.Quantum.Top
import Vrf.Vole.AesHide.Witness.Quantum
/-! # The simulator does not leak the offsets -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves Qrom
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G U α β : Type} {RG : G → Type} [Fintype (Pt P)] [Fintype U] {A : Users P U} {ν : ℕ}

omit [Fintype (Pt P)] [Fintype U] in
theorem map_seq {Q γ : Type} {R : Q → Type} (f : β → γ) (p : Prog Q R α) (k : α → Prog Q R β) :
    f <$> (p >>= k) = p >>= fun a => f <$> k a := by
  induction p with
  | ret => rfl
  | draw ω c ih => exact congrArg _ (funext ih)
  | ask x c ih => exact congrArg _ (funext ih)
theorem offsets_tabled (E : Env G RG) (run : (U → Off) → World RG (V P) α) (win) :
    onOffsets E run win = E.Pr (selfDrawn (sample (unif (U → Off)) >>= fun δ => win δ <$> run δ)) := pr_tabled ..
theorem offsets_fixed (side : Table RG) (run : (U → Off) → World RG (V P) α) (win : (U → Off) → α → Prop) :
    (Env.fixed side).Pr (selfDrawn (sample (unif (U → Off)) >>= fun δ => win δ <$> run δ)) = (mean (μ P) fun g =>
      mean (unif (U → Off)) fun δ => mean (fixed (Math.join side (tab g)) (run δ)) fun a => ind (win δ a)).toReal := by
  simp only [pr_fixed, fixed_bind, Math.fixed_sample, mean_bind, fixed_map, mean_map]
omit [Fintype (Pt P)] [Fintype U] in
theorem noDraw_mute (c) : NoDraw (A.mute (RG := RG) c) := by
  rcases c with (c | c | c | c) | c; exacts [noDraw_call _, noDraw_call _, trivial, trivial, trivial]
variable [Fintype P.St] [∀ g, Nonempty (RG g)]
theorem blind_fixed (ok : A.Ok) (hν : 0 < ν) (side : Table RG) {p : Asker RG (V P) P.St Unit (Proof (ops P)) α}
    (win : (U → Off) → α → Prop) {j q d h n} (hp : Plays j q d h n p) : let ε : ℝ := 2 * ν / (2 ^ 128 - 2); let h' := h + n * (2 * nvHide P)
    let x := (Env.fixed side).Pr (selfDrawn (sample (unif (U → Off)) >>= fun δ => win δ <$> (simulate ν p).via (replies (A.at' δ))))
    let y := (Env.fixed side).Pr (selfDrawn (sample (unif (U → Off)) >>= fun δ => win δ <$> (simulate ν p).via A.mute))
    Quantum.Textbook.Close x y (2 * √(j * q * d * ε)) (h' * ε) ∧ |x - y| ≤ √(Core.work (j * q) d h' * ε) := by
  intro ε h' x y
  let τ₁ (g : Ω P) (δ : U → Off) (l : Shelf P) (z) := ev side (A.at' δ) g (answer ν l z)
  let τ₀ (g : Ω P) (l : Shelf P) (z) := mutedVal A side g (answer ν l z)
  have key := Late.secret ((μ P).bind fun g => (secrets P U).map (g, ·)) ([] : Shelf P)
    (fun ω => lowAns side fun l => τ₁ ω.1 ω.2.1 (l.fed ω.2.2)) (fun ω => lowAns side (τ₀ ω.1)) (fun _ => lowStep side)
    (Prod.fst <$> p.serve (upper A) []) (fun ω => win ω.2.1) (ε := ε) (by positivity)
    (fun ω c t h1 h2 => by rcases c with c | c | c; exacts [rfl, (h2 rfl).elim, rfl]) (fun Q => ?_) (counted_upper hp)
  · have tr {a b a' b' u v w : ℝ} (e : a = a') (e' : b = b') (k : Quantum.Textbook.Close a' b' u v ∧ |a' - b'| ≤ w) :
        Quantum.Textbook.Close a b u v ∧ |a - b| ≤ w := e ▸ e' ▸ k
    refine tr ((offsets_fixed ..).trans (congrArg ENNReal.toReal (Eq.symm ?two)))
      ((offsets_fixed ..).trans (congrArg ENNReal.toReal (Eq.symm ?one))) key
    rotate_left
    · simp only [secrets, mean_bind, mean_map]
      refine mean_congr _ fun g _ => mean_congr _ fun δ _ => (mean_const ..).trans ?_
      rw [low_book p fun a => ind (win δ a), sim_book (A := A) (side := side) (τ := τ₀ g) (fun _ => rfl) (fun l z =>
        fixed_eq_val _ (noDraw_via noDraw_mute (noDraw_of_reads (reads_plain hν l z)))) fun _ => rfl]
    · simp only [secrets, mean_bind, mean_map]
      refine mean_congr _ fun g _ => mean_congr _ fun δ _ => ?_
      rw [sim_book (A := A) (side := side) (τ := τ₁ g δ) (fun _ => rfl) (fun l z => fixed_eq_val _
        (noDraw_via (noDraw_replies fun _ => trivial) (noDraw_of_reads (reads_plain hν l z)))) fun s => ?_, ← fed_book p fun a => ind (win δ a)]
      · exact mean_congr _ fun R _ => low_book p fun a => ind (win δ a)
      · rw [fixed_eq_val _ (noDraw_replies (wit := A.at' δ) (fun _ => trivial) _)]
        simp only [replies, Wits.answer, val_map, val_side, Users.at', val_pure]; split <;> rfl
  · rw [mean_bind]
    refine mean_le _ fun g _ => ?_
    rw [mean_map]
    dsimp only
    rw [mean_comm]
    refine mean_le _ fun r _ => ?_
    obtain ⟨c | z | c, l⟩ := r
    · exact mean_le _ fun ω _ => (ind_neg fun e => nomatch e.2.1).trans_le zero_le
    · refine ((mean_mono _ fun ω _ => ind_mono fun e => e.2.2).trans (differ_le g ok l ν z (.inl hν))).trans_eq ?_
      rw [share, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg _ (by simp only [ε]; push_cast; ring)
    · exact mean_le _ fun ω _ => (ind_neg fun e => nomatch e.2.1).trans_le zero_le
theorem blind : Blind := by
  intro P _ _ G U _ RG _ E A ν hE ok hν α p win j q d h n hp
  have key (side : Table RG) := ((blind_fixed ok hν side win hp).2).trans_eq
    (congrArg Real.sqrt (show _ = 2 * ν * Core.work (j * q) d (h + n * (2 * nvHide P) : ℕ) / (2 ^ 128 - 2) by ring))
  rw [offsets_tabled, offsets_tabled]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> rw [sub_le_iff_le_add]
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (key g)).1).trans_eq (by rw [one_mul])
  · exact (hE.le (a := 1) fun g => by rw [one_mul]; exact sub_le_iff_le_add.1 (abs_sub_le_iff.1 (key g)).2).trans_eq (by rw [one_mul])
theorem named_fixed (ok : A.Ok) (hν : 0 < ν) (side : Table RG) {p : Asker RG (V P) P.St Unit (Proof (ops P)) (U × Blk)} {j q d h n}
    (hp : Plays j q d h n p) : (Env.fixed side).Pr (selfDrawn (sample (unif (U → Off)) >>= fun δ =>
      (fun a => a.2 = (δ a.1).1) <$> (simulate ν p).via (replies (A.at' δ)))) ≤
      2 * ν * Core.work (j * q) d (h + n * (2 * nvHide P) + 1 : ℕ) / (2 ^ 128 - 2) := by
  have c := (blind_fixed ok hν side (fun δ a => a.2 = (δ a.1).1) hp).1.2.1
  set ε : ℝ := 2 * ν / (2 ^ 128 - 2)
  have ν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have y : (Env.fixed side).Pr (selfDrawn (sample (unif (U → Off)) >>= fun δ => (fun a => a.2 = (δ a.1).1) <$> (simulate ν p).via A.mute)) ≤ ε := by
    rw [offsets_fixed]
    have le : (1 : ℝ) / (2 ^ 128 - 2) ≤ ε := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    refine le_trans (ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le _ fun g _ => ?_)) le
    rw [mean_comm]
    exact mean_le _ fun a _ => by simpa only [eq_comm, share] using user_le a.1 a.2
  generalize h + n * (2 * nvHide P) = h' at c ⊢
  have ε0 : 0 ≤ ε := by positivity
  have r := (Real.sqrt_le_sqrt (add_le_add y (le_refl (h' * ε)))).trans_eq (congrArg _ (show _ = (h' + 1 : ℕ) * ε by push_cast; ring))
  refine (Real.sq_sqrt ENNReal.toReal_nonneg).ge.trans ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (c.trans (add_le_add r le_rfl)) 2).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (x := (j * q * d : ℝ)) (by positivity), Core.work,
    show ∀ a b : ℝ, (a * √ε + 2 * (b * √ε)) ^ 2 = (a + 2 * b) ^ 2 * √ε ^ 2 from fun _ _ => by ring, Real.sq_sqrt ε0]
  simp only [ε]; ring
omit [Fintype U] [Fintype P.St] [∀ g, Nonempty (RG g)] [Fintype (Pt P)] in
theorem plays_map {p : Asker RG (V P) P.St Unit (Proof (ops P)) α} {j q d h n} (hp : Plays j q d h n p) (f : α → β) :
    Plays j q d h n (f <$> p) :=
  ⟨(counting.2.1 _ _ _ p _ _).2 j q d h hp.1 |>.2.2.1 β (fun a => pure (f a)) 0 fun _ => trivial, lawCalls_map f hp.2⟩
omit [Fintype U] [Fintype P.St] [∀ g, Nonempty (RG g)] [Fintype (Pt P)] in
theorem serve_map {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : α → β) (p : Prog Q R α)
    (s : σ) : Prod.fst <$> (f <$> p).serve k s = f <$> Prod.fst <$> p.serve k s := by
  induction p generalizing s with
  | ret => rfl
  | draw ω c ih => exact congrArg _ (funext fun b => ih b s)
  | ask x c ih =>
    show Prod.fst <$> (k x s >>= fun r => (f <$> c r.1).serve k r.2) = f <$> Prod.fst <$> (k x s >>= fun r => (c r.1).serve k r.2)
    simp only [map_seq, ih]
theorem quantumOffset : QuantumOffset := by
  intro P _ _ G U _ RG _ E A ν hE ok hν pok ex gr p j q d h n hp
  set e := quantumErr P ν n (Core.work (j * q) d (h + n * npHide P : ℕ))
  rw [offsets_tabled]
  refine hE.one fun side => le_trans ?_ (add_le_add (named_fixed ok hν side hp) (le_refl e))
  have one (δ : U → Off) := quantumHides P ν G RG (.fixed side) (A.at' δ) ((fun a => a.2 = (δ a.1).1) <$> p) j q d h n pok ex gr hν
    (Math.steady_fixed side) (fun s => ⟨trivial, fun x hx => by
      split at hx
      · next t => cases hx; exact ⟨(ok s _ t).1, fun _ e => (δ _).2.1 ((ok s _ t).2.symm.trans e)⟩
      · cases hx⟩) (fun s x hx => by
      split at hx
      · next t => cases hx; rw [(ok s _ t).2]; exact (δ _).2
      · cases hx) (plays_map hp _)
  have e0 : 0 ≤ e := (abs_nonneg _).trans (one (Classical.arbitrary _))
  rw [offsets_fixed, offsets_fixed, mean_comm, mean_comm (μ P)]
  have top {β : Type} (f : Ω P → PMF β) (φ : β → Prop) : (mean (μ P) fun g => mean (f g) fun a => ind (φ a)) ≤ 1 :=
    mean_le_one _ fun _ => mean_ind_le_one ..
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => top ..) e0 ((mean_mono _ fun δ _ => ?_).trans (mean_add_const ..).le)
  have := (abs_sub_le_iff.1 (one δ)).1
  have v : veiled ((fun a : U × Blk => a.2 = (δ a.1).1) <$> p) = (fun a => a.2 = (δ a.1).1) <$> veiled p := by
    simp only [veiled, map_seq, serve_map]
  rw [pr_tabled, pr_tabled, pr_fixed, pr_fixed, v, show simulate ν (_ <$> p) = _ <$> simulate ν p from serve_map ..] at this
  have m {Q : Type} {R : Q → Type} (f : (x : Q) → World RG (V P) (R x)) (p : Prog Q R (U × Blk)) (E : U × Blk → Prop) (g) :
      mean (fixed g ((E <$> p).via f)) ind = mean (fixed g (p.via f)) fun a => ind (E a) := by rw [fixed_mapped, mean_map]
  erw [funext fun ω : Ω P => m _ (veiled p) _ _, funext fun ω : Ω P => m _ (simulate ν p) _ _] at this
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (top ..)),
    ← ENNReal.ofReal_toReal (a := mean (μ P) fun g => mean (fixed _ ((simulate ν p).via _)) _) (ne_top_of_le_ne_top ENNReal.one_ne_top (top ..)),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg e0]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 this)
omit [Fintype U] [Fintype P.St] [∀ g, Nonempty (RG g)] [Fintype (Pt P)] in
theorem figure_of {x y : ℝ} {j q d h n : ℕ} (hn : 0 < n)
    (a : x ≤ 2 * (2 : ℕ) * Core.work (j * q) d (h + n * (2 * nvHide P) + 1 : ℕ) / (2 ^ 128 - 2) +
      quantumErr P 2 n (Core.work (j * q) d (h + n * npHide P : ℕ)))
    (b : 0 ≤ Core.work (j * q) d (h + n * npHide P : ℕ) → quantumErr P 2 n (Core.work (j * q) d (h + n * npHide P : ℕ)) ≤ y) :
    x ≤ 4 * Core.work (j * q) d (h + n * npHide P : ℕ) / (2 ^ 128 - 2) + y := by
  have c : Core.work (j * q) d (h + n * (2 * nvHide P) + 1 : ℕ) ≤ Core.work (j * q) d (h + n * npHide P : ℕ) := by
    refine pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt (Nat.cast_le.2 ?_)) le_rfl) 2
    have : 2 * nvHide P + 1 ≤ npHide P := by unfold npHide; omega
    nlinarith [Nat.mul_le_mul_left n this]
  refine a.trans (add_le_add (div_le_div_of_nonneg_right (by rw [Nat.cast_ofNat]; linarith) (by norm_num)) (b (sq_nonneg _)))
theorem offsetFigure : OffsetFigure := fun P _ _ G U _ RG _ E A _ hE ok _ pok ex gr hk hn hc lo hi p j q d h hp =>
  (figure_of (by positivity) (quantumOffset P G U RG E A 2 hE ok two_pos pok ex gr p j q d h _ hp)
    (quantumLevel P _ hk hn hc lo hi)).trans_eq (add_assoc ..).symm
end Vrf.Vole.Cipher

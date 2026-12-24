import Vrf.Qrom.Proof.Rerand.Cells
/-! # The two bounds with free parameters, and the circuits -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Function Reset
open scoped ENNReal
variable {Q : Type} {R : Q → Type} {E : Env Q R} {a : Q → Bool} {S : Setting} {A : S.Player R} {j q d c : ℕ} {all : Bool} {τ : ℝ}
namespace Setting

theorem lwe_eq (stop) (D : S.Player R) : S.lwe E ((S.reduction R stop).run D) =
    (Common.mean S.draws fun s => E.law (S.play stop (fin stop) (S.cell (S.noisy s.1.1 s.2 s.1.2.2)) (D s.1.2.1)) True).toReal -
    (Common.mean (S.μ.bind fun i => (unif S.Samples).map (i, ·)) fun s => E.law (S.play stop (fin stop) (S.cell s.2) (D s.1)) True).toReal := by
  have e (i t) : E.law ((S.reduction R stop).run D (i, t)) True = E.law (S.play stop (fin stop) (S.cell t) (D i)) True :=
    (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (S.pr_reduction E stop D i t)
  simp only [lwe, Common.tell, pr_draw, draws, mean_bind', mean_pure', Common.mean_bind, Common.mean_map, e]
theorem close_play (hE : Tabled E a) (F : S.Fits A a all j q d c) {stop} (hs : all = true → stop = none) (f i) (ν ν') {ε : ℝ≥0∞}
    (top : ε ≠ ⊤) (h : excess ν ν' ≤ ε) :
    |E.Pr (S.play stop f ν (A i)) - E.Pr (S.play stop f ν' (A i))| ≤ loss j q d c ε.toReal :=
  close_run _ _ _ hE (o := S.marks a all) (fun _ => rfl) (fun | .hash _, _, _, _ => rfl | .request _, _, _, h => by rw [hs h]; rfl)
    (F i) _ _ ENNReal.toReal_nonneg (fun _ => by rwa [ENNReal.ofReal_toReal top]) _
theorem off_ne_top (k b e) : S.off k b e ≠ ⊤ := ENNReal.add_ne_top.2 ⟨excess_ne_top _ _, mean_ind_ne_top _ _⟩
theorem truth_eq {P : PMF (S.Y × S.W)} (h : P.map Prod.fst = unif S.Y) (k) : S.truth k = P.map fun z => (z.1, S.value k z.1) := by
  rw [truth, ← h, PMF.map_comp]; rfl
theorem law_le (p : Prog Q R Prop) : E.law p True ≤ 1 := PMF.coe_le_one _ _
/-- On uniform samples the reduction is near the ideal game, where `e` bounds what the bit changes. -/
theorem uniform_side (hE : Tabled E a) (F : S.Fits A a all j q d c) (h : S.Sound all τ) {stop} (hs : all = true → stop = none) {e : ℝ}
    (he : 0 ≤ e) (bit : ∀ i, |E.Pr (S.play stop (fin stop) (unif _) (A i)) - E.Pr (S.play none (fun a _ => a) (unif _) (A i))| ≤ e) :
    |(Common.mean (S.μ.bind fun i => (unif S.Samples).map (i, ·)) fun s =>
      E.law (S.play stop (fin stop) (S.cell s.2) (A s.1)) True).toReal - S.ideal E A| ≤ e + loss j q d c S.leftover := by
  have e' : S.ideal E A = (Common.mean (S.μ.bind fun i => (unif S.Samples).map (i, ·)) fun s =>
      E.law (S.play none (fun a _ => a) (unif _) (A s.1)) True).toReal := by
    simp only [ideal_eq, Common.mean_bind, Common.mean_map, Common.mean_const]
  have m : Common.mean (S.μ.bind fun i => (unif S.Samples).map (i, ·)) (fun s => excess ((unif _).map (subsum s.2)) (unif _)) ≤
      .ofReal S.leftover := by simpa only [Common.mean_bind, Common.mean_map, Common.mean_const, leftover] using leftover_hash
  have one (s : S.I × S.Samples) := close_play hE F hs (fin stop) s.1 _ _ (excess_ne_top _ _) (h.uniform s.2)
  rw [e', abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', ← add_assoc, ← add_assoc]
  constructor <;> refine (mean_loss (bad := fun _ => False) (β := 0) _ (fun _ => law_le _) (fun _ => law_le _)
    (fun _ => excess_ne_top _ _) leftover_nonneg le_rfl he m (by simp) fun s _ => ?_).trans_eq (by rw [add_zero]) <;>
    change E.Pr _ ≤ E.Pr _ + _ + _ <;> linarith [abs_le.1 (one s), abs_le.1 (bit s.1)]

theorem real_side (hE : Tabled E a) (F : S.Fits A a false j q d c) (h : S.Sound false τ) (v : Prop) (k b e i) :
    let x := E.Pr (S.play none (fun a _ => a) (S.truth k) (A i))
    let y := E.Pr (S.play (some v) (fin (some v)) (S.cell (S.noisy k b e)) (A i))
    (v → x ≤ y + loss j q d c (S.off k b e).toReal) ∧ (¬ v → y ≤ x + loss j q d c (S.off k b e).toReal) := by
  obtain ⟨P, h₁, h₂, h₃⟩ := h.real k b e
  have near := abs_le.1 (close_play hE F (stop := some v) (by simp) (fin (some v)) i _ _ (off_ne_top k b e) h₃)
  have key (g : S.X → S.Y × S.W) (hg : ∀ z, g z ∈ P.support) (e) := val_until S.rd (S.up (some v)) (fin (some v)) E g (v := v)
    (fun c z => S.rd c (z.1, S.value k z.1)) (fun | .hash _, _, _, s => s | .request _, _, _, s => .inl s)
    (fun a s hs => by simp [fin, hs]) (fun a s hs => by simp [fin, hs]) (fun
      | .hash _, _ => .inr rfl
      | .request x, _ => by
        by_cases f : S.fragile x (g x).1 (g x).2
        · exact .inl (.inr f)
        · exact .inr ((h₂ _ (hg x)).elim (fun n => h.steady x _ _ _ n f) fun n => congrArg (S.g x _) n.symm)) (A i) False e
  intro x y
  have e : x = E.Pr (aside (fun _ => P) (run (fun c z => S.rd c (z.1, S.value k z.1)) (S.up (some v)) (fun a _ => a) (A i) False)) := by
    simp only [x, play, truth_eq h₁]
    rw [← pr_mapped _ _ _ E (fun _ => P) fun _ z => (z.1, S.value k z.1), run_plain]
  rw [e]
  exact ⟨fun hv => (by_tables E _ _ _ fun g hg e => (key g hg e).1 hv).trans (by linarith [near.1]),
    fun hv => by linarith [near.2, by_tables E _ _ _ fun g hg e => (key g hg e).2 hv]⟩
end Setting
open Setting

theorem classical : Classical := by
  intro S Q R E a A j q d c hE F τ η n h hη hn e
  have he : 0 ≤ n * η := mul_nonneg n.cast_nonneg hη.1
  have uni (v : Prop) := uniform_side hE F h (stop := some v) (by simp) he fun i => by
    have f := fragile_le E hη v (hn i)
    have u := pr_or S.rd (S.up (some v)) E (fun _ => unif _) (f := fin (some v)) (f₁ := fun a _ => a) (f₂ := fun _ s => s)
      (fun a s => by by_cases hs : s <;> simp +contextual [fin, hs]) (A i) False
    have u' := pr_or S.rd (S.up (some v)) E (fun _ => unif _) (f₁ := fin (some v)) (f := fun a _ => a) (f₂ := fun _ s => s)
      (fun a s => by by_cases hs : s <;> simp +contextual [fin, hs]) (A i) False
    rw [run_plain _ _ (S.up none) _ False False] at u u'
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h0 := add_nonneg (leftover_nonneg (S := S)) h.nonneg
  have up := mean_loss (bad := fun _ => False) (β := 0) (e := 0) S.draws (fun _ => law_le _) (fun _ => law_le _) (fun _ => off_ne_top _ _ _) h0
    le_rfl le_rfl h.mean_off (by simp) fun s _ => by rw [add_zero]; exact (real_side hE F h True s.1.1 s.2 s.1.2.2 s.1.2.1).1 trivial
  have down := mean_loss (bad := fun _ => False) (β := 0) (e := 0) S.draws (fun _ => law_le _) (fun _ => law_le _) (fun _ => off_ne_top _ _ _) h0
    le_rfl le_rfl h.mean_off (by simp) fun s _ => by rw [add_zero]; exact (real_side hE F h False s.1.1 s.2 s.1.2.2 s.1.2.1).2 id
  simp only [lwe_eq, real_eq, e]
  exact ⟨by linarith [abs_le.1 (uni True)], by linarith [abs_le.1 (uni False)]⟩

theorem fin_none : fin none = fun a _ => a := by funext a s; simp [fin]
theorem superposed : Superposed := by
  intro S Q R E a A j q d c hE F τ η β h hη
  have uni := uniform_side hE F h (stop := none) (fun _ => rfl) le_rfl fun i => by rw [fin_none, sub_self, abs_zero]
  let rd : (c : Ask S.X) → S.Y × S.Z → S.Reply c | .hash _, p => p.1 | .request _, p => p.2
  have cut (ν) (p : Asks R S.Reply Prop) : E.Pr (S.play none (fun a _ => a) ν p) =
      E.Pr (aside (fun x => ν.map fun z => (z.1, S.g x z.1 z.2)) (run rd (fun _ _ s => s) (fun a _ => a) p False)) := by
    rw [← pr_mapped _ _ _ E (fun _ => ν) fun x z => (z.1, S.g x z.1 z.2), play, run_plain _ _ (fun _ _ s => s) _ False False]
    congr 3; funext c; cases c <;> rfl
  have top (k b e) : .ofReal η + S.off k b e ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, off_ne_top _ _ _⟩
  have one (k b e i) (hk : ¬ ∃ x, η < Core.mass (unif S.Y) {y | S.fragile x y (S.value k y)}) :
      |E.Pr (S.play none (fun a _ => a) (S.cell (S.noisy k b e)) (A i)) - E.Pr (S.play none (fun a _ => a) (S.truth k) (A i))| ≤
        loss j q d c (.ofReal η + S.off k b e).toReal := by
    obtain ⟨P, h₁, h₂, h₃⟩ := h.real k b e
    rw [cut, cut]
    refine close_run _ _ _ hE (o := S.marks a true) (fun _ => rfl) (fun _ _ _ _ => rfl) (F i) _ _
      ENNReal.toReal_nonneg (fun x => ?_) _
    rw [ENNReal.ofReal_toReal (top _ _ _), add_comm, truth_eq h₁, PMF.map_comp]
    refine (excess_triangle _ _ _).trans (add_le_add ((excess_map ..).trans h₃) ((excess_map_map ..).trans ?_))
    rw [← mean_ind]
    refine le_trans (mean_ind_mono _ (E' := fun z => S.fragile x z.1 (S.value k z.1)) fun z hz n => by_contra fun f => n ?_) ?_
    · exact congrArg (z.1, ·) ((h₂ z hz).elim (fun n => (h.steady x _ _ _ n f).symm) fun n => congrArg (S.g x _) n)
    · exact (Common.mean_map P Prod.fst fun y => ind (S.fragile x y (S.value k y))).ge.trans
        (h₁ ▸ mass_le (not_lt.1 fun l => hk ⟨x, l⟩))
  have h0 := add_nonneg (leftover_nonneg (S := S)) h.nonneg
  have m : Common.mean S.draws (fun s => .ofReal η + S.off s.1.1 s.2 s.1.2.2) ≤ .ofReal (η + S.leftover + τ) := by
    rw [Common.mean_add, Common.mean_const, add_assoc, ENNReal.ofReal_add hη.1 h0]; exact add_le_add_right h.mean_off _
  have b : Common.mean S.draws (fun s => ind (∃ x, η < Core.mass (unif S.Y) {y | S.fragile x y (S.value s.1.1 y)})) ≤ .ofReal β := by
    simpa only [draws, Common.mean_bind, Common.mean_map, Common.mean_const] using mass_le hη.2
  have h1 : 0 ≤ η + S.leftover + τ := by linarith [hη.1]
  have hβ : 0 ≤ β := ENNReal.toReal_nonneg.trans hη.2
  have up := mean_loss (e := 0) S.draws (fun _ => law_le _) (fun _ => law_le _) (fun _ => top _ _ _) h1 hβ le_rfl m b
    fun s hs => by rw [add_zero]; exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (one s.1.1 s.2 s.1.2.2 s.1.2.1 hs)).1
  have down := mean_loss (e := 0) S.draws (fun _ => law_le _) (fun _ => law_le _) (fun _ => top _ _ _) h1 hβ le_rfl m b
    fun s hs => by rw [add_zero]; exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (one s.1.1 s.2 s.1.2.2 s.1.2.1 hs)).2
  rw [fin_none] at uni
  simp only [lwe_eq, real_eq, fin_none]
  exact abs_le.2 ⟨by linarith [abs_le.1 uni], by linarith [abs_le.1 uni]⟩

theorem lifted : Lifted := by
  intro S Q R a all stop j q d c hs L below
  have pw : ∀ x s, S.marks a all x → ∃ g, Reads below Sum.isRight g (if x.isRight then 1 else 0) ∧ L.host x s = (·, s) <$> g := by
    rintro (y | x | x) s hx
    · exact ⟨.ask (.inl y) .ret, ⟨hx, le_rfl, fun _ => trivial⟩, rfl⟩
    · exact ⟨.ask (.inr x) fun u => .ret _, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
    · obtain rfl := hs hx
      exact ⟨.ask (.inr x) fun u => .ret _, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  refine ⟨fun A F => ⟨⟨⟨F.1.1, fun i => caps_serve _ (F.1.2 i.1) (fun f s v => mul_one j ▸ (v.served pw).2 s) _⟩, fun i => ?_⟩,
    fun b h u i => ?_, fun i => (same_of_alike (shadow_serve L.last (F.1.2 i.1) (fun f v => (v.served pw).1) _ _)).aside L.ν⟩,
    fun D F i => ⟨counted_one (last := fun a (s : L.σ) => if s.2 then stop.getD a else a) ?_ pw (F i.1) (i.2, False), rfl⟩⟩
  · refine live_one ?_ (F.1.2 i.1) (fun f v => (v.served pw).1) (F.2 i.1) _
    rintro (y | x | x) s <;> exact ⟨_, _, rfl, rfl⟩
  · refine live_one ?_ (F.1.2 i.1) (fun f v => (v.served pw).1) (u i.1) _
    rintro (y | x | x) s <;> exact ⟨_, _, rfl, rfl⟩
  · rintro (y | x | x) s <;> exact ⟨_, _, rfl, rfl⟩

theorem calls_leaves {G β γ : Type} {RG : G → Type} {o c : G → Bool} (hc : ∀ x, o x → c x = false) {p : Prog G RG γ}
    {f : γ → Prog G RG β} {n} (hp : Live.Marked o p) (h : Law.Calls c (p.bind f) n) : Leaves (fun v => Law.Calls c (f v) n) p := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp.2 r) (by simpa [hc x hp.1] using h.2 r)
theorem live_add {G β : Type} {RG : G → Type} {T : Regs} {o c c' : G → Bool} (hc : ∀ x, o x → c x = false)
    (hc' : ∀ x, c' x → o x ∨ c x) {t : Tree T G RG β} {j q d h n ψ} (ht : t.Caps o (Law.Plain o · j) q d h)
    (u : Law.Calls c (t.shadow ψ) n) : t.Live c' ψ (h + n) := by
  induction t generalizing q d h n ψ with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x k ih =>
    have h1 := ht.1; have h2 := u.1; have h3 := hc' x
    have : (c' x).toNat ≤ (o x).toNat + (c x).toNat := by revert h3; cases c' x <;> cases o x <;> cases c x <;> simp
    exact ⟨by omega, fun r => (ih r (ht.2 r) (u.2 r)).mono (by omega)⟩
  | act m op k ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f k ih =>
    exact Live.imp (calls_leaves hc (Live.marked_every fun x => Live.of_plain (ht.1 x)) u) fun v hv => ih ht.2.2.2 hv
theorem calls_none {G β : Type} {RG : G → Type} (p : Prog G RG β) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem usual : Usual := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun u v => ⟨⟨u.1, fun i => (u.2 i).unmark.mono (fun _ w => .of_plain w fun _ h => h) le_rfl le_rfl le_rfl⟩, fun i => live_add
      (by rintro (y | x | x) <;> simp [marks, isRequest]) (by rintro (y | x | x) <;> simp [marks, isRequest]) (u.2 i) (v i)⟩,
    fun u => ⟨⟨u.1, fun i => (u.2 i).unmark.mono (fun _ w => .of_plain w fun _ h => h) le_rfl le_rfl le_rfl⟩, fun i => live_add (n := 0)
      (fun _ _ => rfl) (by rintro (y | x | x) <;> simp [marks]) (u.2 i) (calls_none _)⟩,
    fun _ u i => counted_live u.1.1 (u.1.2 i) (u.2 i) (.refl _)⟩
end Vrf.Qrom.Rerand

import Vrf.Vole.AesHide.Proof.Quantum.UnveilSpy
import Vrf.Vole.AesHide.Proof.Quantum.UnveilCounts
import Vrf.Qrom.Damp
/-! # The veil is removed -/
noncomputable section
namespace Vrf.Vole.Cipher
open Quantum hiding mean mean_bind mean_map
open Classical Common Nizk Function Quantum.Puncture Quantum.Textbook Qrom
open scoped ENNReal
variable {P : Params} {G α : Type} {RG : G → Type}

theorem root_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : √x ≤ t / 2 + x / (2 * t) := by
  have : t / 2 + x / (2 * t) - √x = (t - √x) ^ 2 / (2 * t) := by field_simp; nlinarith [Real.sq_sqrt hx]
  have : 0 ≤ (t - √x) ^ 2 / (2 * t) := by positivity
  linarith
theorem le_root {a x e : ℝ} (hx : 0 ≤ x) (h : ∀ t, 0 < t → a ≤ t / 2 + x / (2 * t) + e) : a ≤ √x + e := by
  rcases hx.eq_or_lt with rfl | hx
  · refine le_of_forall_pos_le_add fun t ht => ?_
    have := h t ht; simp at this ⊢; linarith
  · have s := Real.sqrt_pos.2 hx
    refine (h _ s).trans (le_of_eq ?_)
    have : x / (2 * √x) = √x / 2 := by field_simp; exact (Real.sq_sqrt hx.le).symm
    linarith
theorem mixed {X : Type} (ω : PMF X) (m₁ m₂ m₃ m₄ : X → PMF Prop) {a₁ a₂ a₃ a₄ c : ℝ}
    (h : ∀ x, a₁ * (m₁ x True).toReal + a₂ * (m₂ x True).toReal + a₃ * (m₃ x True).toReal + a₄ * (m₄ x True).toReal ≤ c) :
    a₁ * (ω.bind m₁ True).toReal + a₂ * (ω.bind m₂ True).toReal + a₃ * (ω.bind m₃ True).toReal + a₄ * (ω.bind m₄ True).toReal ≤ c := by
  let p (m : X → PMF Prop) : Prog Unit (fun _ => X) Prop := call () >>= fun x => sample (m x)
  have f (g m) : fixed g (p m) = m (g ()) := Math.fixed_sample ..
  have := (Math.steady_table ω fun x (_ : Unit) => x).five (p₁ := p m₁) (p₂ := p m₂) (p₃ := p m₃) (p₄ := p m₄) (p₅ := p m₁) (a₅ := 0)
    fun g => by simpa only [Math.fixed_pr, f, zero_mul, add_zero] using h (g ())
  simpa only [Env.Pr, Math.law_table, f, zero_mul, add_zero] using this
theorem pr_map (μ : PMF α) (E : α → Prop) : pr μ E = (μ.map E True).toReal := by
  rw [pr_eq, ← mean_ind_true, mean_map]; rfl
theorem chance_still (g : Table (Checked P RG)) (T) (B : Over (still g T false) α) (E : α → Prop) :
    chance (still g T false) (.fixed fun _ => ()) () B E = (mean (fixed nil (B.shadow ())) fun r => ind (E r)).toReal := by
  rw [chance, Lifting.law_fixed, pr_eq]; exact congrArg (fun μ => (mean μ fun r => ind (E r)).toReal) (law_aside ..)
theorem run_still (g : Table (Checked P RG)) (T b) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) :
    pr ((Env.fixed fun _ => ()).law ((still g T b).run (fun _ => p) ())) id = ((lawWith (sure g T b) p []).map (·.1) True).toReal := by
  rw [Lifting.law_fixed, pr_map, PMF.map_id, Layer.run]
  refine congrArg (fun μ : PMF Prop => (μ True).toReal) ((law_aside ..).trans ?_)
  show fixed _ (p.serve (stillHost g T b) [] >>= fun r => pure r.1) = _
  rw [fixed_bind, Late.fixed_serve]; rfl

variable {A : Foe P RG} {q d h n : ℕ} (hA : A.Meets hashing (Law.Plain oracle · 1) q d h) (g : Table (Checked P RG)) (T : P.St → Dg)
theorem pointwise_still (b) : Law.Pointwise oracle (Sum.elim (fun _ : Empty => true) fun _ : Empty => true) 0 (stillHost g T b) :=
  fun c L hc => ⟨pure (ansAt g T b L c), trivial, by simp only [stillHost, next_oracle g hc]; rfl⟩
theorem agree_still (L c) (e : ¬ Hits g L c) : (stillHost g T true) c L = (stillHost g T false) c L := by simp only [stillHost, ansAt_off g T e]
variable [Fintype P.St]
theorem shade_then (B : Finder P RG _) : ((lawWith (shade g T) (B >>= named) []).map (·.1) True).toReal =
    (mean (lawWith (shade g T) B []) fun r => ind (∃ y ∈ r.1, ∃ c ∈ y.1, Hits g y.2 c)).toReal := by
  rw [← mean_ind_true, mean_map, lawWith_seq, mean_bind]; simp only [shade_named, mean_pure]
include hA
omit [Fintype P.St] in
theorem fits_still : Puncture.Fits (still g T false) (.fixed fun _ => ()) A oracle hashing (fun _ => true) 0 q d h :=
  ⟨hA, pointwise_still g T false, Lifting.tabled_fixed _ _⟩
abbrev under' (B : Finder P RG Prop) : ℝ := ((lawWith (shade g T) B []).map (·.1) True).toReal
abbrev bare' (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) : ℝ := ((lawWith (sure g T true) p []).map (·.1) True).toReal
omit hA [Fintype P.St] in
theorem under_guarded (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) :
    under' g T (guarded p) = ((lawWith (sure g T false) p []).map (·.1) True).toReal := by
  rw [under', guarded, lawWith_map, PMF.map_comp, ← shade_guarded]; rfl
theorem spy_table : |bare' g T (A.shadow ()) - under' g T (guarded (A.shadow ()))| ≤ √((4 * d + 1) * under' g T (spy A >>= named)) := by
  have s := (Puncture.main.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ (fits_still hA g T) (stillHost g T true) (Hits g) id
    (pointwise_still g T true) (agree_still g T)).2.2.1
  rw [← Puncture.main.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ (fits_still hA g T) (Hits g) none', chance_still] at s
  rw [under_guarded, abs_sub_comm, bare', ← run_still, ← run_still, under', shade_then, spy,
    spying_eq g T _ (hA.2 ()) [] A.start fun r => ind (∃ y ∈ r, ∃ c ∈ y.1, Hits g y.2 c)]
  exact s
theorem seeker_eq (b m) : under' g T (seeker A b m >>= named) =
    guesses (still g T false) (.fixed fun _ => ()) () A (Hits g) none' hashing b m := by
  rw [guesses, chance_still, under', shade_then, seeker, lawWith_sample_seq, mean_bind]
  refine congrArg _ (.trans (mean_congr _ fun j _ => ?_) (mean_bind ..).symm)
  exact extract_eq g T _ (hA.2 ()) b [] j A.start fun r => ind (∃ y ∈ r, ∃ c ∈ y.1, Hits g y.2 c)
theorem seeker_table : |bare' g T (A.shadow ()) - under' g T (guarded (A.shadow ()))| ≤
    √(4 * d ^ 2 * under' g T (seeker A true d >>= named)) + h * under' g T (seeker A false h >>= named) := by
  have s := (Puncture.main.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ () A _ _ _ _ _ _ _ (fits_still hA g T) (stillHost g T true) (Hits g) id
    (pointwise_still g T true) (agree_still g T) fun L c ⟨s, hs, _⟩ => by cases c <;> first | rfl | cases hs).1
  rw [under_guarded, abs_sub_comm, bare', ← run_still, ← run_still, seeker_eq hA, seeker_eq hA, Real.sqrt_mul (by positivity),
    show (4 * d ^ 2 : ℝ) = (2 * d) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  exact s
omit hA

variable [Fintype (Pt P)] {E : Env G RG} (hE : Math.Steady E) {wit : Wits (S := P.S) P.R RG} (hw : ∀ s, NoDraw (wit s))
abbrev realPr (E : Env G RG) (wit : Wits (S := P.S) P.R RG) (B : Finder P RG Prop) : ℝ :=
  (Core.beside E (ideal P)).Pr ((lower wit B).via (proving wit (ops P).prove))
abbrev veilPr (E : Env G RG) (wit : Wits (S := P.S) P.R RG) (B : Finder P RG Prop) : ℝ :=
  (Core.beside E (ideal P)).Pr ((veiled (lower wit B)).via (proving wit (ops P).prove))
include hE hw in
/-- A bound by a root that holds on all tables holds in the world. -/
theorem world_root (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) (B B' : Finder P RG Prop) {c c' : ℝ} (hc : 0 ≤ c)
    (key : ∀ g T, |bare' g T p - under' g T (guarded p)| ≤ √(c * under' g T B) + c' * under' g T B') :
    |(Core.beside E (ideal P)).Pr (p.via (proving wit (ops P).prove)) - veilPr E wit (guarded p)| ≤
      √(c * veilPr E wit B) + c' * veilPr E wit B' := by
  rw [plain_eq hE hw]
  refine le_root (mul_nonneg hc (Env.pr_nonneg ..)) fun t ht => ?_
  have one (a : ℝ) (ha : |a| = 1) := (steady_world hE).five (p₁ := (lower wit ((cloaked true).run (fun _ => p) ())).via (proving wit (ops P).prove))
    (p₂ := (veiled (lower wit (guarded p))).via (proving wit (ops P).prove)) (p₃ := (veiled (lower wit B)).via (proving wit (ops P).prove))
    (p₄ := (veiled (lower wit B')).via (proving wit (ops P).prove)) (p₅ := pure True) (a₁ := a) (a₂ := -a) (a₃ := -(c / (2 * t))) (a₄ := -c')
    (a₅ := 0) (c := t / 2) fun g₀ => by
      simp only [Math.fixed_pr, fixed_real hw, fixed_veiled hw, fixed_cloaked, zero_mul, add_zero]
      refine mixed _ _ _ _ _ fun T => ?_
      have k := (key (checkedAt wit g₀) T).trans (add_le_add_left (root_le (mul_nonneg hc ENNReal.toReal_nonneg) ht) _)
      have := le_abs_self (a * (bare' (checkedAt wit g₀) T p - under' (checkedAt wit g₀) T (guarded p)))
      rw [abs_mul, ha, one_mul] at this
      rw [mul_div_right_comm] at k
      simp only [bare', under'] at k this
      linarith
  have a := one 1 abs_one; have b := one (-1) (by simp)
  rw [mul_div_right_comm, abs_le]
  constructor <;> simp only [veilPr] <;> linarith
omit [Fintype P.St] [Fintype (Pt P)] in
include hw in
theorem plays_lower [∀ g, Nonempty (RG g)] {B : Finder P RG α} (c : Counted wide hashed' 1 q d h B) (m : Law.Calls asked' B n) :
    Vole.Plays 1 q d h n (lower wit B) := by
  have ne : ∀ c : Chk P G, Nonempty (Checked P RG c) := fun c => by rcases c with (c | c | c) | c <;> infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) B⟩
  let f : (c : Chk P G) → Asker RG (V P) P.St Unit (Proof (ops P)) (Checked P RG c) :=
    fun | .inl c => call c | .inr s => Option.isSome <$> (wit s).via fun g => call (Ask.other g)
  have side {β : Type} {o : Asked P G → Bool} (ho : ∀ x, o (.other x) = false) {p : Prog G RG β} (hp : NoDraw p) :
      Reads oracle o (p.via fun g => call (R := Told P RG) (Ask.other g)) 0 := by
    induction p with
    | ret => trivial
    | draw => exact hp.elim
    | ask x k ih => exact ⟨rfl, by rw [ho]; rfl, fun r => reads_mono (ih r (hp r)) (Nat.zero_le _)⟩
  refine ⟨?_, lawCalls_mono (Hop.calls_via (k := 1) m fun c => ?_) (by omega)⟩
  · have played := (playing.1 Unit _ _ _ _ _ 1 q d h).2.2.2.1 B c
    have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨Unit, fun _ => pure ((), ()), fun c u => (·, u) <$> f c, fun a _ => pure a⟩ _ _ oracle hashing
      1 q d h 1 0 (0 * n) 0 played (fun
        | .inl (.other g), s, _ => ⟨call (R := Told P RG) (.other g), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
        | .inl (.hash z), s, _ => ⟨call (R := Told P RG) (.hash z), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
        | .inr s, _, _ => ⟨f (.inr s), reads_bind (k := 0) (f := fun a => pure (Option.isSome a)) (side (fun _ => rfl) (hw s)) fun _ => trivial, rfl⟩)
      (fun _ => Lifting.own_of_calls (m := asked') (by rintro ((x | x | x) | x) hx <;> first | rfl | exact (hx rfl).elim) (fun
        | .inl (.prove ..), _, _ => ⟨le_rfl, fun _ => trivial⟩
        | .inl (.other _), _, hx | .inl (.hash _), _, hx | .inr _, _, hx => (hx rfl).elim) m _) fun _ _ => trivial
    have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
    rw [show 0 + 0 * n + 0 + 1 * h = h by ring] at this
    have e (B : Finder P RG α) : (B.serve (fun c u => (·, u) <$> f c) () >>= fun r => pure r.1) = B.via f := by
      induction B with
      | ret => rfl
      | draw ω k ih => exact congrArg _ (funext ih)
      | ask c k ih =>
        simp only [Prog.serve, Prog.via, ← ih, ← bind_eq, LawfulMonad.bind_assoc, bind_map_left]
    have e' := e B
    change Counted _ _ _ _ _ _ (B.serve (fun c u => (·, u) <$> f c) () >>= fun r => pure r.1) at this
    rw [e'] at this
    convert this using 2 with c c <;> cases c <;> rfl
  · rcases c with c | s
    · cases c <;> exact ⟨le_rfl, fun _ => trivial⟩
    · exact lawCalls_map _ (reads_calls (side (fun _ => rfl) (hw s)))
end Vrf.Vole.Cipher

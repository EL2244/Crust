import Vrf.Vole.Proof.Quantum.AnewSim
import Vrf.Vole.Proof.Quantum.Lifts
/-! # Derived coins: the steps put together -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G α : Type} {RG : G → Type}
attribute [local implicit_reducible] hashed hashedFaker
theorem root_le {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) : √u ≤ u / (2 * t) + t / 2 := by
  rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt hu, sq_nonneg (√u - t)]
theorem le_root {y c u k : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (h : ∀ t, 0 < t → y ≤ c * (u / (2 * t) + t / 2) + k) : y ≤ c * √u + k := by
  rcases hu.eq_or_lt with rfl | p
  · refine le_of_forall_pos_le_add fun ε hε => (h (ε / (c + 1)) (by positivity)).trans ?_
    have : c * (ε / (c + 1)) ≤ ε := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    simp only [zero_div, zero_add, Real.sqrt_zero, mul_zero]; nlinarith
  · have := h √u (Real.sqrt_pos.2 p)
    rwa [show u / (2 * √u) + √u / 2 = √u by rw [mul_comm, ← div_div, Real.div_sqrt]; ring] at this
theorem Kit.lost_anewing {κ : Kit R X ζ} (side : Table RG) (wit r) {p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop} {j q d h n τ}
    (hp : Vole.Plays j q d h n p) : lost (play side True τ (κ.anewing wit r κ.simAt) p) ≤ n * κ.F.stuck + n ^ 2 / 2 * (1 / card X.Salt) := by
  refine spoils _ _ _ _ _ _ _ _ side True τ _ p n _ _ ENNReal.toReal_nonneg (by positivity) (by
    convert hp.2 using 2 with c <;> cases c <;> rfl) (fun g s => ?_) fun g s l _ _ => ?_ <;> unfold Kit.anewing <;> cases wit s
  · simp
  · simp only [Option.elim_some, mean_bind, mean_map, Kit.simAt]
    refine mean_le _ fun σ _ => ?_
    erw [← Kit.stuck_eq, Kit.mean_drawn, Kit.keepLaw_eq, mean_bind]
    refine mean_mono _ fun P _ => ?_
    cases κ.found P <;> simp [Kit.outOf, mean_map]
  · simp
  · simp only [Option.elim_some, mean_bind, mean_map, Kit.simAt, Kit.outOf, Option.mem_def, Option.some.injEq, exists_eq_left', mean_const]
    clear * -
    induction l with
    | nil => simp
    | cons y l ih =>
      refine le_trans (mean_mono _ fun σ _ => (ind_mono fun h => List.exists_mem_cons_iff .. |>.1 h).trans (ind_or_le ..)) ?_
      rw [mean_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      refine add_le_add ih ?_
      cases y.2.key with
      | none => simp
      | some k =>
        simp only [Option.some.injEq, eq_comm (a := k), mean_ind_eq, unif_apply]
        rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast card_pos), ENNReal.ofReal_natCast]
theorem plain_quiet {Z P St β : Type} {V : Z → Type} {f : Asker RG V St Unit P β} {k} (u : Law.Plain oraC f k) : Law.Calls proveC f 0 := by
  induction f generalizing k with
  | ret _ => trivial
  | draw => exact u.elim
  | ask x f ih => exact ⟨(by have := u.1; cases x <;> first | rfl | cases this), fun r => lawCalls_mono (ih r (u.2.2 r)) (Nat.zero_le _)⟩
/-- Salts that are shown late, against the simulator. -/
theorem derived_step (D : AnewStep) (fine : ζ.Ok R) [Fintype (Pt R X)] [Fintype R.St] {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {t : X.Tops ≃ T.Tops}
    {sa co} {H : Paths T} {path A ε} {r : X.Sent} (ok : H.Ok ε) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    (wh : (digestKitAt fine t sa co H path A).Whole) (hc : co = .derived r) {wit : Wits R RG} (hw : wit.Valid) {q d h n : ℕ} {M : ℝ} (h0 : 0 < M)
    (h1 : M ≤ card X.Salt) (h2 : M ≤ card X.D) (side : Table RG) (p) (hp : Vole.Plays 1 q d h n p) : let κ := digestKitAt fine t sa co H path A
    let J : ℝ := 4 * R.more + 14
    let x := 2 * J * √(q * d * n / M); let e := J * (h * n / M + n ^ 2 / M) + 2 * n * κ.F.stuck
    let u := hostedPr (κ.late side (fun s => val side (wit s)) r False) Pt.law (fun _ => unif X.Salt) p
    let b := (Env.fixed side).Pr (aside Pt.law ((resalted κ.tells r p).via wit.answer))
    |u - b| ≤ x + e ∧ √u ≤ √(b + e) + x := by
  intro κ J x e u b
  let w0 : Kit.Wit0 R := fun s => val side (wit s)
  simp only [u, b]
  have c := D S R X ζ fine T t sa co H path A ε M r G RG side w0 p 1 q d h n ok hS hR wh (fun s => val_leaves _ (hw s).2) h0 h1 h2 hp
  have l := (Kit.anew_desk (r := r) ok wh side wit hw p).trans (Kit.lost_anewing side w0 r hp)
  rw [Kit.late_false (κ := κ) side w0 ok hc, pr_side]
  simp only [Nat.cast_one, one_mul] at c
  have m : (n : ℝ) ^ 2 / 2 * (1 / card X.Salt) ≤ J * (n ^ 2 / 2 / M) :=
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h0 h1) (by positivity)).trans
      ((mul_one_div ..).trans_le (le_mul_of_one_le_left (by positivity) (by have : (0 : ℝ) ≤ R.more := by positivity
                                                                            simp only [J]; linarith)))
  have ee : J * (h * n / M + n ^ 2 / 2 / M) + n * κ.F.stuck + (n * κ.F.stuck + n ^ 2 / 2 * (1 / card X.Salt)) ≤ e := by
    have : J * (h * n / M + n ^ 2 / M) = J * (h * n / M + n ^ 2 / 2 / M) + J * (n ^ 2 / 2 / M) := by ring
    simp only [e, this]; linarith
  obtain ⟨c1, c2, -⟩ := c
  rw [abs_le] at l c1
  exact ⟨abs_le.2 ⟨by linarith [l.1, l.2, c1.1, c1.2], by linarith [l.1, l.2, c1.1, c1.2]⟩,
    c2.trans (add_le_add (Real.sqrt_le_sqrt (by linarith [l.1])) le_rfl)⟩
theorem derived_gap (D : AnewStep) (fine : ζ.Ok R) [Fintype (Pt R X)] [Fintype R.St] {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {t : X.Tops ≃ T.Tops}
    {sa co} {H : Paths T} {path A ε} {r : X.Sent} (ok : H.Ok ε) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    (wh : (digestKitAt fine t sa co H path A).Whole) (hc : co = .derived r) (hs : sa = .hashed) {E : Env G RG} (hE : Math.Steady E)
    {wit : Wits R RG} (hw : wit.Valid) {B : Quantum.Attacker Unit (Ask G (Pt R X) R.St Unit) (Ask.Reply RG Pt.Ans (Proof (hashed T t (ζ.chain R) sa co))) Prop}
    {q d h n : ℕ} {M : ℝ} (h0 : 0 < M) (h1 : M ≤ card X.Salt) (h2 : M ≤ card X.D) (hB : B.Meets hashC (Law.Plain oraC · 1) q d h)
    (hn : Law.Calls proveC (B.tree ()).skel n) : let κ := digestKitAt fine t sa co H path A
    let sim (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) := (rom E Pt.law).Pr ((resalted κ.tells r p).via wit.answer)
    let J : ℝ := 4 * R.more + 14
    let x := 2 * J * √(q * d * n / M); let e := J * (h * n / M + n ^ 2 / M) + 2 * n * κ.F.stuck
    |(rom E Pt.law).Pr ((B.shadow ()).via (proving wit (ζ.prove κ.O))) - sim (B.shadow ())| ≤
      √(4 * d + 1) * (√(sim (finder wit (Pt.salt · r) B) + e) + x) + x + e := by
  intro κ sim J x e
  have s0 : 0 ≤ κ.F.stuck := ENNReal.toReal_nonneg
  have e0 : 0 ≤ e := by positivity
  let a := aside Pt.law ((B.shadow ()).via (proving wit (ζ.prove κ.O)))
  let b (p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop) := aside Pt.law ((resalted κ.tells r p).via wit.answer)
  have key (side : Table RG) : |(Env.fixed side).Pr a - (Env.fixed side).Pr (b (B.shadow ()))| ≤
      √(4 * d + 1) * (√((Env.fixed side).Pr (b (finder wit (Pt.salt · r) B)) + e) + x) + x + e := by
    let w0 : Kit.Wit0 R := fun s => val side (wit s)
    let tb : Table (Ask.Reply (S := R.St) (W := Unit) RG (Pt.Ans (R := R) (X := X)) (Proof κ.O)) := fun
      | .other g => side g | .hash _ => Classical.arbitrary _ | .prove .. => none
    have step (p) (hp : Vole.Plays 1 q d h n p) := derived_step D fine ok hS hR wh hc hw h0 h1 h2 side p hp
    have g := finder_gap (ans := κ.late side w0 r False) (ans' := κ.late side w0 r True) (point := (Pt.salt · r)) (fun s => (hw s).1) hB
      Pt.law (fun _ => unif X.Salt) tb (fun _ _ => rfl) (κ.late_pointwise side w0 r _) (κ.late_pointwise side w0 r _) (κ.late_same side w0 r)
    have s1 := (step (B.shadow ()) (plays_of (counted_tree hB.1 ((hB.2 ()).mono (fun _ u => Reads.of_plain u fun x hx => by
      cases x <;> first | rfl | cases hx) le_rfl le_rfl le_rfl) (.refl _)) (Quantum.calls_shadow_skel (hB.2 ()) (fun f u => plain_quiet u) hn _))).1
    have s2 := (step _ (finder_plays (wit := wit) (point := (Pt.salt · r)) hB tb hn)).2
    rw [Kit.late_true (κ := κ) side ok hc hs wit hw, ← pr_side, Real.sqrt_mul (by positivity)] at g
    have := mul_le_mul_of_nonneg_left s2 (Real.sqrt_nonneg (4 * d + 1))
    simp only [a]
    rw [abs_le] at g s1 ⊢
    constructor <;> linarith [g.1, g.2, s1.1, s1.2]
  have p0 := (rom E Pt.law).pr_nonneg ((resalted κ.tells r (finder wit (Pt.salt · r) B)).via wit.answer)
  have c0 := Real.sqrt_nonneg (4 * d + 1)
  have lin (p q : Prog G RG Prop) (h : ∀ side : Table RG, (Env.fixed side).Pr p - (Env.fixed side).Pr q ≤
      √(4 * d + 1) * (√((Env.fixed side).Pr (b (finder wit (Pt.salt · r) B)) + e) + x) + x + e) :
      E.Pr p - E.Pr q ≤ √(4 * d + 1) * (√(E.Pr (b (finder wit (Pt.salt · r) B)) + e) + x) + x + e := by
    have := le_root (y := E.Pr p - E.Pr q) (k := √(4 * d + 1) * x + x + e) c0 (add_nonneg (E.pr_nonneg (b (finder wit (Pt.salt · r) B))) e0)
      fun t ht => by
        have := hE.three (p₁ := p) (p₂ := q) (p₃ := b (finder wit (Pt.salt · r) B)) (a₁ := 1) (a₂ := -1) (a₃ := -(√(4 * d + 1) / (2 * t)))
          (c := √(4 * d + 1) * (e / (2 * t) + t / 2) + (√(4 * d + 1) * x + x + e)) fun side => by
            have u := mul_le_mul_of_nonneg_left (root_le (add_nonneg ((Env.fixed side).pr_nonneg (b (finder wit (Pt.salt · r) B))) e0) ht) c0
            have := h side
            rw [add_div] at u
            ring_nf at this u ⊢
            linarith
        rw [add_div]
        ring_nf at this ⊢
        linarith
    linarith
  simp only [sim, rom_pr]
  exact abs_sub_le_iff.2 ⟨lin _ _ fun side => (abs_sub_le_iff.1 (key side)).1, lin _ _ fun side => (abs_sub_le_iff.1 (key side)).2⟩
theorem derived_form (D : AnewStep) (fine : ζ.Ok R) [Fintype (Pt R X)] [Fintype R.St] {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {t : X.Tops ≃ T.Tops}
    {sa co} {H : Paths T} {path ε} {F : Faker (hashed T t (ζ.chain R) sa co)} (eF : F = ζ.fakerOn id rfl H.short H.opening path)
    (A : (hashed T t (ζ.chain R) sa co).Tells F) {r : X.Sent} (ok : H.Ok ε) (hS : S.Exact) (hR : R.Graded (S.dm + 1))
    (wh : (digestKitAt fine t sa co H path (eF ▸ A)).Whole) (hc : co = .derived r) (hs : sa = .hashed) {E : Env G RG} (hE : Math.Steady E)
    {wit : Wits R RG} (hw : wit.Valid) {B : Quantum.Attacker Unit (Ask G (Pt R X) R.St Unit) (Ask.Reply RG Pt.Ans (Proof (hashed T t (ζ.chain R) sa co))) Prop}
    {q d h n : ℕ} {M : ℝ} (h0 : 0 < M) (h1 : M ≤ card X.Salt) (h2 : M ≤ card X.D) {a b c} (hB : B.Meets a (Law.Plain b · 1) q d h)
    (hn : Law.Calls c (B.tree ()).skel n) (ea : a = hashC) (eb : b = oraC) (ec : c = proveC) :
    let sim (p : Asker RG Pt.Ans R.St Unit (Proof (hashed T t (ζ.chain R) sa co)) Prop) :=
      (rom E Pt.law).Pr ((resalted (hashedTells F A) r p).via wit.answer)
    let J : ℝ := 4 * R.more + 14
    let x := 2 * J * √(q * d * n / M); let e := J * (h * n / M + n ^ 2 / M) + 2 * n * F.stuck
    |(rom E Pt.law).Pr ((B.shadow ()).via (proving wit (ζ.prove (hashed T t (ζ.chain R) sa co)))) - sim (B.shadow ())| ≤
      √(4 * d + 1) * (√(sim (finder wit (Pt.salt · r) B) + e) + x) + x + e := by
  subst eF ea eb ec
  exact derived_gap D fine ok hS hR wh hc hs hE hw h0 h1 h2 hB hn
theorem leanDerived_of (D : AnewStep) (P : DerivedPaths) : LeanEndDerived := by
  intro F ζ _ r G RG E wit A q d h n M fine hS hR fin hc hs h0 h1 h2 hE hw hA hn
  have := Fintype.ofFinite (Pt (S := F.S) F.R F.X)
  obtain ⟨H, path, e, ok, wh⟩ := P F ζ fine r hS hc
  exact derived_form (S := F.S) D fine e _ ok hS hR wh hc hs hE hw h0 h1 h2 hA hn (funext fun c => by cases c <;> rfl)
    (funext fun c => by cases c <;> rfl) (funext fun c => by cases c <;> rfl)
theorem anewLifts_holds : AnewLifts := by
  intro S R X G α RG _ T e C sa co F A r p j q d h n k hp a
  have req {m : Probe G (Pt R X) R.St (Bits S.Label) → Bool} {b k} (hs : ∀ s, (m (.said s)).toNat ≤ b) (hk : ∀ x σ, Law.Calls m
      (((hashed T e C sa co).keepAt F x r σ).via fun z => call (R := Probe.Reply R RG Pt.Ans) (.hash z)) k) (s l) :
      Law.Calls m (anewHost (RG := RG) A r (.prove s ()) l) (b + k) := by
    unfold anewHost
    dsimp only
    split
    · trivial
    · refine lawCalls_bind (Hop.calls_call _ (hs s)) fun y => ?_
      split
      · exact (Nat.zero_add k) ▸ lawCalls_bind (a := 0) (fun _ _ => trivial) fun _ => lawCalls_bind (b := 0) (hk _ _) fun _ => trivial
      · trivial
  have rd {m : Probe G (Pt R X) R.St (Bits S.Label) → Bool} (hh : (∀ z, m (.hash z) = false) ∨ ∀ s δ, m (.test s δ) = false) (z l) :
      ∃ f, Reads a m f 1 ∧ anewHost (RG := RG) A r (.hash z) l = (·, l) <$> f := by
    cases z with
    | salt s r' =>
      refine ⟨_, ?_, rfl⟩
      cases l.find? _
      exacts [⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, trivial]
    | _ => exact ⟨_, by rw [show a = Ops.Tells.oracle from funext fun c => by cases c <;> rfl]; exact A.query_reads hh _ _, rfl⟩
  have ne : ∀ c : Ask G (Pt R X) R.St Unit, Nonempty (c.Reply RG Pt.Ans (Proof (hashed T e C sa co))) := fun c => by
    cases c <;> infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  have cnt {m : Probe G (Pt R X) R.St (Bits S.Label) → Bool} {k} (ho : ∀ g, m (.other g) = false)
      (hq : (∀ z, m (.hash z) = false) ∨ ∀ s δ, m (.test s δ) = false) (hs : ∀ s, m (.said s) = false) (hk : ∀ x σ, Law.Calls m
      (((hashed T e C sa co).keepAt F x r σ).via fun z => call (R := Probe.Reply R RG Pt.Ans) (.hash z)) k) :
      Counted a m j q d (h + n * k) (resalted A r p) := by
    have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p hp.1
    have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨_, fun _ => pure ((), []), anewHost (RG := RG) A r, fun a _ => pure a⟩ _ _ a
      m j q d h 1 0 (k * n) 0 played (fun
        | .other g, s, _ => ⟨call (R := Probe.Reply R RG Pt.Ans) (.other g), ⟨rfl, by rw [ho]; rfl, fun _ => trivial⟩, rfl⟩
        | .hash z, s, _ => rd hq z s)
      (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
        | .prove s _, l, _ => (Nat.zero_add k) ▸ req (b := 0) (fun s => by rw [hs]; rfl) hk s l
        | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hp.2 _) fun _ _ => trivial
    have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
    rw [mul_one, show 0 + k * n + 0 + 1 * h = h + n * k by ring] at this
    exact this
  refine ⟨cnt (k := 0) (fun _ => rfl) (.inl fun _ => rfl) (fun _ => rfl) fun _ _ => calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _,
    lawCalls_map _ (calls_serve_le (fun c l => ?_) hp.2 _), fun hk => cnt (fun _ => rfl) (.inr fun _ _ => rfl) (fun _ => rfl) fun x σ =>
      calls_via_one (fun _ => Hop.calls_call _ le_rfl) (hk x σ)⟩
  · cases c with
    | other g => exact ⟨le_rfl, fun _ => trivial⟩
    | hash z =>
      obtain ⟨f, u, e⟩ := rd (m := fun _ => false) (.inl fun _ => rfl) z l
      rw [e]
      refine lawCalls_map _ ?_
      clear e
      generalize 1 = k at u
      induction f generalizing k with
      | ret _ => trivial
      | draw => exact u.elim
      | ask x f ih => exact ⟨(by have := u.1; cases x <;> first | rfl | cases this), fun r => lawCalls_mono (ih r _ (u.2.2 r)) (Nat.zero_le _)⟩
    | prove s _ => exact req (b := 1) (k := 0) (fun _ => Bool.toNat_le _) (fun _ _ => calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _) s l
end Vrf.Vole

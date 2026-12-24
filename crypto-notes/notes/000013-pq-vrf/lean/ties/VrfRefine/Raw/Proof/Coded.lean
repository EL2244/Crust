import VrfRefine.Raw.Statement.Coded
import VrfRefine.Raw.Proof.Games
import VrfRefine.Raw.Proof.Systems
import Vrf.Core.Proof.Recode
/-! # Code with the model's laws at each function -/
noncomputable section
namespace VrfRefine.Raw.Proof
open Classical Common Vrf.Core Vrf.Core.Proof MeasureTheory
variable {S Q : Type} {B : S → Type} {R : Q → Type} {M : (((s : S) → B s) → ℝ) → ℝ → Prop} {E : Env S B}

theorem meanAverages : MeanAverages := fun S B _ β => by
  let : ∀ s, MeasurableSpace (B s) := fun _ => ⊤
  refine ⟨fun p => ⟨((means S B).2 β p).1, ((means S B).2 β p).2.symm⟩, fun f f' u u' h h' => ⟨h.1.sub h'.1, ?_⟩⟩
  rw [integral_sub h.1 h'.1, h.2, h'.2]
/-- The value is the chance of one program, or a difference of two. -/
def IsPr (Γ : Env S B → ℝ) : Prop := ∃ p q, ∀ E, Γ E = E.Pr p - E.Pr q
theorem IsPr.one {Γ : Env S B → ℝ} (p) (h : ∀ E, Γ E = E.Pr p) : IsPr Γ := ⟨p, pure False, fun E => by simp [h, Env.Pr, Env.law_pure]⟩
theorem of_pr (av : Averages M E) (Γ : Env S B → ℝ) (i : IsPr Γ) {f u} (h : ∀ G, Γ (.fixed G) = f G) (e : Γ E = u) : M f u := by
  obtain ⟨p, q, i⟩ := i
  simp only [i] at h e
  exact (funext h : _ = f) ▸ e ▸ av.2 _ _ _ _ (av.1 p) (av.1 q)
section
variable (T : Verifier S B)
theorem pr_wrong (t A) : IsPr (T.wrong · t A) := by unfold Verifier.wrong; exact .one _ fun _ => rfl
theorem pr_forks (A) : IsPr (T.forks · A) := by unfold Verifier.forks; exact .one _ fun _ => rfl
theorem pr_collides (A) : IsPr (T.collides · A) := by unfold Verifier.collides; exact .one _ fun _ => rfl
theorem pr_hits (w A) : IsPr (T.hits · w A) := by unfold Verifier.hits; exact .one _ fun _ => rfl
theorem pr_displays (w A) : IsPr (T.displays · w A) := by unfold Verifier.displays; exact .one _ fun _ => rfl
theorem pr_steers {m N} (χ w) (A : T.Owner m N) : IsPr (T.steers · χ w A) := by unfold Verifier.steers; exact .one _ fun _ => rfl
theorem pr_allowed {m N} (χ w) (A : T.Owner m N) (μ) : IsPr (T.allowed · χ w A μ) := by unfold Verifier.allowed; exact .one _ fun _ => rfl
theorem pr_splits {Y} (l : T.Out → Finset Y) (A) : IsPr (T.splits · l A) := by unfold Verifier.splits; exact .one _ fun _ => rfl
theorem pr_escapes {Y} (l : T.Out → Finset Y) (u A) : IsPr (T.escapes · l u A) := by unfold Verifier.escapes; exact .one _ fun _ => rfl
end
theorem pr_chance (T : System S B) {α : Type} (w : T.Goal α) (A) : IsPr (T.chance · w A) := by unfold System.chance; exact .one _ fun _ => rfl
theorem pr_real (T : System S B) (A) : IsPr (T.real · A) := by unfold System.real; exact .one _ fun _ => rfl
theorem pr_test (T : System S B) (μ A) : IsPr (T.pseudorandom · μ A) := by unfold System.pseudorandom; exact ⟨_, _, fun _ => rfl⟩
theorem pr_gap (T : Scheme S B) (x a) : IsPr (T.gapAt · x a) := by unfold Scheme.gapAt; exact .one _ fun _ => rfl
theorem pr_tgap (T : Tag S B) (x) : IsPr (T.gapAt · x) := by unfold Tag.gapAt; exact .one _ fun _ => rfl
theorem pr_tforks (T : Tag S B) (A) : IsPr (T.forks · A) := by unfold Tag.forks; exact .one _ fun _ => rfl
theorem pr_twrong (T : Tag S B) (t A) : IsPr (T.wrong · t A) := by unfold Tag.wrong; exact .one _ fun _ => rfl
theorem pr_thits (T : Tag S B) (t A) : IsPr (T.hits · t A) := by unfold Tag.hits; exact .one _ fun _ => rfl
theorem pr_rwrong (T : Ring S B) (t A) : IsPr (T.wrong · t A) := by unfold Ring.wrong; exact .one _ fun _ => rfl
theorem pr_exceeds (T : Ring S B) (A) : IsPr (T.exceeds · A) := by unfold Ring.exceeds; exact .one _ fun _ => rfl
theorem pr_rhits (T : Ring S B) (t A) : IsPr (T.hits · t A) := by unfold Ring.hits; exact .one _ fun _ => rfl
theorem twin_same (E : Env Q R) (T : System Q R) (start output act done opens peek) (hd : done = T.done) (ho : opens = T.opens) :
    let U := twin T start output act done opens peek; let U' := T.recode start output act peek
    (∀ A, U'.real E A = U.real E A) ∧ (∀ μ A, U'.pseudorandom E μ A = U.pseudorandom E μ A) ∧
      ∀ n A, U'.chance E (U'.predicts n) A = U.chance E (U.predicts n) A := by
  subst hd ho; exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
/-- The three games on secrets, for a system with the parts of the system over the bridge. -/
theorem secrets {b : Bridge B R} {F} (ex : b.Exact E F) (av : Averages M E) (T : System Q R) (start output act done opens peek)
    (e : start = (system b.read T).start ∧ output = (system b.read T).output ∧ act = (system b.read T).act ∧
      done = (system b.read T).done ∧ opens = (system b.read T).opens ∧ peek = (system b.read T).peek) {real test guess}
    (h : ∀ G, let U := twin (system b.read T) start output act done opens peek
      (∀ A, U.real (.fixed G) A = real G A) ∧ (∀ μ A, U.pseudorandom (.fixed G) μ A = test G μ A) ∧
        ∀ n A, U.chance (.fixed G) (U.predicts n) A = guess G n A) : Secrets b M F T real test guess := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  have s := systems _ _ _ _ b E F ex T
  exact ⟨fun A => of_pr av _ (pr_real (system b.read T) A) (fun G => (h G).1 A) (s.2.2.1 A), fun μ A => of_pr av _ (pr_test (system b.read T) μ A) (fun G => (h G).2.1 μ A) (s.2.2.2.1 μ A),
    fun n A => of_pr av _ (pr_chance (system b.read T) _ A) (fun G => (h G).2.2 n A) (s.2.1 n A)⟩
theorem parts_of {T : System S B} {start output act done opens peek} (e : twin T start output act done opens peek = T) :
    start = T.start ∧ output = T.output ∧ act = T.act ∧ done = T.done ∧ opens = T.opens ∧ peek = T.peek := by
  cases T; simpa only [twin, System.mk.injEq, heq_eq_eq, true_and] using e
theorem codedVerifiers : CodedVerifiers := by
  intro S Q B R b E F ex M av T v T' fit C
  have V G := recodeVerifier _ Unit _ (.fixed G) T' _ (fit G)
  have W := verifiers _ _ _ _ b E F ex T
  exact ⟨fun plain t A => of_pr av _ (pr_wrong T' (truth plain t) A) (fun G => (V G).1 _ A) ((W.2.2.2.2.2.2 plain).1 t A), fun A => of_pr av _ (pr_forks T' A) (fun G => (V G).2.1 A) (W.1 A),
    fun A => of_pr av _ (pr_collides T' A) (fun G => (V G).2.2.1 A) (W.2.1 A), fun w A => of_pr av _ (pr_hits T' w A) (fun G => (V G).2.2.2.1 w A) (W.2.2.1 w A),
    fun w A => of_pr av _ (pr_displays T' w A) (fun G => (V G).2.2.2.2.1 w A) (W.2.2.2.1 w A), fun m N χ w A =>
    ⟨of_pr av _ (pr_steers T' χ w A) (fun G => ((V G).2.2.2.2.2.1 m N χ w A).1) (W.2.2.2.2.1 m N χ w A).1,
      fun μ => of_pr av _ (pr_allowed T' χ w A μ) (fun G => ((V G).2.2.2.2.2.1 m N χ w A).2 μ) ((W.2.2.2.2.1 m N χ w A).2 μ)⟩, fun Y l =>
    ⟨fun A => of_pr av _ (pr_splits T' l A) (fun G => ((recodeVerifier _ Y _ (.fixed G) T' _ (fit G)).2.2.2.2.2.2 l).1 A) (W.2.2.2.2.2.1 Y l A),
      fun plain u A => of_pr av _ (pr_escapes T' l (menu plain u) A) (fun G => ((recodeVerifier _ Y _ (.fixed G) T' _ (fit G)).2.2.2.2.2.2 l).2 _ A) ((W.2.2.2.2.2.2 plain).2 Y l u A)⟩⟩
theorem codedSchemes : CodedSchemes := by
  intro S Q B R b E F ex M av T c fit C
  have V G := recodeScheme _ _ (.fixed G) (T.via b.read) _ _ _ _ (fit G).1 (fit G).2.1 (fit G).2.2.1 (fit G).2.2.2
  have W := schemes _ _ _ _ b E F ex T
  refine ⟨fun x a => of_pr av _ (pr_gap (T.via b.read) x a) (fun G => (V G).1 x a) (W.1 x a), fun U => ⟨?_,
    fun due A => of_pr av _ (pr_chance ((T.via b.read).system U) _ A) (fun G => ((V G).2 U).2.2.1 due A) ((W.2 U).1 due A), fun A => of_pr av _ (pr_chance ((T.via b.read).system U) _ A) (fun G => ((V G).2 U).2.2.2.1 A) ((W.2 U).2.1 A),
    fun A => of_pr av _ (pr_chance ((T.via b.read).system U) _ A) (fun G => ((V G).2 U).2.2.2.2.1 A) ((W.2 U).2.2.1 A), fun A => of_pr av _ (pr_chance ((T.via b.read).system U) _ A) (fun G => ((V G).2 U).2.2.2.2.2 A) ((W.2 U).2.2.2 A)⟩⟩
  let P := (T.via b.read).system U
  refine secrets ex av _ P.start P.output P.act P.done P.opens P.peek (parts_of (system_scheme b.read T U)) fun G => ?_
  have Z := let T' := (C G).system U; twin_same (.fixed G) P T'.start T'.output T'.act T'.done T'.opens T'.peek (by funext a r; cases a <;> rfl) rfl
  exact ⟨fun A => (((V G).2 U).2.1.2.2.1 A).trans (Z.1 A), fun μ A => (((V G).2 U).2.1.2.2.2.1 μ A).trans (Z.2.1 μ A),
    fun n A => (((V G).2 U).2.1.2.1 n A).trans (Z.2.2 n A)⟩
theorem codedTags : CodedTags := by
  intro S Q B R b E F ex M av T c fit C
  have V G := recodeTag _ _ (.fixed G) (tag b.read T) _ _ _ _ _ _ _ (fit G).1 (fit G).2.1 (fit G).2.2.1 (fit G).2.2.2.1 (fit G).2.2.2.2.1
    (fit G).2.2.2.2.2.1 (fit G).2.2.2.2.2.2
  have W := tags _ _ _ _ b E F ex T
  refine ⟨fun xs => of_pr av _ (pr_tgap (tag b.read T) xs) (fun G => (V G).1 xs) (W.1 xs), fun A => of_pr av _ (pr_tforks (tag b.read T) A) (fun G => (V G).2.1 A) (W.2.1 A),
    fun plain t A => of_pr av _ (pr_twrong (tag b.read T) (truth plain t) A) (fun G => (V G).2.2.1 _ A) (W.2.2.2 plain t A), fun w A => of_pr av _ (pr_thits (tag b.read T) w A) (fun G => (V G).2.2.2.1 w A) (W.2.2.1 w A),
    fun n y => ?_⟩
  let P := (tag b.read T).system n y
  refine secrets ex av _ P.start P.output P.act P.done P.opens P.peek (parts_of (system_tag b.read T n y)) fun G => ?_
  have Z := let T' := (C G).system n y; twin_same (.fixed G) P T'.start T'.output T'.act T'.done T'.opens T'.peek (by funext a r; cases a <;> rfl) rfl
  exact ⟨fun A => (((V G).2.2.2.2 n y).2.2.2.1 A).trans (Z.1 A), fun μ A => (((V G).2.2.2.2 n y).2.2.2.2.1 μ A).trans (Z.2.1 μ A),
    fun k A => (((V G).2.2.2.2 n y).2.2.1 k A).trans (Z.2.2 k A)⟩
theorem codedRings : CodedRings := by
  intro S Q B R b E F ex M av T c fit C
  have V G := recodeRing _ _ (.fixed G) (ring b.read T) _ _ _ _ (fit G).1 (fit G).2.1 (fit G).2.2.1 (fit G).2.2.2
  have W := rings _ _ _ _ b E F ex T
  refine ⟨fun plain t A => of_pr av _ (pr_rwrong (ring b.read T) (truth plain t) A) (fun G => (V G).1 _ A) (W.2.2.1 plain t A), fun A => of_pr av _ (pr_exceeds (ring b.read T) A) (fun G => (V G).2.1 A) (W.1 A),
    fun w A => of_pr av _ (pr_rhits (ring b.read T) w A) (fun G => (V G).2.2.1 w A) (W.2.1 w A), fun n y => ?_⟩
  have V G := ((V G).2.2.2 n).1 y
  have W := (W.2.2.2 n).1 y
  refine ⟨?_, fun A => of_pr av _ (pr_chance ((ring b.read T).system n y) _ A) (fun G => (V G).2.2.1 A) (W.1 A), fun A => of_pr av _ (pr_chance ((ring b.read T).system n y) _ A) (fun G => (V G).2.2.2.1 A) (W.2.1 A),
    fun A => of_pr av _ (pr_chance ((ring b.read T).system n y) _ A) (fun G => (V G).2.2.2.2 A) (W.2.2 A)⟩
  let P := (ring b.read T).system n y
  refine secrets ex av _ P.start P.output P.act P.done P.opens P.peek (parts_of (system_ring b.read T n y)) fun G => ?_
  have Z := let T' := (C G).system n y; twin_same (.fixed G) P T'.start T'.output T'.act T'.done T'.opens T'.peek (by funext a r; cases a <;> rfl) rfl
  exact ⟨fun A => ((V G).2.1.2.2.1 A).trans (Z.1 A), fun μ A => ((V G).2.1.2.2.2.1 μ A).trans (Z.2.1 μ A),
    fun k A => ((V G).2.1.2.1 k A).trans (Z.2.2 k A)⟩
end VrfRefine.Raw.Proof

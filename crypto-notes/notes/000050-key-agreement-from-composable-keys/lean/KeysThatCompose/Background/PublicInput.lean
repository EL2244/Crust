import KeysThatCompose.Background.Advice
import KeysThatCompose.Background.RandomCircuits

/-!
# Hiding a bit, given a public input

A public input `w` is drawn from `μ`, and then a bit `a` is presented as a sample from `ν w a`. The bit may be hidden on
nearly all inputs, or only on a noticeable fraction of them. Either kind of hiding survives efficient processing.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter

/-- The public input, together with a sample that depends on it. -/
abbrev withInput {W Y : Type} (μ : Law W) (ν : W → Law Y) : Law (W × Y) := μ.bind fun w => (ν w).map (w, ·)

theorem NearlyAll.mono {W : Type} {μ : Law W} {ε ε' : ℝ} {P Q : W → Prop} (h : NearlyAll μ ε P) (le : ε ≤ ε')
    (imp : ∀ w, P w → Q w) : NearlyAll μ ε' Q :=
  (μ.pr_mono fun w => mt (imp w)).trans (le_trans h le)

/-- Samples that look alike for nearly all public inputs still look alike when they are shown with a random input. -/
theorem NearlyAll.indist {W Y : Type} [Bits W] [Bits Y] {μ : Law W} {ν ν' : W → Law Y} {S : ℕ} {δ ε : ℝ}
    (h : NearlyAll μ δ fun w => ν w ≈[S, ε] ν' w) (nonneg : 0 ≤ ε) : withInput μ ν ≈[S, ε + δ] withInput μ ν' :=
  (Indist.bind_bad μ (bad := fun w => ¬ν w ≈[S, ε] ν' w) nonneg fun w alike =>
    (not_not.1 alike).map_proj (f := (w, ·)) (by fun_prop)).mono le_rfl (add_le_add le_rfl h)

section
variable {W Y : Type} [Bits W] [Bits Y] (μ : Law W) (ν : W → F2 → Law Y)

/-- No circuit of size `S` has advantage above `ε` in telling the bit. -/
def Hides (S : ℕ) (ε : ℝ) : Prop :=
  (μ.bind fun w => (ν w 1).map (w, ·)) ≈[S, ε] μ.bind fun w => (ν w 0).map (w, ·)

/-- For every circuit of size `S`, even with coins, there is a fraction `δ` of the inputs on which its advantage is at
most `ε`. -/
def SometimesHides (δ : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ T : W × Y → Law F2, HasRandomCirc T S → δ ≤ μ.pr fun w => advantage (fun y => T (w, y)) (ν w 1) (ν w 0) ≤ ε

variable {μ ν} {S S' : ℕ} {δ ε ε' : ℝ}

theorem Hides.mono (h : Hides μ ν S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : Hides μ ν S' ε' := Indist.mono h hS hε

theorem SometimesHides.mono (h : SometimesHides μ ν δ S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : SometimesHides μ ν δ S' ε' :=
  fun T hT => (h T (hT.mono hS)).trans (μ.pr_mono fun _ le => le.trans hε)

/-- A hybrid argument: if each of many bits is hidden whatever the others are, then so is their common value. -/
theorem Hides.of_switches {ι : Type} [Fintype ι] [DecidableEq ι] {H : W → (ι → F2) → Law Y}
    (h : ∀ b i, Hides μ (fun w a => H w (Function.update b i a)) S ε) :
    Hides μ (fun w a => H w fun _ => a) S (Fintype.card ι * ε) := by
  let ones (U : Finset ι) (i : ι) : F2 := if i ∈ U then 1 else 0
  have chain := Indist.chain_insert (s := S) (fun _ => 0) (H := fun U => withInput μ fun w => H w (ones U))
    (e := fun _ => ε) (fun i U fresh _ => by
      have raised : Function.update (ones U) i 1 = ones (insert i U) := by
        funext j
        by_cases same : j = i <;> simp [ones, same]
      have step := h (ones U) i
      rwa [Hides, raised, Function.update_eq_self_iff.2 (ite_eq_right fresh).symm] at step) Finset.univ
  simpa [Hides, ones] using chain

end

variable {L : Level} [Robust L] {W Y Z : ℕ → Type} [∀ n, Bits (W n)] [∀ n, Coded (W n)] [∀ n, Coded (Idx (W n))]
  [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, Bits (Z n)] [∀ n, Coded (Z n)]
  [∀ n, Coded (Idx (Z n))] {μ : ∀ n, Law (W n)} {ν : ∀ n, W n → F2 → Law (Y n)} {ν' : ∀ n, W n → F2 → Law (Z n)}
  {f : ∀ n, W n → Y n → Law (Z n)}

/-- The processing may depend on a short parameter `i`, and the bit stays hidden for all its values at once. -/
theorem Hides.process_forall {I : ℕ → Type} [∀ n, Coded (I n)] (h : L fun n => Hides (μ n) (ν n))
    (f : ∀ n, I n → W n → Y n → Law (Z n))
    (hf : PApprox (ext enc fun n => I n × W n × Y n) fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hI : Bounded enc I := by ptime) (hW : PSpace enc W := by ptime) (hY : PSpace enc Y := by ptime)
    (hZ : PSpace enc Z := by ptime) : L fun n S ε => ∀ i, Hides (μ n) (fun w a => (ν n w a).bind (f n i w)) S ε := by
  obtain ⟨gates, few, near⟩ := exists_nearCirc_forall (e := enc) (k := fun n => n)
    (f := fun n i (p : W n × Y n) => (f n i p.1 p.2).map fun z => (p.1, z)) (by ptime) .self hI (hW.prod hY)
    (hW.prod hZ)
  refine reduce_with_loss h (by monotonic) (fun _ _ _ _ _ h hS hε i => (h i).mono hS hε) few (fun _ => 3) (.const 3)
    (.of_forall fun n S ε tiny _ h i => ?_)
  exact ((near n i).indist h).mono le_rfl (by push_cast; linarith)

theorem Hides.process (h : L fun n => Hides (μ n) (ν n))
    (hf : PApprox (ext enc fun n => W n × Y n) fun p => f p.1 p.2.1 p.2.2)
    (eq : ∀ᶠ n in atTop, ∀ w a, ν' n w a = (ν n w a).bind (f n w)) (hW : PSpace enc W := by ptime)
    (hY : PSpace enc Y := by ptime) (hZ : PSpace enc Z := by ptime) : L fun n => Hides (μ n) (ν' n) :=
  Robust.imp (Hides.process_forall h (fun n (_ : Unit) => f n) (by ptime) (.const Unit) hW hY hZ)
    (fun _ _ _ _ _ h hS hε i => (h i).mono hS hε) (eq.mono fun n eq S ε h => by simpa only [Hides, eq] using h ())

/-- A bit that one sample hides is hidden by polynomially many independent samples. -/
theorem Hides.repeated {ι : ℕ → Type} [∀ n, Coded (ι n)] [∀ n, Fintype (ι n)] (h : L fun n => Hides (μ n) (ν n))
    (hν : PApprox (ext enc fun n => W n × F2) fun p => ν p.1 p.2.1 p.2.2) (hι : Listed enc ι)
    (hW : PSpace enc W := by ptime) (hY : PSpace enc Y := by ptime) :
    L fun n => Hides (μ n) fun w a => (ν n w a).iid (ι n) := by
  classical
  refine reduce_with_loss (Hides.process_forall h (fun n (p : (ι n → F2) × ι n) w y =>
    (Law.pi fun i => ν n w (p.1 i)).map fun t => Function.update t p.2 y) (by ptime))
    (fun _ _ _ _ _ h hS hε i => (h i).mono hS hε) (by monotonic) (.const 0) (fun n => Fintype.card (ι n)) (by ptime)
    (.of_forall fun n S ε _ _ planted => Hides.of_switches (H := fun w b => Law.pi fun i => ν n w (b i)) fun b i => ?_)
  convert (planted (b, i)).mono (Nat.le_add_right ..) le_rfl using 3 with w a
  simp only [Function.apply_update fun _ => ν n w]
  exact (Law.pi_update _ i _).trans (Law.bind_comm ..)

theorem SometimesHides.process {δ : ℕ → ℝ} (h : L fun n => SometimesHides (μ n) (ν n) (δ n))
    (hf : PApprox (ext enc fun n => W n × Y n) fun p => f p.1 p.2.1 p.2.2)
    (eq : ∀ᶠ n in atTop, ∀ w a, ν' n w a = (ν n w a).bind (f n w)) (hW : PSpace enc W := by ptime)
    (hY : PSpace enc Y := by ptime) (hZ : PSpace enc Z := by ptime) :
    L fun n => SometimesHides (μ n) (ν' n) (δ n) := by
  obtain ⟨gates, few, near⟩ := exists_nearCirc (e := enc) (k := fun n => n)
    (f := fun n (p : W n × Y n) => (f n p.1 p.2).map fun z => (p.1, z)) (by ptime) .self (hW.prod hY) (hW.prod hZ)
  refine reduce_with_loss h (by monotonic) (by monotonic) few (fun _ => 3) (.const 3)
    (eq.mono fun n eq S ε tiny _ h T hT => ?_)
  -- One circuit processes the sample and then runs the test.
  obtain ⟨T', circ, close⟩ := (near n).bind hT
  refine (h T' circ).trans ((μ n).pr_mono fun w small => ?_)
  have same (a : F2) : |((ν n w a).bind fun y => T' (w, y)).pr (· = 1) -
      ((ν' n w a).bind fun z => T (w, z)).pr (· = 1)| ≤ 1 / 2 ^ n := by
    rw [eq]
    exact Close.bind (ν n w a) (fun y => close (w, y)) (· = 1)
  obtain ⟨_, _⟩ := abs_le.1 (same 0)
  obtain ⟨_, _⟩ := abs_le.1 (same 1)
  obtain ⟨_, _⟩ := abs_le.1 small
  rw [Nat.cast_ofNat]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end KeysThatCompose

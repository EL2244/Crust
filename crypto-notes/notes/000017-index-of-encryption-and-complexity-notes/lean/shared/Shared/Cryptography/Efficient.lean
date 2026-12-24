import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Machine.Circuit
import Shared.Cryptography.Definitions.Algorithms
import Shared.Cryptography.Ensembles
import Shared.Cryptography.Sampling

/-! # Efficient algorithms and the calculus of polynomial time

The tactic `efficient` proves `Efficient`, `Samplable` and `PPT`. An efficient algorithm has circuits of polynomial size,
and so it preserves indistinguishability. -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

section Calculus
universe u
variable {α : Type} [Coded α] {X X' Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (X' a)] [∀ a, Coded (Y a)]

theorem efficient_iff {f : ∀ a, X a → Y a} : Efficient f ↔ PTime (ext enc X) fun p => f p.1 p.2 := polyTime_iff_ptime

theorem samplable_iff {μ : ∀ a, Law (Y a)} : Samplable μ ↔ PSample enc μ := by
  simp only [Samplable, PSample, efficient_iff, polyTime_iff_ptime]

theorem ppt_iff {f : ∀ a, X a → Law (Y a)} : PPT f ↔ PSample (ext enc X) fun p => f p.1 p.2 := samplable_iff

/-- Turns a goal `Efficient f`, `Samplable μ`, `PPT f` or `PolyTime f` into one of the calculus, and runs `ptime`. An
algorithm that is known to be efficient is passed as a rule, as in `efficient [hf.call, hμ.call]`. -/
syntax "efficient" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| efficient $[[$rules,*]]?) => `(tactic|
    (with_reducible first
      | refine efficient_iff.2 ?_ | refine ppt_iff.2 ?_ | refine samplable_iff.2 ?_ | refine polyTime_iff_ptime.2 ?_) <;>
    (try dsimp only [Function.uncurry]) <;> ptime $[[$rules,*]]?)

theorem Efficient.call {f : ∀ a, X a → Y a} (h : Efficient f) ⦃γ : Type u⦄ ⦃e : γ → Tree⦄ ⦃n : γ → α⦄ ⦃x : ∀ c, X (n c)⦄
    (hn : PTime e n) (hx : PTime e x) : PTime e fun c => f (n c) (x c) :=
  (efficient_iff.1 h).pull (fun c => ⟨n c, x c⟩) (PTree.node hn hx)

theorem Efficient.call₂ {f : ∀ a, X a → X' a → Y a} (h : Efficient fun a => Function.uncurry (f a)) ⦃γ : Type u⦄
    ⦃e : γ → Tree⦄ ⦃n : γ → α⦄ ⦃x : ∀ c, X (n c)⦄ ⦃x' : ∀ c, X' (n c)⦄ (hn : PTime e n) (hx : PTime e x) (hx' : PTime e x') :
    PTime e fun c => f (n c) (x c) (x' c) := h.call hn (hx.pair hx')

theorem Samplable.call {μ : ∀ a, Law (Y a)} (h : Samplable μ) ⦃γ : Type u⦄ ⦃e : γ → Tree⦄ ⦃n : γ → α⦄ (hn : PTime e n) :
    PSample e fun c => μ (n c) := (samplable_iff.1 h).pull n hn

theorem PPT.call {f : ∀ a, X a → Law (Y a)} (h : PPT f) ⦃γ : Type u⦄ ⦃e : γ → Tree⦄ ⦃n : γ → α⦄ ⦃x : ∀ c, X (n c)⦄
    (hn : PTime e n) (hx : PTime e x) : PSample e fun c => f (n c) (x c) :=
  (ppt_iff.1 h).pull (fun c => ⟨n c, x c⟩) (PTree.node hn hx)

theorem PPT.call₂ {f : ∀ a, X a → X' a → Law (Y a)} (h : PPT fun a => Function.uncurry (f a)) ⦃γ : Type u⦄ ⦃e : γ → Tree⦄
    ⦃n : γ → α⦄ ⦃x : ∀ c, X (n c)⦄ ⦃x' : ∀ c, X' (n c)⦄ (hn : PTime e n) (hx : PTime e x) (hx' : PTime e x') :
    PSample e fun c => f (n c) (x c) (x' c) := h.call hn (hx.pair hx')

/-- The length of a samplable string can be computed. -/
theorem Samplable.length {m : α → ℕ} {μ : ∀ a, Law (Str (m a))} (h : Samplable μ) : PTime enc m :=
  (samplable_iff.1 h).length

/-- The length of the output can be computed, if some input can. -/
theorem Efficient.length {m : α → ℕ} {f : ∀ a, X a → Str (m a)} (h : Efficient f) {x : ∀ a, X a} (hx : PTime enc x) :
    PTime enc m := .of_listed_fin (h.call PTime.self hx).listed

end Calculus

/-! ## Circuits from algorithms -/

theorem polyBounded_of_pbound {s : ℕ → ℕ} (h : PBound enc s) : PolyBounded s :=
  let ⟨c, hc⟩ := h
  ((((PolyBounded.const 2).mul .id).succ.succ).pow c).mono fun n => by simpa only [size_enc_nat] using hc n

theorem pbound_of_polyBounded {s : ℕ → ℕ} (h : PolyBounded s) : PBound enc s :=
  let ⟨c, hc⟩ := h
  ((PTime.self.pbound.pow c).add (.const c)).of_le hc

/-- Post-processing by a randomized circuit. -/
theorem Indist.bind_random {X Y : Type} [Bits X] [Bits Y] {μ ν : Law X} {f : X → Law Y} {S S' T : ℕ} {ε : ℝ}
    (h : μ ≈[S, ε] ν) (hf : HasRandomCirc f T) (le : S' + T ≤ S) : μ.bind f ≈[S', ε] ν.bind f := by
  obtain ⟨r, -, g, circ, eq⟩ := hf
  rw [funext eq]
  exact Indist.bind_unif fun ρ => h.map (f := fun x => g (x, ρ)) (circ.comp_proj (by fun_prop)) le

variable {X Y A : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))]
  [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))] [∀ n, Coded (A n)]

theorem Efficient.polySize {f : ∀ n, X n → Y n} (h : Efficient f) (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) : PolySize f :=
  ((efficient_iff.1 h).hasCirc hX hY).imp fun _ h => ⟨polyBounded_of_pbound h.1, h.2⟩

/-- Polynomial time with advice of polynomial length gives polynomial size. The advice may include numbers on which the
types depend. -/
theorem PolySize.of_advice {f : ∀ n, X n → Y n} (advice : ∀ n, A n) (short : PSize enc advice)
    (h : ∀ e : ℕ → Tree, (PTime e fun n => n) → PTime e advice →
      PTime (ext e X) (fun p => f p.1 p.2) ∧ PSpace e X ∧ PSpace e Y) : PolySize f := by
  obtain ⟨hf, hX, hY⟩ := h (fun n => .node (enc n) (enc (advice n))) PTree.self.fst PTree.self.snd
  obtain ⟨s, hs, circ⟩ := hf.hasCirc hX hY
  exact ⟨s, polyBounded_of_pbound (hs.pull_of_size id ((PBound.size.add short).add (.const 1))), circ⟩

/-- Part of the input of an efficient algorithm is fixed as advice. -/
theorem Efficient.polySize_fix {f : ∀ n, A n → X n → Y n} (h : Efficient fun n => Function.uncurry (f n)) (a : ∀ n, A n)
    (hA : Bounded enc A := by ptime) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime) :
    PolySize fun n => f n (a n) :=
  .of_advice a (hA.psize a) fun _ hn ha => ⟨h.call₂ hn.weaken ha.weaken .var, hX.pull id hn, hY.pull id hn⟩

theorem PPT.hasRandomCirc {f : ∀ n, X n → Law (Y n)} (h : PPT f) (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) (short : Bounded enc X := by ptime) :
    ∃ s, PolyBounded s ∧ ∀ n, HasRandomCirc (f n) (s n) := by
  obtain ⟨r, g, hr, hg, eq⟩ := (ppt_iff.1 h).common (Z := fun n _ => Y n) short
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := enc) (f := fun n (p : X n × Str (r n)) => g n p.1 p.2) (by ptime) (by ptime) hY
  exact ⟨_, polyBounded_of_pbound (hr.pbound.add hs), fun n =>
    ⟨r n, Nat.le_add_right .., _, (circ n).mono (Nat.le_add_left ..), eq n⟩⟩

/-- Post-processing in probabilistic polynomial time. -/
theorem Indistinguishable.ppt {L : Level} [L.IsStandard] {μ ν : ∀ n, Law (X n)} {f : ∀ n, X n → Law (Y n)}
    (h : Indistinguishable μ ν L) (hf : PPT f) (hX : PSpace enc X := by ptime) (hY : PSpace enc Y := by ptime)
    (short : Bounded enc X := by ptime) :
    Indistinguishable (fun n => (μ n).bind (f n)) (fun n => (ν n).bind (f n)) L :=
  let ⟨_, hs, circ⟩ := hf.hasRandomCirc hX hY short
  h.reduce hs (.const 1) (.of_forall fun n _ _ h => by simpa using h.bind_random (circ n) le_rfl)

/-- What fools circuits also fools algorithms. -/
theorem Indistinguishable.uniformly {μ ν : ∀ n, Law (X n)} (h : Indistinguishable μ ν) (hX : PSpace enc X := by ptime)
    (short : Bounded enc X := by ptime) : UniformlyIndistinguishable μ ν := fun _ hD => by
  have := indistinguishable_iff_negligible.1 (h.ppt hD hX (.const F2) short) (fun _ b => b) (.of_isProj fun _ => IsProj.id)
  simpa only [negligible_def, advantage, abs_abs] using this

end Cryptography

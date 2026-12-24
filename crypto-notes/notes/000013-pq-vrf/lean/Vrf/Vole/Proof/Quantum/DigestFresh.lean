import Vrf.Vole.Proof.Quantum.Gaps
/-! # Kernels on points that are new -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Qrom Late Function Nizk
open scoped ENNReal
variable {Z P α : Type} {V : Z → Type} [Fintype Z] (ν : (z : Z) → PMF (V z))
abbrev Kern (V : Z → Type) (P : Type) := Table V → PMF (Option P × Over V)
/-- The kernel f with new values at the points that A marks. -/
def onNew (A : Z → Prop) (f : Kern V P) : Kern V P := fun g => (pi ν).bind fun B => (f (patch A B g)).map fun y => (y.1, Late.cover A B y.2)
def Over.or (A B : Over V) : Over V := fun z => (A z).or (B z)
variable {ν} {A A' : Z → Prop} {f f' : Kern V P} {g : Table V}
theorem onNew_bind (ξ : PMF α) (f : α → Kern V P) : onNew ν A (fun T => ξ.bind (f · T)) g = ξ.bind fun x => onNew ν A (f x) g :=
  ext_mean fun φ => by simp only [onNew, mean_bind, mean_map]; exact mean_comm ..
/-- A first write of uniform values at new points is not seen. -/
theorem onNew_write (ξ : PMF α) (O : Table V → α → Over V) (inside : ∀ B v z, O B v z ≠ none → A z)
    (law : ∀ φ : Table V → ℝ≥0∞, (mean (pi ν) fun B => mean ξ fun v => φ (Late.fill (O B v) B)) = mean (pi ν) φ)
    (h : ∀ B, f' (patch A B g) = ξ.bind fun v => (f (Late.fill (O B v) (patch A B g))).map fun y => (y.1, Over.or y.2 (O B v))) :
    onNew ν A f' g = onNew ν A f g := by
  refine ext_mean fun φ => ?_
  simp only [onNew, h, mean_bind, mean_map]
  conv_rhs => rw [← law]
  refine congrArg _ (funext fun B => congrArg _ (funext fun v => ?_))
  rw [Kit.fill_patch (inside B v)]
  refine congrArg _ (funext fun y => congrArg (fun w => φ (y.1, w)) (funext fun z => ?_))
  simp only [Late.cover, Over.or, Late.fill]
  by_cases a : A z
  · cases y.2 z <;> cases O B v z <;> simp [a]
  · simp [a, show O B v z = none from by_contra fun n => a (inside B v z n)]

/-! ## Requests with a prologue -/
variable {St K N D : Type}
abbrev Srv (V : Z → Type) (St P K : Type) := Table V → St → PMF (Out V P K)
/-- A prologue gives a slot, a note and writes, and f goes on from them. -/
def led (π : Table V → St → PMF (Option (K × N) × Over V)) (f : St → K → N → Kern V P) : Srv V St P K := fun g s =>
  (π g s).bind fun y => y.1.elim (.pure ⟨none, none, y.2, False⟩) fun a =>
    (f s a.1 a.2 (Late.fill y.2 g)).map fun x => ⟨x.1, some a.1, Over.or x.2 y.2, False⟩
variable (ν) in
/-- Kernels with one law on new prefixes give games in the relation. -/
def Renews (game : Srv V St P K → ℝ) (D : Type) [Fintype D] [Nonempty D] (rel : ℝ → ℝ → Prop) : Prop :=
  ∀ (pre : Z → Option D) (f f' : Table V → St → D → PMF (Out V P K)),
    (∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y ∧ f' g s y = f' g' s y) →
    (∀ g s y r, r ∈ (f g s y).support ∨ r ∈ (f' g s y).support → ∀ z y', pre z = some y' → y' ≠ y → r.writes z = none) →
    renewed ν pre f = renewed ν pre f' → rel (game fun g s => (unif D).bind (f g s)) (game fun g s => (unif D).bind (f' g s))
structure Grading (rel : ℕ → ℝ → ℝ → Prop) : Prop where
  refl : ∀ a, rel 0 a a
  symm : ∀ i a b, rel i a b → rel i b a
  trans : ∀ i j a b c, rel i a b → rel j b c → rel (i + j) a c
variable {π : Table V → St → PMF (Option (K × N) × Over V)}
omit [Fintype Z] in
theorem led_bind (ξ : PMF α) (f : α → St → K → N → Kern V P) :
    led π (fun s k r g => ξ.bind (f · s k r g)) = fun g s => ξ.bind fun y => led π (f y) g s := by
  funext g s
  refine ext_mean fun φ => ?_
  simp only [led, mean_bind]
  rw [mean_comm ξ]
  refine congrArg _ (funext fun y => ?_)
  cases y.1 with
  | none => simp only [Option.elim_none, mean_const]
  | some y => simp only [Option.elim_some, mean_bind, mean_map]
theorem led_renews [Fintype D] [Nonempty D] {game : Srv V St P K → ℝ} {rel} (rule : Renews ν game D rel) (pre : Z → Option D)
    (reads : ∀ g g', (∀ z, pre z = none → g z = g' z) → π g = π g')
    (writes : ∀ g s, ∀ y ∈ (π g s).support, ∀ z, pre z ≠ none → y.2 z = none) (f f' : D → St → K → N → Kern V P)
    (near : ∀ g g' y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → ∀ s k r, f y s k r g = f y s k r g' ∧ f' y s k r g = f' y s k r g')
    (own : ∀ y s k r g x, x ∈ (f y s k r g).support ∨ x ∈ (f' y s k r g).support → ∀ z y', pre z = some y' → x.2 z ≠ none → y' = y)
    (same : ∀ y s k r g, onNew ν (pre · = some y) (f y s k r) g = onNew ν (pre · = some y) (f' y s k r) g) :
    rel (game (led π fun s k r g => (unif D).bind (f · s k r g))) (game (led π fun s k r g => (unif D).bind (f' · s k r g))) := by
  rw [led_bind, led_bind]
  have o (f : St → K → N → Kern V P) (g s r) (hr : r ∈ (led π f g s).support) (z) (hz : pre z ≠ none) (n : r.writes z ≠ none) :
      ∃ k r g, ∃ x ∈ (f s k r g).support, x.2 z ≠ none := by
    obtain ⟨⟨y, O⟩, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases y with
    | none => rw [(PMF.mem_support_pure_iff ..).1 hr] at n; exact (n (writes g s _ hy z hz)).elim
    | some y =>
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨_, _, _, x, hx, fun e => n (by simp only [Over.or, e]; exact writes g s _ hy z hz)⟩
  refine rule pre (fun g s y => led π (f y) g s) (fun g s y => led π (f' y) g s)
    (fun g g' s y e => ?_) (fun g s y r hr z y' e ne => by_contra fun c => ne ?_) ?_
  · have (O : Over V) := near (Late.fill O g) (Late.fill O g') y fun z n => Kit.fill_congr (e z n)
    simp only [led, reads g g' fun z n => e z (.inr n), fun O s k r => (this O s k r).1, fun O s k r => (this O s k r).2, and_self]
  · rcases hr with hr | hr <;> obtain ⟨k, r, g, x, hx, m⟩ := o _ _ _ _ hr z (by rw [e]; nofun) c
    exacts [own _ _ _ _ _ x (.inl hx) z y' e m, own _ _ _ _ _ x (.inr hx) z y' e m]
  · funext g s y
    refine ext_mean fun φ => ?_
    have pk (B) : π (patch (pre · = some y) B g) = π g := reads _ _ fun z n => if_neg (by simp [n])
    simp only [renewed, led, pk, mean_bind, mean_map]
    rw [mean_comm, mean_comm (pi ν)]
    refine le_antisymm (mean_mono _ fun ⟨x, O⟩ hx => le_of_eq ?_) (mean_mono _ fun ⟨x, O⟩ hx => ge_of_eq ?_) <;> cases x with
    | none => rfl
    | some x =>
      have w (z) (n : pre z = some y) : O z = none := writes g s _ hx z (by rw [n]; nofun)
      have a (B) : Late.fill O (patch (pre · = some y) B g) = patch (pre · = some y) B (Late.fill O g) := funext fun z => by
        by_cases n : pre z = some y <;> simp [Late.fill, patch, n, w]
      have b (B T) : Late.cover (pre · = some y) B (Over.or T O) = Over.or (Late.cover (pre · = some y) B T) O := funext fun z => by
        by_cases n : pre z = some y <;> simp [Late.cover, Over.or, n, w]
      simpa only [Option.elim_some, onNew, mean_bind, mean_map, a, b] using
        congrArg (mean · fun w => φ ⟨w.1, some x.1, Over.or w.2 O, False⟩) (same y s x.1 x.2 (Late.fill O g))
end Vrf.Vole

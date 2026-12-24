import Vrf.Math.Late.Main
/-! # Rewriting a slice that the coins name

Two kernels that have one law on fresh slices give games within 2 √(W η), whatever the number of slots. -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
variable {G Z St P K : Type} {RG : G → Type} {V : Z → Type}
structure Slices (V : Z → Type) (St K : Type) where
  (N X : Type) (slot : Z → Option K) (pick : Table V → St → PMF (Option (K × N))) (coins : K → PMF X)
  (A : Z → Prop) (slice : K → X → Table V → Z → Prop)
/-- What was written, and the table B on S. -/
def cover (S : Z → Prop) (B : Table V) (T : Over V) : Over V := fun z => (T z).or (if S z then some (B z) else none)
namespace Slices
variable (Γ : Slices V St K) [Fintype Z] (ν : (z : Z) → PMF (V z))
abbrev Kernel (P : Type) := K → Γ.N → St → Γ.X → Table V → PMF (Option P × Over V)
@[reducible] def slots (f : Γ.Kernel P) : Slots V St P K where
  N := Γ.N
  X := Γ.X
  W := Γ.X × Table V
  U := Unit
  slot := Γ.slot
  pick := Γ.pick
  coins := Γ.coins
  cell k := (Γ.coins k).bind fun x => (pi ν).map (x, ·)
  rest _ := .pure ()
  plant k w _ g := (w.1, patch (Γ.slice k w.1 g) w.2 g)
  stuck _ := False
  left := f
  both k r s w g := (f k r s w.1 (patch (Γ.slice k w.1 g) w.2 g)).map fun y => (y.1, y.2, cover (Γ.slice k w.1 g) w.2 y.2)
def Near (k : K) (g g' : Table V) : Prop := ∀ z, Γ.slot z = some k ∨ Γ.slot z = none → g z = g' z
structure Ok (good : Table V → Prop) (η : ℝ) : Prop where
  pick : ∀ g g', (∀ z, Γ.slot z = none → g z = g' z) → Γ.pick g = Γ.pick g'
  inside : ∀ k x g z, Γ.slice k x g z → Γ.slot z = some k ∧ Γ.A z
  reads : ∀ k x g g', (∀ z, Γ.slot z = some k → ¬ Γ.A z → g z = g' z) → Γ.slice k x g = Γ.slice k x g'
  rare : ∀ k g z, good g → mean (Γ.coins k) (fun x => ind (Γ.slice k x g z)) ≤ .ofReal η
structure Fits (f : Γ.Kernel P) : Prop where
  near : ∀ k r s x g g', Γ.Near k g g' → f k r s x g = f k r s x g'
  own : ∀ k r s x g, ∀ y ∈ (f k r s x g).support, ∀ z k', Γ.slot z = some k' → k' ≠ k → y.2 z = none
/-- The kernel on a fresh slice. -/
def anew (f : Γ.Kernel P) (k : K) (r : Γ.N) (s : St) (x : Γ.X) (g : Table V) : PMF (Option P × Over V) := (pi ν).bind fun B =>
  (f k r s x (patch (Γ.slice k x g) B g)).map fun y => (y.1, cover (Γ.slice k x g) B y.2)
variable {Γ ν} {good η}
theorem slots_ok (ok : Γ.Ok good η) {f : Γ.Kernel P} (fit : Γ.Fits f) : (Γ.slots ν f).Ok (pi ν) good η := by
  refine ⟨fun k => ext_mean fun φ => ?_, ok.pick, fun k w u g g' h => ⟨rfl, fun z n => ?_⟩, fun k w u g z n => ?_, fit.near,
    fun g s k r _ w _ u _ _ => ?_, fun k r s w g y hy z => ?_, fun k g z hg _ => ?_, fun g s k r _ w _ _ _ y hy z hz => ?_⟩
  · simp only [mean_bind, mean_map, mean_pure]
    refine congrArg _ (funext fun x => ?_)
    rw [mean_comm, ← mean_patch ν Γ.A, ← mean_patch ν Γ.A fun g => φ (x, g)]
    refine congrArg _ (funext fun g => ?_)
    rw [← mean_patch ν (Γ.slice k x g) fun B => φ (x, patch Γ.A B g)]
    refine congrArg _ (funext fun g' => congrArg _ (funext fun B => ?_))
    rw [ok.reads k x (patch Γ.A g' g) g fun z _ n => if_neg n]
    refine congrArg (fun t => φ (x, t)) (funext fun z => ?_)
    by_cases a : Γ.slice k x g z
    · simp [patch, a, (ok.inside _ _ _ _ a).2]
    · simp [patch, a]
  · simp only [patch, ok.reads k w.1 g g' fun z a _ => h z (.inl a), h z n]
  · exact if_neg fun a => n (ok.inside _ _ _ _ a).1
  · rw [PMF.map_comp]; exact (PMF.map_id _).symm
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have n (e : Γ.slot z ≠ some k) : cover (Γ.slice k w.1 g) w.2 a.2 z = a.2 z := by
      rw [cover, if_neg fun b => e (ok.inside _ _ _ _ b).1, Option.or_none]
    exact ⟨fun e => (n (by rw [show Γ.slot z = none from e]; nofun)).symm, fun k' e ne => ⟨fit.own _ _ _ _ _ _ ha z k' e ne,
      (n (by rw [show Γ.slot z = some k' from e]; exact fun h => ne (Option.some.inj h))).trans (fit.own _ _ _ _ _ _ ha z k' e ne)⟩⟩
  · simp only [mean_bind, mean_map, mean_pure]
    exact (mean_mono _ fun x _ => mean_le _ fun B _ => ind_mono fun n => by_contra fun a => n (if_neg a)).trans (ok.rare k g z hg)
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rw [mean_pure, ind_neg]
    · exact zero_le
    · refine not_not.2 ?_
      simp only [cover, patch]
      cases a.2 z <;> split_ifs <;> rfl
theorem right_eq (f : Γ.Kernel P) : (Γ.slots ν f).serveR = (Γ.slots ν (Γ.anew ν f)).serveL := by
  funext g s
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | ⟨k, r⟩
  · rfl
  · exact ext_mean fun φ => by simp only [Option.elim_some, anew, mean_bind, mean_map]
/-- **Rewriting.** -/
theorem rewriteCost [Fintype K] (side : Table RG) (once : Prop) (ok : Γ.Ok good η) {f f' : Γ.Kernel P} (fit : Γ.Fits f) (fit' : Γ.Fits f')
    (same : ∀ g s k r, some (k, r) ∈ (Γ.pick g s).support → ∀ x, Γ.anew ν f k r s x g = Γ.anew ν f' k r s x g)
    {p : Asker RG V St Unit P Prop} {j q d h : ℕ} (h0 : 0 ≤ η) (hp : Plays j q d h p) :
    |won (play side once (pi ν) (Γ.slots ν f).serveL p) - won (play side once (pi ν) (Γ.slots ν f').serveL p)| ≤
      2 * (cost j q d h η + (mean (pi ν) fun g => ind (¬ good g)).toReal +
        lost (play side once (pi ν) (Γ.slots ν (Γ.anew ν f)).serveL p)) := by
  have a := plantsCost side once _ good _ p h0 (slots_ok (ν := ν) ok fit) hp
  have b := plantsCost side once _ good _ p h0 (slots_ok (ν := ν) ok fit') hp
  have e : (Γ.slots ν (Γ.anew ν f')).serveL = (Γ.slots ν (Γ.anew ν f)).serveL := by
    funext g s
    refine bind_congr_support _ fun y hy => ?_
    rcases y with _ | ⟨k, r⟩
    · rfl
    · simp only [Option.elim_some, same g s k r hy]
  rw [right_eq] at a b
  rw [e] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem rewrite [Fintype K] (side : Table RG) (once : Prop) (ok : Γ.Ok good η) {f f' : Γ.Kernel P} (fit : Γ.Fits f) (fit' : Γ.Fits f')
    (same : ∀ g s k r, some (k, r) ∈ (Γ.pick g s).support → ∀ x, Γ.anew ν f k r s x g = Γ.anew ν f' k r s x g)
    {p : Asker RG V St Unit P Prop} {j q d h : ℕ} (h0 : 0 ≤ η) (hp : Plays j q d h p) :
    |won (play side once (pi ν) (Γ.slots ν f).serveL p) - won (play side once (pi ν) (Γ.slots ν f').serveL p)| ≤
      2 * (√(Core.work (j * q) d h * η) + (mean (pi ν) fun g => ind (¬ good g)).toReal +
        lost (play side once (pi ν) (Γ.slots ν (Γ.anew ν f)).serveL p)) :=
  (rewriteCost side once ok fit fit' same h0 hp).trans (by linarith [cost_le (j := j) (q := q) (d := d) (h := h) (ε := η)])
end Slices
/-- The kernel on a fresh prefix. -/
def renewed {D : Type} [Fintype Z] (ν : (z : Z) → PMF (V z)) (pre : Z → Option D) (f : Table V → St → D → PMF (Out V P K)) 
    (g : Table V) (s : St) (y : D) :
    PMF (Out V P K) := (pi ν).bind fun B => (f (patch (pre · = some y) B g) s y).map fun r =>
  { r with writes := cover (pre · = some y) B r.writes }
/-- Two kernels with one law on fresh prefixes. -/
theorem refreshCost {D : Type} [Fintype Z] [Fintype D] [Nonempty D] (side : Table RG) (once : Prop) (ν : (z : Z) → PMF (V z))
    (pre : Z → Option D) (f f' : Table V → St → D → PMF (Out V P K)) {p : Asker RG V St Unit P Prop} {j q d h n : ℕ}
    (hp : Plays j q d h p) (hn : Law.Calls (· matches .prove ..) p n)
    (near : ∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y ∧ f' g s y = f' g' s y)
    (own : ∀ g s y r, r ∈ (f g s y).support ∨ r ∈ (f' g s y).support → ∀ z y', pre z = some y' → y' ≠ y → r.writes z = none)
    (same : renewed ν pre f = renewed ν pre f') :
    |won (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p) - won (play side once (pi ν) (fun g s => (unif D).bind (f' g s)) p)| ≤
      2 * (cost j q d h (n / Fintype.card D) + n ^ 2 / 2 / Fintype.card D) := by
  have a := prefixesCost side once ν pre f p hp hn (fun g g' s y e => (near g g' s y e).1)
    fun g s y r hr => own g s y r (.inl hr)
  have b := prefixesCost side once ν pre f' p hp hn (fun g g' s y e => (near g g' s y e).2)
    fun g s y r hr => own g s y r (.inr hr)
  have e (f : Table V → St → D → PMF (Out V P K)) : (fun g s => (unif D).bind fun y => (pi ν).bind fun B =>
      (f (patch (pre · = some y) B g) s y).map fun r => ({ r with writes := fun z => (r.writes z).or (if pre z = some y then some (B z)
        else none) } : Out V P K)) = fun g s => (unif D).bind (renewed ν pre f g s) := by
    unfold renewed cover; congr!
  rw [e] at a b
  rw [← same] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]
theorem refresh {D : Type} [Fintype Z] [Fintype D] [Nonempty D] (side : Table RG) (once : Prop) (ν : (z : Z) → PMF (V z))
    (pre : Z → Option D) (f f' : Table V → St → D → PMF (Out V P K)) {p : Asker RG V St Unit P Prop} {j q d h n : ℕ}
    (hp : Plays j q d h p) (hn : Law.Calls (· matches .prove ..) p n)
    (near : ∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y ∧ f' g s y = f' g' s y)
    (own : ∀ g s y r, r ∈ (f g s y).support ∨ r ∈ (f' g s y).support → ∀ z y', pre z = some y' → y' ≠ y → r.writes z = none)
    (same : renewed ν pre f = renewed ν pre f') :
    |won (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p) - won (play side once (pi ν) (fun g s => (unif D).bind (f' g s)) p)| ≤
      2 * (√(Core.work (j * q) d h * (n / Fintype.card D)) + n ^ 2 / 2 / Fintype.card D) :=
  (refreshCost side once ν pre f f' hp hn near own same).trans
    (by linarith [cost_le (j := j) (q := q) (d := d) (h := h) (ε := n / Fintype.card D)])
end Vrf.Late

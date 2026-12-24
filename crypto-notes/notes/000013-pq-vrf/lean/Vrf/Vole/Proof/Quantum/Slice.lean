import Vrf.Vole.Proof.Quantum.Slot
import Vrf.Math.Late.Slices
/-! # Step 1: the lacking labels and the answers to the counters are written when the proof is made -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} {G : Type} {RG : G → Type}
/-- A part of the commitments that does not depend on the witness, with the chance η at most on good tables. -/
structure Keys (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (η : ℝ) where
  (M : Type) (mark : S.Leaves S.Com → M) (key : X.Salt → T.Tops → Tab X R → M) (good : Tab X R → Prop)
  eq : ∀ σ a δ g, mark (comsOf g σ (val g (T.grow σ a δ))) = key σ a g
  near : ∀ σ a g g', (∀ z, z.isTree σ → g z = g' z) → key σ a g = key σ a g'
  spread : ∀ g σ k, good g → mean (unif T.Tops) (fun a => ind (key σ a g = k)) ≤ .ofReal η
def Marks.keys {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} [Fintype (Pt R X)] {η β} (M : Marks T η β) : Keys T η :=
  ⟨M.M, M.mark, M.key, M.good, M.eq, M.near, M.spread⟩
attribute [local implicit_reducible] hashed hashedFaker
namespace Kit
variable (κ : Kit R X ζ)
def found' (P : Plan X) : Option (Fin κ.C.counters × S.Chal) := κ.F.found P
/-- The prover's commitments, and the labels that the verifier lacks at the challenge of the plan. -/
def coms (g : Tab X R) (σ : X.Salt) (w : Bits S.Wit) (a : κ.T.Tops) : S.Leaves S.Com := comsOf g σ (val g (κ.T.grow σ a (w ∘ .inl)))
def labPos (g : Tab X R) (σ : X.Salt) (w : Bits S.Wit) (a : κ.T.Tops) (P : Plan X) : Option (S.E → Bits S.Label) :=
  (κ.found' P).bind fun y => (val g (κ.T.reveal σ a (w ∘ .inl) y.2)).map fun o => lacking g σ y.2 (κ.seeds g σ y.2 o) w
    fun i => g (.leaf σ i (part y.2 i) (val g (κ.T.grow σ a (w ∘ .inl)) i (part y.2 i)))
def labs (g : Tab X R) (σ : X.Salt) (w : Bits S.Wit) (a : κ.T.Tops) (P : Plan X) (y : S.E → Bits S.Mask) : Ov X R :=
  (κ.labPos g σ w a P).elim (fun _ => none) fun l => labOv σ (X.tag (κ.coms g σ w a)) l y
def lastOf (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) : X.D := κ.d (val g (κ.front (s, r.2.2) r.2.1 σ k)).1
def reply (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) := val g (κ.rest (s, r.2.2) r.2.1 r.1 σ k)
/-- The prover that writes new values at the lacking labels, and the plan at its last digest. -/
def midAt (g : Tab X R) (s : R.St) (σ : X.Salt) (r : Note R X) (k : κ.Coin) (P : Plan X) (y : S.E → Bits S.Mask) :
    Option (Proof κ.O) × Ov X R :=
  let A := κ.labs g σ r.2.1 k.1 P y; let B := planOv (κ.lastOf (Late.fill A g) s σ r k) P
  (κ.reply (Late.fill B (Late.fill A g)) s σ r k, B.or A)
def midK (σ : X.Salt) (r : Note R X) (s : R.St) (a : κ.T.Tops) (g : Tab X R) : PMF (Option (Proof κ.O) × Ov X R) :=
  (unif (Plan X)).bind fun P => (unif _).bind fun k => (unif _).map (κ.midAt g s σ r (a, k) P)
def plainK (σ : X.Salt) (r : Note R X) (s : R.St) (a : κ.T.Tops) (g : Tab X R) : PMF (Option (Proof κ.O) × Ov X R) :=
  (unif _).map fun k => (κ.reply g s σ r (a, k), fun _ => none)
/-- A desk whose requests draw uniform tops and run the kernel f. -/
def topped (wit : Wit0 R) (f : X.Salt → Note R X → R.St → κ.T.Tops → Tab X R → PMF (Option (Proof κ.O) × Ov X R)) :=
  κ.serving wit fun g s σ r => (unif κ.T.Tops).bind fun a => (f σ r s a g).map fun y => ⟨y.1, some σ, y.2, False⟩
def mid (wit : Wit0 R) := κ.topped wit κ.midK
variable {κ}
theorem topped_plain (wit : Wit0 R) : κ.topped wit κ.plainK = κ.fresh wit := by
  refine congrArg _ (funext fun g => funext fun s => funext fun σ => funext fun r => ext_mean fun φ => ?_)
  simp only [plainK, mean_bind, mean_map]
  rw [mean_unif_prod]; rfl
theorem labs_ne {g σ w a P y} {z : Pt R X} (e : κ.labs g σ w a P y z ≠ none) : ∃ k l, z = .label σ (X.tag (κ.coms g σ w a)) k l := by
  unfold labs at e
  cases h : κ.labPos g σ w a P <;> rw [h] at e
  · exact (e rfl).elim
  · exact (labOv_ne e).imp fun _ h => ⟨_, h⟩
theorem law_labs [Fintype (Pt R X)] {ν : (z : Pt R X) → PMF z.Ans} (hν : ∀ σ t k l, ν (.label σ t k l) = unif _) (g σ w a P)
    (φ : Tab X R → ℝ≥0∞) : (mean (pi ν) fun B => mean (unif _) fun y => φ (Late.fill (κ.labs g σ w a P y) B)) = mean (pi ν) φ := by
  unfold labs
  cases κ.labPos g σ w a P with
  | none => exact congrArg _ (funext fun B => mean_const _ (φ B))
  | some l => exact (law_labOv hν σ (fun _ => _) (fun _ => l) (fun _ _ _ => ⟨rfl, rfl⟩) φ).symm
theorem fill_patch {Z : Type} {V : Z → Type} {A : Z → Prop} {T : Over V} (h : ∀ z, T z ≠ none → A z) (B g : Table V) :
    Late.fill T (patch A B g) = patch A (Late.fill T B) g := by
  funext z
  by_cases a : A z
  · simp [Late.fill, patch, a]
  · simp [Late.fill, patch, a, show T z = none from by_contra fun n => a (h z n)]
theorem cover_fill {Z : Type} {V : Z → Type} {A : Z → Prop} {T : Over V} (h : ∀ z, T z ≠ none → A z) (B : Table V) :
    Late.cover A B T = Late.cover A (Late.fill T B) fun _ => none := by
  funext z
  by_cases a : A z
  · simp only [Late.cover, Late.fill, if_pos a]; cases T z <;> rfl
  · simp [Late.cover, a, show T z = none from by_contra fun n => a (h z n)]
variable [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε) {g g' : Tab X R} {σ : X.Salt}
include ok
theorem coms_congr (h : ∀ z, z.isTree σ → g z = g' z) (w a) : κ.coms g σ w a = κ.coms g' σ w a := by
  rw [coms, coms, (ok.grow ..).2 g g' fun z n => h z (node_tree n)]
  funext i j; exact congrArg Prod.fst (h _ rfl)
theorem labs_congr (h : ∀ z, z.isTree σ → g z = g' z) (w a P) : κ.labs g σ w a P = κ.labs g' σ w a P := by
  have n := fun z n => h z (node_tree n)
  have : κ.labPos g σ w a P = κ.labPos g' σ w a P := by
    have l : ∀ c s t, lacking g σ c s w t = lacking g' σ c s w t := fun c s t => by
      have : tapesOf g σ c s t = tapesOf g' σ c s t := by funext i j; simp only [tapesOf, h (.leaf σ i j _) rfl]
      funext k; rw [lacking, lacking, this]
    rw [labPos, labPos, (ok.grow σ _ _).2 g g' n]
    simp only [l, (ok.reveal σ _ _ _).2 g g' n, seeds_congr ok n, fun i j s => h (.leaf σ i j s) rfl]
  funext y; rw [labs, labs, this, coms_congr ok h]
theorem midAt_congr (h : ∀ z, κ.Mine σ z → g z = g' z) (h' : ∀ d i, κ.I σ d → g (.grind (κ.d d) i) = g' (.grind (κ.d d) i) ∧
    g (.delta (κ.d d) i) = g' (.delta (κ.d d) i)) (s r k P y) : κ.midAt g s σ r k P y = κ.midAt g' s σ r k P y := by
  have f := fun A => front_congr ok (g := Late.fill A g) (g' := Late.fill A g') (fun z n => fill_congr (h z n)) (s, r.2.2) r.2.1 k
  simp only [midAt, ← labs_congr ok (fun z n => h z (.inl n)), lastOf, ← fun A => (f A).1]
  refine congrArg (·, _) (rest_congr ok (fun z n => fill_congr (fill_congr (h z n))) (fun i => ?_) _)
  have := h' _ i (front_congr ok (g' := Late.fill (planOv (κ.d (val (Late.fill (κ.labs g σ r.2.1 k.1 P y) g)
    (κ.front (s, r.2.2) r.2.1 σ k)).1) P) (Late.fill (κ.labs g σ r.2.1 k.1 P y) g)) (fun _ _ => rfl) (s, r.2.2) r.2.1 k).2
  exact ⟨fill_congr (fill_congr this.1), fill_congr (fill_congr this.2)⟩
theorem mine_last {z : Pt R X} (n : κ.Mine σ z) : ¬ z.isLast := by
  rcases n with n | n | n
  · cases z <;> first | exact id | exact n.elim
  · cases z <;> first | exact id | exact n.elim
  · have := κ.chain.sub _ _ n; cases z <;> first | exact id | exact this.elim
omit ok
variable (κ) {η : ℝ} (K : Keys κ.T η) (wit : Wit0 R) (slot : Pt R X → Option X.Salt) (cm : κ.C.D → S.Leaves S.Com)
/-- The slice of a salt and a key: labels and last points whose commitments have that key. -/
@[reducible] def slices : Slices (Pt.Ans (R := R) (X := X)) R.St X.Salt where
  N := Note R X
  X := κ.T.Tops
  slot := slot
  pick := κ.pick wit
  coins _ := unif _
  A z := ¬ ∃ σ, z.isTree σ
  slice σ a g z := (∃ C k l, z = .label σ (X.tag C) k l ∧ K.mark C = K.key σ a g) ∨
    ∃ h i, κ.I σ h ∧ (z = .grind (κ.d h) i ∨ z = .delta (κ.d h) i) ∧ K.mark (cm h) = K.key σ a g
variable {κ K wit slot cm} (ru : κ.Runs slot cm) (inj : Injective X.tag)
include ru inj in
theorem slices_ok : (κ.slices K wit slot cm).Ok K.good η := by
  refine ⟨fun g g' h => pick_congr (fun z n => h z (ru.salt z n)) wit, fun σ a g z h => ?_, fun σ a g g' h => ?_, fun σ g z hg => ?_⟩
  · rcases h with ⟨C, k, l, rfl, -⟩ | ⟨h, i, I, rfl | rfl, -⟩
    exacts [⟨ru.own σ _ (.inr (.inl rfl)), nofun⟩, ⟨(ru.last σ h i I).1, nofun⟩, ⟨(ru.last σ h i I).2, nofun⟩]
  · simp only [K.near σ a g g' fun z n => h z (ru.own σ z (.inl n)) fun c => c ⟨σ, n⟩]
  · by_cases e : ∃ a, (κ.slices K wit slot cm).slice σ a g z
    · obtain ⟨a₀, e⟩ := e
      refine le_trans (mean_mono _ fun a _ => ind_mono fun h => ?_) (K.spread g σ (K.key σ a₀ g) hg)
      rcases h with ⟨C, k, l, rfl, h⟩ | ⟨d, i, -, rfl | rfl, h⟩ <;> rcases e with ⟨C', k', l', e, h'⟩ | ⟨d', i', -, e | e, h'⟩ <;>
        first | (injection e with _ e; rw [← h, ← h', inj e]) | (injection e with e; rw [← h, ← h', ru.inj e]) | cases e
    · exact ((mean_ind_eq_zero ..).2 fun a _ n => e ⟨a, n⟩).trans_le zero_le
include ok ru
theorem plain_fits : (κ.slices K wit slot cm).Fits κ.plainK := by
  refine ⟨fun σ r s a g g' h => congrArg (PMF.map · _) (funext fun k => congrArg (·, _) ?_), fun σ r s a g y hy z _ _ _ => ?_⟩
  · have i := (front_congr ok (g := g) (g' := g) (σ := σ) (fun _ _ => rfl) (s, r.2.2) r.2.1 (a, k)).2
    exact rest_congr ok (fun z n => h z (.inl (ru.own σ z n))) (fun j => ⟨h _ (.inl (ru.last σ _ j i).1), h _ (.inl (ru.last σ _ j i).2)⟩) _
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
theorem mid_inside (σ r s a g k P y z) (h : (κ.midAt g s σ r (a, k) P y).2 z ≠ none) : (κ.slices K wit slot cm).slice σ a g z := by
  by_cases e : κ.labs g σ r.2.1 a P y z = none
  · obtain ⟨i, e⟩ := planOv_ne (h := κ.lastOf (Late.fill (κ.labs g σ r.2.1 a P y) g) s σ r (a, k)) (P := P) (z := z) fun n => h (by
      show (planOv _ P z).or (κ.labs g σ r.2.1 a P y z) = none
      rw [n, e]; rfl)
    refine .inr ⟨_, i, (front_congr ok (g' := Late.fill (κ.labs g σ r.2.1 a P y) g) (fun _ _ => rfl) ..).2, e, ?_⟩
    rw [ru.front, K.eq]
    exact K.near _ _ _ _ fun z n => fill_none (by_contra fun c => by obtain ⟨_, _, rfl⟩ := labs_ne c; exact n)
  · obtain ⟨k, l, rfl⟩ := labs_ne e
    exact .inl ⟨_, k, l, rfl, K.eq ..⟩
theorem mid_fits (inj : Injective X.tag) : (κ.slices K wit slot cm).Fits κ.midK := by
  refine ⟨fun σ r s a g g' h => ?_, fun σ r s a g y hy z k' e ne => by_contra fun n => ne ?_⟩
  · unfold midK
    refine congrArg _ (funext fun P => congrArg _ (funext fun k => congrArg (PMF.map · _) (funext fun y => ?_)))
    exact midAt_congr ok (fun z n => h z (.inl (ru.own σ z n))) (fun d i I => ⟨h _ (.inl (ru.last σ _ i I).1), h _ (.inl (ru.last σ _ i I).2)⟩) ..
  · obtain ⟨P, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨k, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact Option.some.inj (e.symm.trans ((slices_ok ru inj).inside _ _ _ _ (mid_inside ok ru _ _ _ _ _ _ _ _ _ n)).1)
theorem anew_eq (inj : Injective X.tag) {ν : (z : Pt R X) → PMF z.Ans} (hν : ∀ z, (¬ ∃ σ, z.isTree σ) → ν z = z.law) (σ r s a g) :
    (κ.slices K wit slot cm).anew ν κ.plainK σ r s a g = (κ.slices K wit slot cm).anew ν κ.midK σ r s a g := by
  refine ext_mean fun φ => ?_
  set A := (κ.slices K wit slot cm).slice σ a g with hA
  have tr (B) (z) (n : z.isTree σ) : patch A B g z = g z := if_neg fun c => ((slices_ok ru inj).inside _ _ _ _ c).2 ⟨σ, n⟩
  have sl (B) : (κ.slices K wit slot cm).slice σ a (patch A B g) = A :=
    (slices_ok ru inj).reads σ a _ g fun z _ n => if_neg fun c => n ((slices_ok ru inj).inside _ _ _ _ c).2
  let ψ (k) (B : Tab X R) := φ (κ.reply (patch A B g) s σ r (a, k), Late.cover A B fun _ => none)
  let Ψ (k) (P) (B : Tab X R) := ψ k (Late.fill (planOv (κ.lastOf (patch A B g) s σ r (a, k)) P) B)
  have one (B k P y) : φ ((κ.midAt (patch A B g) s σ r (a, k) P y).1, Late.cover A B (κ.midAt (patch A B g) s σ r (a, k) P y).2) =
      Ψ k P (Late.fill (κ.labs g σ r.2.1 a P y) B) := by
    have i := mid_inside (K := K) (wit := wit) ok ru σ r s a (patch A B g) k P y
    rw [sl] at i
    rw [cover_fill i]
    simp only [midAt, labs_congr ok (tr B)] at i ⊢
    have i1 : ∀ z, κ.labs g σ r.2.1 a P y z ≠ none → A z := fun z n => i z fun e => n (Option.or_eq_none_iff.1 e).2
    rw [fill_patch i1] at i ⊢
    rw [fill_patch fun z n => i z fun e => n (Option.or_eq_none_iff.1 e).1, fill_or]
  simp only [Slices.anew, plainK, midK, mean_bind, mean_map]
  refine (mean_comm ..).trans (Eq.trans ?_ (((mean_comm ..).trans (congrArg _ (funext fun P => mean_comm ..))).trans (mean_comm ..)).symm)
  refine congrArg _ (funext fun k => Eq.trans ?_ (congrArg (mean (unif (Plan X))) (funext fun P =>
    (law_labs (fun _ _ _ _ => hν _ nofun) g σ r.2.1 a P (Ψ k P)).symm.trans
      (congrArg _ (funext fun B => congrArg _ (funext fun y => (one B k P y).symm))))))
  rw [mean_comm (unif (Plan X))]
  exact law_plan (fun z n => hν z (by cases z <;> first | exact n.elim | nofun)) (fun B => κ.lastOf (patch A B g) s σ r (a, k))
    (fun B B' h => congrArg (fun x => κ.d (Prod.fst x)) (front_congr ok (g := patch A B g) (g' := patch A B' g)
      (fun z n => by rw [patch, patch, h z (mine_last ok n)]) ..).1) (ψ k)
/-- **Step 1** on a running transcript. -/
theorem slice_step (inj : Injective X.tag) {ν : (z : Pt R X) → PMF z.Ans} (hν : ∀ z, (¬ ∃ σ, z.isTree σ) → ν z = z.law) (side : Table RG)
    (once : Prop) {p : Asker RG Pt.Ans R.St Unit (Proof κ.O) Prop} {j q d h : ℕ} (h0 : 0 ≤ η) (hp : Late.Plays j q d h p) :
    |won (play side once (pi ν) (κ.fresh wit) p) - won (play side once (pi ν) (κ.mid wit) p)| ≤
      2 * (√(Core.work (j * q) d h * η) + (mean (pi ν) fun g => ind (¬ K.good g)).toReal +
        lost (play side once (pi ν) (κ.topped wit ((κ.slices K wit slot cm).anew ν κ.plainK)) p)) := by
  rw [← topped_plain]
  exact Slices.rewrite side once (slices_ok ru inj) (plain_fits ok ru) (mid_fits ok ru inj)
    (fun g s σ r _ a => anew_eq ok ru inj hν σ r s a g) h0 hp
end Kit
end Vrf.Vole

import Vrf.Math.Late.Slices
import Common.Ladder.Proof.Merge
import Common.Tools.Given
/-! # A chain of fresh prefixes

A request reads a uniform prefix, then a point under it that gives the next prefix, and so on. All points under these prefixes
may be drawn anew for each request. -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Vrf.Late Function
open scoped ENNReal
variable {G Z St X P K : Type} {RG : G → Type} {V : Z → Type}
/-- The mark of requests. -/
def asks : Ask G Z St Unit → Bool | .prove .. => true | _ => false
/-- Points have prefixes of kind i in D i. -/
structure Kinds (Z : Type) where
  (D : ℕ → Type) [fin : ∀ i, Fintype (D i)] [ne : ∀ i, Nonempty (D i)] (pre : (i : ℕ) → Z → Option (D i))
  apart : ∀ i j z, pre i z ≠ none → pre j z ≠ none → i = j
attribute [instance] Kinds.fin Kinds.ne
namespace Kinds
variable (C : Kinds Z)
def Marked (z : Z) : Prop := ∃ i, C.pre i z ≠ none
/-- The points under the first k of the prefixes y. -/
def Under (k : ℕ) (y : (i : ℕ) → C.D i) (z : Z) : Prop := ∃ i < k, C.pre i z = some (y i)
/-- The tables agree on these points and on those with no prefix. -/
def Agree (k : ℕ) (y : (i : ℕ) → C.D i) (T T' : Table V) : Prop := ∀ z, ¬ C.Marked z ∨ C.Under k y z → T z = T' z
variable [Fintype Z] (ν : (z : Z) → PMF (V z))
/-- New values at the points with a prefix. -/
def laws (g : Table V) (z : Z) : PMF (V z) := if C.Marked z then ν z else .pure (g z)
/-- A request with coins x on the table T reads the prefixes y and gives f. -/
structure Run (V : Z → Type) (St X P K : Type) where
  (ξ : St → PMF X) (y : St → X → Table V → (i : ℕ) → C.D i) (f : St → X → Table V → Out V P K)
variable {C} (Γ : C.Run V St X P K) (k : ℕ)
/-- The request on the table of the game. -/
def Run.old (g : Table V) (s : St) : PMF (Out V P K) := (Γ.ξ s).map (Γ.f s · g)
/-- Its record with the table T written under its prefixes. -/
def Run.wide (s : St) (x : X) (T : Table V) : Out V P K :=
  { Γ.f s x T with writes := Late.cover (C.Under k (Γ.y s x T)) T (Γ.f s x T).writes }
/-- The request on a table of its own. -/
def Run.new (g : Table V) (s : St) : PMF (Out V P K) := (Γ.ξ s).bind fun x => (pi (C.laws ν g)).map (Γ.wide k s x)
structure Run.Ok : Prop where
  reads : ∀ i s x T T', C.Agree i (Γ.y s x T) T T' → Γ.y s x T i = Γ.y s x T' i
  even : ∀ i < k, ∀ g s, ((Γ.ξ s).bind fun x => (pi (C.laws ν g)).map (Γ.y s x · i)) = unif _
  near : ∀ s x T T', C.Agree k (Γ.y s x T) T T' → Γ.f s x T = Γ.f s x T'
  own : ∀ s x T z, (Γ.f s x T).writes z ≠ none → C.Under k (Γ.y s x T) z
/-- The price of one kind of prefix. -/
def price (W n D : ℝ) : ℝ := √(W * (n / D)) + n ^ 2 / 2 / D

variable {Γ k ν}
omit [Fintype Z] in
theorem Under.marked {y z} (h : C.Under k y z) : C.Marked z := let ⟨i, _, e⟩ := h; ⟨i, by rw [e]; nofun⟩
theorem laws_off {g T : Table V} (h : T ∈ (pi (C.laws ν g)).support) {z} (n : ¬ C.Marked z) : T z = g z := by
  have := mem_pi h z
  rwa [laws, if_neg n, PMF.mem_support_pure_iff] at this
theorem Run.Ok.same (ok : Γ.Ok ν k) {s x T T' j} (h : C.Agree j (Γ.y s x T) T T') (i) (l : i ≤ j) : Γ.y s x T i = Γ.y s x T' i :=
  ok.reads i s x T T' fun z n => h z (n.imp_right fun ⟨a, b, c⟩ => ⟨a, b.trans_le l, c⟩)
theorem Run.Ok.under (ok : Γ.Ok ν k) {s x T T' j} (h : C.Agree j (Γ.y s x T) T T') {i} (l : i ≤ j + 1) :
    C.Under i (Γ.y s x T) = C.Under i (Γ.y s x T') := funext fun z => propext
  (exists_congr fun a => and_congr_right fun b => by rw [ok.same h a (by omega)])
variable (Γ) in
/-- The first j prefixes are new. -/
def Run.stage (j : ℕ) (g : Table V) (s : St) (w : X × Table V) : Out V P K :=
  let A := C.Under j (Γ.y s w.1 w.2); let r := Γ.f s w.1 (patch A w.2 g); { r with writes := Late.cover A w.2 r.writes }
variable (Γ ν) in
def Run.both (g : Table V) (s : St) : PMF (X × Table V) := (Γ.ξ s).bind fun x => (pi (C.laws ν g)).map (x, ·)
theorem Run.both_off {g s w} (h : w ∈ (Γ.both ν g s).support) {z} (n : ¬ C.Marked z) : w.2 z = g z := by
  obtain ⟨x, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨T, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact laws_off m n
theorem Run.agree_patch {g s w} (h : w ∈ (Γ.both ν g s).support) (j) (y) (g' : Table V) (e : ∀ z, ¬ C.Marked z → g z = g' z) :
    C.Agree j y w.2 (patch (C.Under j y) w.2 g') := fun z n => by
  unfold patch; split
  · rfl
  · next m => rw [← e z (n.resolve_right m)]; exact both_off h (n.resolve_right m)
theorem redraw_kind (j) (g : Table V) (F : Table V → ℝ≥0∞) :
    (mean (pi (C.laws ν g)) fun T => mean (pi ν) fun B => F (patch (C.pre j · ≠ none) B T)) = mean (pi (C.laws ν g)) F := by
  rw [← mean_patch (C.laws ν g) (C.pre j · ≠ none) F]
  refine congrArg _ (funext fun T => ?_)
  rw [← mean_map _ (patch (C.pre j · ≠ none) · T), ← mean_map _ (patch (C.pre j · ≠ none) · T), map_patch, map_patch]
  congr 2; funext z
  split
  · next h => exact (if_pos ⟨j, h⟩).symm
  · rfl
variable (side : Table RG) {p : Asker RG V St Unit P Prop} {j q d h n : ℕ} (hp : Plays j q d h p)
  (hn : Law.Calls asks p n) (ok : Γ.Ok ν k)
include hp hn ok
theorem hop {i} (l : i < k) : |won (play side False (pi ν) (fun g s => (Γ.both ν g s).map (Γ.stage i g s)) p) -
    won (play side False (pi ν) (fun g s => (Γ.both ν g s).map (Γ.stage (i + 1) g s)) p)| ≤
    price (Core.work (j * q) d h) n (Fintype.card (C.D i)) := by
  let Y (s : St) (w : X × Table V) := Γ.y s w.1 w.2 i
  have ev (g s) : (Γ.both ν g s).map (Y s) = unif _ := by
    rw [← ok.even i l g s, Run.both, PMF.map_bind]; simp only [PMF.map_comp]; rfl
  have mem {g s y w} (m : w ∈ (given (Γ.both ν g s) (Y s · = y)).support) : w ∈ (Γ.both ν g s).support ∧ Y s w = y :=
    ⟨support_given_subset m, Ladder.given_spec _ (Y s) (by rw [ev]; exact PMF.mem_support_uniformOfFintype _) m⟩
  have split (g s) (Φ : C.D i → X × Table V → ℝ≥0∞) : (mean (unif _) fun y => mean (given (Γ.both ν g s) (Y s · = y)) (Φ y)) =
      mean (Γ.both ν g s) fun w => Φ (Y s w) w := by
    conv_rhs => rw [← Ladder.map_bind_given (Γ.both ν g s) (Y s), ev, mean_bind]
    exact congrArg _ (funext fun y => mean_congr _ fun w m => by rw [(mem m).2])
  have off {z} (m : ¬ C.Marked z) : C.pre i z = none := by_contra fun c => m ⟨i, c⟩
  have bo {g g' : Table V} (e : ∀ z, ¬ C.Marked z → g z = g' z) (s) : Γ.both ν g s = Γ.both ν g' s := by
    have : C.laws ν g = C.laws ν g' := funext fun z => by unfold laws; split; rfl; rw [e z ‹_›]
    rw [Run.both, this, Run.both]
  have key {g s w} (m : w ∈ (Γ.both ν g s).support) {z y'} (e : C.pre i z = some y')
      (u : C.Under k (Γ.y s w.1 (patch (C.Under i (Γ.y s w.1 w.2)) w.2 g)) z) : y' = Y s w := by
    obtain ⟨a, -, b⟩ := u
    obtain rfl := C.apart a i z (by rw [b]; nofun) (by rw [e]; nofun)
    rw [← ok.same (Run.agree_patch m a _ g fun _ _ => rfl) a le_rfl] at b
    exact Option.some.inj (e.symm.trans b)
  have := prefixes _ _ _ _ _ _ _ _ side False ν (C.pre i)
    (fun g s y => (given (Γ.both ν g s) (Y s · = y)).map (Γ.stage i g s)) p j q d h n hp
      (by convert hn using 2 with c; cases c <;> rfl) (fun g g' s y e => ?_) fun g s y r hr z y' e ne => ?_
  · unfold price
    convert this using 5
    · funext g s
      exact ext_mean fun φ => by simp only [mean_bind, mean_map]; exact (split g s fun _ w => φ (Γ.stage i g s w)).symm
    · funext g s
      refine ext_mean fun φ => ?_
      have b (B y) : Γ.both ν (patch (C.pre i · = some y) B g) s = Γ.both ν g s := bo (fun z m => if_neg (by rw [off m]; nofun)) s
      simp only [mean_bind, mean_map, b]
      simp only [mean_comm (pi ν)]
      rw [split g s, Run.both]
      simp only [mean_bind, mean_map]
      refine congrArg _ (funext fun x => (redraw_kind (ν := ν) i g _).symm.trans (mean_congr _ fun T hT => congrArg _ (funext fun B => ?_)))
      have a : C.Agree i (Γ.y s x T) T (patch (C.pre i · ≠ none) B T) := fun z m => (if_neg fun c => m.elim (· ⟨i, c⟩)
        fun ⟨a, b, e⟩ => b.ne (C.apart a i z (by rw [e]; nofun) c)).symm
      have u (z) : C.Under (i + 1) (Γ.y s x T) z ↔ C.Under i (Γ.y s x T) z ∨ C.pre i z = some (Γ.y s x T i) :=
        ⟨fun ⟨a, b, c⟩ => (Nat.lt_succ_iff_lt_or_eq.1 b).imp (⟨a, ·, c⟩) fun e => by subst e; exact c,
          fun c => c.elim (fun ⟨a, b, c⟩ => ⟨a, by omega, c⟩) (⟨i, by omega, ·⟩)⟩
      have t : patch (C.Under (i + 1) (Γ.y s x T)) (patch (C.pre i · ≠ none) B T) g =
          patch (C.Under i (Γ.y s x T)) T (patch (C.pre i · = some (Γ.y s x T i)) B g) := funext fun z => by
        by_cases c : C.Under i (Γ.y s x T) z
        · rw [patch, if_pos ((u z).2 (.inl c)), ← a z (.inr c), patch, if_pos c]
        · by_cases e : C.pre i z = some (Γ.y s x T i) <;> simp [patch, u, c, e]
      simp only [Run.stage, ← ok.under a le_rfl, t, Y]
      congr 2; funext z
      simp only [Late.cover, Option.or_assoc]
      congr 1
      by_cases c : C.Under i (Γ.y s x T) z
      · rw [if_pos ((u z).2 (.inl c)), ← a z (.inr c), if_pos c]; rfl
      · by_cases e : C.pre i z = some (Γ.y s x T i) <;> simp [patch, u, c, e]
  · rw [← bo (fun z m => e z (.inr (off m))) s]
    refine ext_mean fun φ => ?_
    simp only [mean_map]
    refine mean_congr _ fun w m => ?_
    simp only [Run.stage]
    rw [ok.near s w.1 _ (patch (C.Under i (Γ.y s w.1 w.2)) w.2 g') fun z c => ?_]
    rw [patch, patch, e z ?_]
    cases a : C.pre i z with
    | none => exact .inr rfl
    | some y' => exact .inl (congrArg some ((key (mem m).1 a (c.resolve_left (· ⟨i, by rw [a]; nofun⟩))).trans (mem m).2))
  · obtain ⟨w, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    simp only [Run.stage, Late.cover]
    rw [if_neg fun ⟨a, b, c⟩ => b.ne (C.apart a i z (by rw [c]; nofun) (by rw [e]; nofun)), Option.or_none]
    exact by_contra fun c => ne ((key (mem m).1 e (ok.own _ _ _ _ c)).trans (mem m).2)
/-- **The chain.** -/
theorem chain : |won (play side False (pi ν) Γ.old p) - won (play side False (pi ν) (Γ.new ν k) p)| ≤
    ∑ i ∈ Finset.range k, price (Core.work (j * q) d h) n (Fintype.card (C.D i)) := by
  have all (i) (l : i ≤ k) : |won (play side False (pi ν) Γ.old p) -
      won (play side False (pi ν) (fun g s => (Γ.both ν g s).map (Γ.stage i g s)) p)| ≤
      ∑ i ∈ Finset.range i, price (Core.work (j * q) d h) n (Fintype.card (C.D i)) := by
    induction i with
    | zero =>
      have : (fun g s => (Γ.both ν g s).map (Γ.stage 0 g s)) = Γ.old := funext₂ fun g s => ext_mean fun φ => by
        have u (y) : C.Under 0 y = fun _ => False := funext fun z => by simp [Under]
        have a (T) : patch (fun _ => False) T g = g := funext fun z => if_neg id
        have b (T) (O : Over V) : Late.cover (fun _ => False) T O = O := funext fun z => by simp [Late.cover]
        simp only [Run.both, Run.old, Run.stage, mean_bind, mean_map, u, a, b, mean_const]
      simp [this]
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact (abs_sub_le ..).trans (add_le_add (ih (by omega)) (hop side hp hn ok l))
  convert all k le_rfl using 5
  funext g s
  refine ext_mean fun φ => ?_
  simp only [Run.new, Run.both, mean_bind, mean_map]
  refine mean_congr _ fun x hx => mean_congr _ fun T hT => ?_
  have m : (x, T) ∈ (Γ.both ν g s).support := (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_map_iff ..).2 ⟨T, hT, rfl⟩⟩
  simp only [Run.stage, Run.wide, ← ok.near s x T _ (Run.agree_patch m k _ g fun _ _ => rfl)]
end Kinds
end Vrf.Ring.Hide

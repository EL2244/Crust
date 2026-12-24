import Vrf.Hash.Bias.Proof.Chance
import Common.OracleGames.Proof.ReprogramWhole
/-! Tables laid over a random oracle, early draws of many points, and points merged into one with a long answer. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Function
variable {X Y K ι α : Type} [Fintype Y] [Nonempty Y]
local notation "ν" => fun _ => unif Y

theorem ask_some {x : X} {v : Y} (k : Y → Program X Y α) {T : X → Option Y} (h : T x = some v) :
    lazy ν (.ask x k) T = lazy ν (k v) T := lazy_ask_some (V := fun _ => Y) k h
theorem ask_none {x : X} (k : Y → Program X Y α) {T : X → Option Y} (h : T x = none) :
    lazy ν (.ask x k) T = (unif Y).bind fun v => lazy ν (k v) (update T x (some v)) := lazy_ask_none (V := fun _ => Y) k h
def lay (F T : X → Option Y) (x : X) : Option Y := (F x).or (T x)
def reads (F : X → Option Y) (x : X) : Program X Y Y := (F x).elim (call x) pure
theorem lazy_reads (F : X → Option Y) (p : Program X Y α) (T) : lazy ν (p.via (reads F)) T = lazy ν p (lay F T) := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask x k ih =>
    cases hF : F x with
    | some y =>
      rw [ask_some k (v := y) (by simp [lay, hF]), ← ih]
      simp only [Prog.via, reads, hF]; rfl
    | none =>
      have e : (Prog.ask x k).via (reads F) = .ask x fun y => (k y).via (reads F) := by
        simp only [Prog.via, reads, hF]; rfl
      rw [e]
      cases hT : T x with
      | some y => rw [ask_some _ hT, ask_some k (v := y) (by simp [lay, hF, hT]), ih]
      | none =>
        rw [ask_none _ hT, ask_none k (by simp [lay, hF, hT])]
        refine congrArg _ (funext fun y => (ih ..).trans (congrArg _ (funext fun z => ?_)))
        by_cases h : z = x <;> simp [lay, update, h, hF]
/-- Names that belong to one point each. -/
def Names (spot : X → Option ι) : Prop := ∀ x x' i, spot x = some i → spot x' = some i → x = x'
variable [Fintype ι] [DecidableEq ι]
theorem fill_on {spot : X → Option ι} (hs : Names spot) (p : Program X Y α) {T : X → Option Y}
    (hT : ∀ x i, spot x = some i → T x = none) (s : Finset ι) :
    ((unif (ι → Y)).bind fun ω => lazy ν p (lay (fun x => ((spot x).filter (· ∈ s)).map ω) T)) = lazy ν p T := by
  induction s using Finset.induction_on with
  | empty =>
    have (ω : ι → Y) : lay (fun x => ((spot x).filter (· ∈ (∅ : Finset ι))).map ω) T = T :=
      funext fun x => by cases h : spot x <;> simp [lay, h, Option.filter]
    simp only [this, PMF.bind_const]
  | insert i s hi ih =>
    rw [← ih]
    by_cases h : ∃ x, spot x = some i
    · obtain ⟨x, hx⟩ := h
      rw [← Reprogram.unif_update i, PMF.bind_comm]
      refine congrArg _ (funext fun ω => ?_)
      rw [← fill p (z := x) (by simp [lay, hx, hi, hT x i hx, Option.filter])]
      refine congrArg _ (funext fun y => congrArg _ (funext fun z => ?_))
      by_cases e : z = x
      · simp [lay, e, hx, Option.filter]
      · rw [update_of_ne e]
        cases hz : spot z with
        | none => simp [lay, hz]
        | some j =>
          have : j ≠ i := fun c => e (hs _ _ _ (c ▸ hz) hx)
          by_cases hj : j ∈ s <;> simp [lay, hz, Option.filter, this, hj]
    · refine congrArg _ (funext fun ω => congrArg _ (funext fun z => ?_))
      cases hz : spot z with
      | none => simp [lay, hz]
      | some j =>
        have : j ≠ i := fun c => h ⟨z, c ▸ hz⟩
        simp [lay, hz, Option.filter, this]
/-- Undrawn points may be drawn all at once. -/
theorem fill_all {spot : X → Option ι} (hs : Names spot) (p : Program X Y α) {T : X → Option Y}
    (hT : ∀ x i, spot x = some i → T x = none) :
    ((unif (ι → Y)).bind fun ω => lazy ν p (lay (fun x => (spot x).map ω) T)) = lazy ν p T := by
  rw [← fill_on hs p hT Finset.univ]
  refine congrArg _ (funext fun ω => congrArg _ (congrArg (lay · T) (funext fun x => ?_)))
  cases spot x <;> simp [Option.filter]

variable (cls : X → Option (K × ι))
/-- The point that holds the answer at x, and the answer in it. -/
def merged (x : X) : X ⊕ K := (cls x).elim (.inl x) fun u => .inr u.1
def part (x : X) (y : Y × (ι → Y)) : Y := (cls x).elim y.1 fun u => y.2 u.2
def unmerge (x : X) : Program (X ⊕ K) (Y × (ι → Y)) Y := part cls x <$> call (merged cls x)
def pull (T : X ⊕ K → Option (Y × (ι → Y))) (x : X) : Option Y := (T (merged cls x)).map (part cls x)
variable {cls}
theorem fill_merged (hc : Names cls) (p : Program X Y α) {T : X ⊕ K → Option (Y × (ι → Y))} {x : X}
    (hT : T (merged cls x) = none) : ((unif (Y × (ι → Y))).bind fun y =>
      lazy ν p (pull cls (update T (merged cls x) (some y)))) = lazy ν p (pull cls T) := by
  cases hx : cls x with
  | none =>
    rw [← fill p (z := x) (by simp [pull, hT])]
    refine ext_mean fun g => ?_
    rw [mean_bind, mean_bind]
    refine Eq.trans ?_ (mean_fst (A := ι → Y) _)
    refine mean_congr _ fun y _ => congrArg (mean · g) (congrArg _ (funext fun z => ?_))
    by_cases e : z = x
    · simp [e, pull, part, hx]
    · have : merged cls z ≠ merged cls x := by cases hz : cls z <;> simp [merged, hz, hx, e]
      simp [pull, update, this, e]
  | some u =>
    let spot : X → Option ι := fun z => ((cls z).filter (·.1 = u.1)).map (·.2)
    have hs (z i) : spot z = some i ↔ cls z = some (u.1, i) := by
      cases hz : cls z with
      | none => simp [spot, hz]
      | some w => by_cases e : w.1 = u.1 <;> simp [spot, hz, Option.filter, e, Prod.ext_iff]
    have hm : merged cls x = .inr u.1 := by simp [merged, hx]
    rw [← fill_all (spot := spot) (fun z z' i a b => hc z z' _ ((hs ..).1 a) ((hs ..).1 b)) p
      fun z i a => by rw [hm] at hT; simp [pull, merged, (hs ..).1 a, hT]]
    refine ext_mean fun g => ?_
    rw [mean_bind, mean_bind]
    refine Eq.trans ?_ (mean_snd (Y := Y) _)
    refine mean_congr _ fun y _ => congrArg (mean · g) (congrArg _ (funext fun z => ?_))
    rw [hm] at hT ⊢
    cases hz : cls z with
    | none => simp [pull, lay, spot, hz, merged]
    | some w => by_cases e : w.1 = u.1 <;> simp [pull, lay, spot, hz, merged, part, Option.filter, e]
theorem lazy_unmerge (hc : Names cls) (p : Program X Y α) (T) :
    lazy (fun _ => unif (Y × (ι → Y))) (p.via (unmerge cls)) T = lazy ν p (pull cls T) := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask x k ih =>
    have e : (Prog.ask x k).via (unmerge cls) = .ask (merged cls x) fun y => (k (part cls x y)).via (unmerge cls) := rfl
    rw [e]
    cases hT : T (merged cls x) with
    | some y => rw [ask_some _ hT, ask_some k (v := part cls x y) (by simp [pull, hT]), ih]
    | none =>
      rw [ask_none _ hT, ← fill_merged hc _ hT]
      exact congrArg _ (funext fun y => (ih ..).trans (by
        convert (ask_some (x := x) (v := part cls x y) k (T := pull cls (update T (merged cls x) (some y))) (by simp [pull])).symm))
/-- Merging keeps the law. -/
theorem random_unmerge (hc : Names cls) (p : Program X Y α) : random (p.via (unmerge cls)) = random p :=
  lazy_unmerge hc p _
end Vrf.Hash.Bias

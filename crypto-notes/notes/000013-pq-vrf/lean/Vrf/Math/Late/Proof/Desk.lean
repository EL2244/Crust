import Vrf.Math.Late.Proof.Engine
import Vrf.Math.Late.Proof.Books
/-! # Desks whose notes have any form, and whose kernels read cells -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
open Vrf.Math (fixed_pure fixed_seq fixed_call fixed_sample fixed_leaves)
variable {G Z St P K A A' α : Type} {RG : G → Type} {V : Z → Type} {C : K → Type}

abbrev Notes (St A : Type) := List (St × A)
variable (side : Table RG) (once : Prop) (rep : A → Option P) (look : Notes St A → Table V)
/-- A desk with notes in A. -/
def counter (sv : St → Notes St A → PMF A) : (c : Ask G Z St Unit) → Notes St A → PMF (c.Reply RG V P × Notes St A)
  | .other x, l => .pure (side x, l)
  | .hash z, l => .pure (look l z, l)
  | .prove s _, l => (l.find? fun y => decide (once ∧ y.1 = s)).elim ((sv s l).map fun r => (rep r, (s, r) :: l))
      fun y => .pure (rep y.2, l)
/-- The same, with kernels that read cells. -/
def clerk (sv : St → Notes St A → Prog K C A) : (c : Ask G Z St Unit) → Notes St A → Prog K C (c.Reply RG V P × Notes St A)
  | .other x, l => pure (side x, l)
  | .hash z, l => pure (look l z, l)
  | .prove s _, l => (l.find? fun y => decide (once ∧ y.1 = s)).elim ((fun r => (rep r, (s, r) :: l)) <$> sv s l)
      fun y => pure (rep y.2, l)
/-- The request is served anew. -/
def New (s : St) (l : Notes St A) : Prop := once → ∀ y ∈ l, y.1 ≠ s
/-- Notes read through a map. -/
abbrev read (π : A → A') (l : Notes St A) : Notes St A' := l.map (Prod.map id π)

theorem desk_eq (g : Table V) (serve : St → PMF (Out V P K)) :
    desk side once g serve = counter side once (·.reply) (view · g) fun s _ => serve s := by
  funext c l
  cases c with
  | prove s u => simp only [desk, counter]; cases List.find? _ l <;> rfl
  | _ => rfl
theorem fixed_clerk (sv : St → Notes St A → Prog K C A) (c : Table C) :
    (fun x l => fixed c (clerk side once rep look sv x l)) = counter side once rep look fun s l => fixed c (sv s l) := by
  funext x l
  cases x with
  | prove s u => simp only [clerk, counter]; cases List.find? _ l; exacts [Math.fixed_map .., rfl]
  | _ => rfl
theorem new_of {s : St} {l : Notes St A} (e : (l.find? fun y => decide (once ∧ y.1 = s)) = none) : New once s l :=
  fun o y hy h => by simpa [o, h] using List.find?_eq_none.1 e y hy
theorem find_read (π : A → A') (s : St) (l : Notes St A) : ((read π l).find? fun y => decide (once ∧ y.1 = s)) =
    (l.find? fun y => decide (once ∧ y.1 = s)).map (Prod.map id π) := List.find?_map ..

variable {side once rep look} {rep' : A' → Option P} {look' : Notes St A' → Table V} (π : A → A')
theorem mem_counter {sv : St → Notes St A → PMF A} {x l r} (hr : r ∈ (counter side once rep look sv x l).support) :
    r.2 = l ∨ ∃ s y, New once s l ∧ y ∈ (sv s l).support ∧ r.2 = (s, y) :: l := by
  cases x with
  | prove s u =>
    simp only [counter] at hr
    cases e : List.find? (fun y => decide (once ∧ y.1 = s)) l <;> rw [e] at hr
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr ⟨s, y, new_of once e, hy, rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl
  | _ => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl

/-- A desk lies below another off bad notes if its kernels do. -/
theorem counter_below' {sv : St → Notes St A → PMF A} {sv' : St → Notes St A' → PMF A'} {bad : Notes St A → Prop}
    (hr : ∀ y, rep' (π y) = rep y) (hl : ∀ l, ¬ bad l → look' (read π l) = look l) (stays : ∀ y l, bad l → bad (y :: l))
    (le : ∀ s l, ¬ bad l → ∀ ψ : A' → ℝ≥0∞,
      mean (sv s l) (fun y => ψ (π y) * ind (¬ bad ((s, y) :: l))) ≤ mean (sv' s (read π l)) ψ)
    (p : Asker RG V St Unit P α) (out : α → Prop) :
    mean (lawWith (counter side once rep look sv) p []) (fun r => ind (out r.1 ∧ ¬ bad r.2)) ≤
      mean (lawWith (counter side once rep' look' sv') p []) fun r => ind (out r.1) := by
  simp only [ind_and]
  refine below (read π) (Inv := fun _ => True) (fun x l _ r hr => ⟨trivial, fun b => ?_⟩) (fun x l _ b ψ => ?_) p
    (fun r => ind (out r.1)) [] trivial
  · rcases mem_counter hr with e | ⟨s, y, -, -, e⟩ <;> rw [e]
    exacts [b, stays _ _ b]
  · cases x with
    | prove s u =>
      simp only [counter, find_read]
      cases List.find? (fun y => decide (once ∧ y.1 = s)) l
      · simp only [Option.map_none, Option.elim_none, mean_map, ← hr]
        exact le s l b fun y => ψ (rep' y, (s, y) :: read π l)
      · simp [hr, ind_pos b]
    | _ => simp [counter, ind_pos b, hl l b]
theorem counter_below {sv : St → Notes St A → PMF A} {sv' : St → Notes St A' → PMF A'} {bad : Notes St A → Prop}
    (hr : ∀ y, rep' (π y) = rep y) (hl : ∀ l, look' (read π l) = look l) (stays : ∀ y l, bad l → bad (y :: l))
    (le : ∀ s l, ¬ bad l → ∀ ψ : A' → ℝ≥0∞,
      mean (sv s l) (fun y => ψ (π y) * ind (¬ bad ((s, y) :: l))) ≤ mean (sv' s (read π l)) ψ)
    (p : Asker RG V St Unit P α) (out : α → Prop) :
    mean (lawWith (counter side once rep look sv) p []) (fun r => ind (out r.1 ∧ ¬ bad r.2)) ≤
      mean (lawWith (counter side once rep' look' sv') p []) fun r => ind (out r.1) :=
  counter_below' π hr (fun l _ => hl l) stays le p out

variable (ν : (k : K) → PMF (C k)) {sv : St → Notes St A → Prog K C A} {Inv : Notes St A → Over C → Prop}
theorem clerk_keeps (keeps : ∀ s l T, New once s l → Inv l T → ∀ r ∈ (lawWith (rand ν) (sv s l) T).support, Inv ((s, r.1) :: l) r.2)
    (x l T) (i : Inv l T) : ∀ r ∈ (lawWith (rand ν) (clerk side once rep look sv x l) T).support, Inv r.1.2 r.2 := fun r hr => by
  cases x with
  | prove s u =>
    simp only [clerk] at hr
    cases e : List.find? (fun y => decide (once ∧ y.1 = s)) l <;> rw [e] at hr
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr; exact keeps s l T (new_of once e) i y hy
    · obtain rfl := mem_lawWith_pure.1 hr; exact i
  | _ => obtain rfl := mem_lawWith_pure.1 hr; exact i
/-- Cells that are read for the first time are fresh draws. -/
theorem clerk_fresh {sv' : St → Notes St A' → PMF A'} (hr : ∀ y, rep' (π y) = rep y) (hl : ∀ l, look' (read π l) = look l)
    (start : Inv [] fun _ => none)
    (keeps : ∀ s l T, New once s l → Inv l T → ∀ r ∈ (lawWith (rand ν) (sv s l) T).support, Inv ((s, r.1) :: l) r.2)
    (law : ∀ s l T, New once s l → Inv l T → ∀ ψ : A' → ℝ≥0∞,
      mean (lawWith (rand ν) (sv s l) T) (fun r => ψ (π r.1)) = mean (sv' s (read π l)) ψ)
    (p : Asker RG V St Unit P α) (φ : α × Notes St A' → ℝ≥0∞) :
    mean (lawWith (under (rand ν) (clerk side once rep look sv)) p ([], fun _ => none)) (fun r => φ (r.1, read π r.2.1)) =
      mean (lawWith (counter side once rep' look' sv') p []) φ := by
  refine through (fun u : Notes St A × Over C => read π u.1) (Inv := fun u => Inv u.1 u.2) (fun x u i r hr => ?_)
    (fun x u i ψ => ?_) p φ _ start
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact clerk_keeps ν keeps x _ _ i y hy
  · cases x with
    | prove s _ =>
      simp only [under, counter, clerk, find_read, mean_map]
      cases e : List.find? (fun y => decide (once ∧ y.1 = s)) u.1
      · simp only [Option.map_none, Option.elim_none, mean_map, mean_lawWith_map, ← hr]
        exact law s _ _ (new_of once e) i fun y => ψ (rep' y, (s, y) :: read π u.1)
      · simp [hr, lawWith_ret]
    | _ => simp [under, counter, clerk, hl, lawWith_ret]
/-- So cells drawn at the start serve as fresh draws. -/
theorem tape_fresh [Fintype K] {sv' : St → Notes St A → PMF A} (start : Inv [] fun _ => none)
    (keeps : ∀ s l T, New once s l → Inv l T → ∀ r ∈ (lawWith (rand ν) (sv s l) T).support, Inv ((s, r.1) :: l) r.2)
    (law : ∀ s l T, New once s l → Inv l T → ∀ ψ : A → ℝ≥0∞,
      mean (lawWith (rand ν) (sv s l) T) (fun r => ψ r.1) = mean (sv' s l) ψ)
    (p : Asker RG V St Unit P α) (φ : α × Notes St A → ℝ≥0∞) :
    mean (pi ν) (fun c => mean (lawWith (counter side once rep look fun s l => fixed c (sv s l)) p []) φ) =
      mean (lawWith (counter side once rep look sv') p []) φ := by
  have := clerk_fresh (side := side) (rep := rep) (look := look) (look' := look) (sv' := sv') id ν (fun _ => rfl) (by simp [read])
    start keeps (by simpa [read] using law) p φ
  simp only [← fixed_clerk, eager_host ν _ p [] fun y _ => φ y, mean_const, ← this]
  simp [read]

theorem leaves_map {β : Type} {F : β → Prop} {f : α → β} (h : ∀ y, F (f y)) (p : Prog K C α) : Leaves F (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact ih
  | ask x k ih => exact ih

def oracles : Ask G Z St Unit → Bool | .prove .. => false | _ => true
def hashes : Ask G Z St Unit → Bool | .hash _ => true | _ => false
theorem Plays.counted {p : Asker RG V St Unit P α} {j q d h : ℕ} (cnt : Plays j q d h p) : Counted oracles hashes j q d h p := by
  unfold Plays at cnt
  convert cnt using 2 with x x <;> cases x <;> rfl
/-- **The engine at a desk.** -/
theorem clerk_late [Fintype K] (early : Notes St A → Table C → Table V) {bad : Notes St A → Prop} {ε : ℝ} (hε : 0 ≤ ε)
    (start : Inv [] fun _ => none)
    (keeps : ∀ s l T, New once s l → Inv l T → ∀ r ∈ (lawWith (rand ν) (sv s l) T).support, Inv ((s, r.1) :: l) r.2)
    (stays : ∀ y l, bad l → bad (y :: l))
    (rare : ∀ z l T, Inv l T → ¬ bad l → mean (pi ν) (fun c => ind (early l (fill T c) z ≠ look l z)) ≤ .ofReal ε)
    (p : Asker RG V St Unit P α) {j q d h : ℕ} (cnt : Plays j q d h p) (out : α → Prop) :
    mean (lawWith (under (rand ν) (clerk side once rep look sv)) p ([], fun _ => none)) (fun r => ind (out r.1 ∧ ¬ bad r.2.1)) ≤
      mean (pi ν) (fun c => mean (lawWith (counter side once rep (early · c) fun s l => fixed c (sv s l)) p [])
        fun r => ind (out r.1 ∧ ¬ bad r.2)) + .ofReal (cost j q d h ε) := by
  let ans (g : Table V) : (c : Ask G Z St Unit) → c.Reply RG V P
    | .other x => side x | .hash z => g z | .prove .. => none
  let Γ : Game (Ask.Reply (S := St) (W := Unit) RG V P) C :=
    ⟨Notes St A, [], fun x l c => ans (early l c) x, fun x l => ans (look l) x, clerk side once rep look sv, Inv, bad⟩
  have := engineCost ν Γ oracles (o := hashes) p (fun y _ => out y) hε ⟨start, fun x l T _ => clerk_keeps ν keeps x l T,
    fun x l hx b => ?_, fun x l c hx ho => ?_, fun x l T hx ho => ?_⟩ cnt.counted
  · have e : Γ.second oracles ν p =
        lawWith (under (rand ν) (clerk side once rep look sv)) p ([], fun _ => none) := by
      unfold Game.second; congr 1; funext x u
      cases x with
      | prove s _ => rfl
      | _ => exact (if_pos rfl).trans (PMF.pure_map (fun r : (_ × _) × _ => (r.1.1, r.1.2, r.2)) ((_, u.1), u.2)).symm
    have e' : Γ.first oracles ν p = (pi ν).bind fun c =>
        lawWith (counter side once rep (early · c) fun s l => fixed c (sv s l)) p [] := by
      unfold Game.first; congr 1; funext c; rw [← fixed_clerk]; congr 1; funext x u
      cases x <;> rfl
    rw [e, e', mean_bind, abs_sub_comm] at this
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ← ENNReal.ofReal_toReal (mean_ne_top (pi ν) fun _ => mean_ind_le_one _ _),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (cost_nonneg hε)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (_ - _ : ℝ) |>.trans this])
  · cases x with
    | prove s u =>
      simp only [Γ, clerk]
      cases List.find? (fun y => decide (once ∧ y.1 = s)) l
      exacts [leaves_map (F := fun r : Option P × Notes St A => bad r.2) (f := fun r => (rep r, (s, r) :: l))
        (fun y => stays _ _ b) _, b]
    | _ => exact b
  · cases x <;> first | rfl | exact (ho rfl).elim
  · cases x with
    | hash z => exact rare z l T
    | _ => simp [hashes] at ho

/-! ## A cell at its first use, and a fresh draw later -/
def take (used : Prop) (k : K) : Prog K C (C k) := if used then sample (ν k) else call k
theorem take_law {used : Prop} {k : K} {T : Over C} (h : ¬ used → T k = none) (f : C k → Prog K C α) :
    lawWith (rand ν) (take ν used k >>= f) T =
      (ν k).bind fun w => lawWith (rand ν) (f w) (if used then T else update T k (some w)) := by
  unfold take; split_ifs with u
  · rfl
  · rw [lawWith_call_seq]; simp only [rand, Env.random, h u, PMF.bind_map]; rfl

/-- A bound for an event and for its negation gives a bound on the gap. -/
theorem gap_le {β β' : Type} (μ : PMF (Prop × β)) (μ' : PMF (Prop × β')) {e : ℝ≥0∞} (he : e ≠ ⊤)
    (h : ∀ out : Prop → Prop, mean μ' (fun r => ind (out r.1)) ≤ mean μ (fun r => ind (out r.1)) + e) :
    |(mean μ fun r => ind r.1).toReal - (mean μ' fun r => ind r.1).toReal| ≤ e.toReal := by
  have a := toReal_le_add (mean_ind_ne_top _ _) he (h id)
  have b := toReal_le_add (mean_ind_ne_top _ _) he (h Not)
  have c := congrArg ENNReal.toReal (mean_ind_add_not μ fun r => r.1)
  have d := congrArg ENNReal.toReal (mean_ind_add_not μ' fun r => r.1)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at c d
  simp only [id] at a
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end Vrf.Late

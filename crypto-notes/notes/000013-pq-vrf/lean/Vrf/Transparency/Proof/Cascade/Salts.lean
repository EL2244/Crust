import Vrf.Transparency.Statement.Salted
import Vrf.Math.Kernel
import Vrf.Core.Proof.Tables
/-! # Salts drawn late, and tables with forced values -/
noncomputable section
namespace Vrf.Transparency.Salted
open Classical Common Function Vrf.Core.Proof
open scoped ENNReal
variable {X Salt C Y D β σ : Type}

/-! ## Forced values -/
abbrev Open (X Salt C Y D : Type) := X → List (Salt × C × Y × D)
abbrev Table (X Salt C Y D : Type) := Tab (Oracles X Salt C Y D)
def put (T : Table X Salt C Y D) (z) (v : Oracles X Salt C Y D z) : Table X Salt C Y D := @update _ _ (dec _) T z (some v)
@[simp] theorem put_self (T : Table X Salt C Y D) (z v) : put T z v z = some v := up_self
theorem put_ne {T : Table X Salt C Y D} {z v z'} (h : z' ≠ z) : put T z v z' = T z' := up_ne h
theorem put_same {T : Table X Salt C Y D} {z v} (h : T z = some v) : put T z v = T :=
  funext fun z' => by by_cases q : z' = z; exacts [by rw [q, put_self, h], put_ne q]
def laid (f : Open X Salt C Y D) (T : Table X Salt C Y D) : Table X Salt C Y D := fun z => (forced f z).or (T z)
theorem laid_put {f : Open X Salt C Y D} {T z v} (h : forced f z = none) : laid f (put T z v) = put (laid f T) z v := funext fun z' => by
  by_cases q : z' = z
  · subst q; simp [laid, h]
  · simp only [laid, put_ne q]
def name : Point X Salt C ⊕ X → X | .inl (.inl z) => z.2.1 | .inl (.inr z) => z.2.1 | .inr x => x
/-- The version whose record or label the point gives. -/
def rank : Point X Salt C ⊕ X → ℕ | .inl (.inl z) => z.2.2.1 | .inl (.inr z) => z.2.2 + 1 | .inr _ => 0
theorem forced_congr {f f' : Open X Salt C Y D} {z} (h : f (name z) = f' (name z)) : forced f z = forced f' z := by
  rcases z with (⟨a, x, i, c⟩ | ⟨a, x, i⟩) | x <;> simp only [forced, show f x = f' x from h]
theorem forced_none {f : Open X Salt C Y D} {z} (h : (f (name z)).length ≤ rank z) : forced f z = none := by
  rcases z with (⟨a, x, i, c⟩ | ⟨a, x, i⟩) | x <;> simp only [name, rank] at h <;> simp [forced, List.getElem?_eq_none h]
theorem forced_append {f f' : Open X Salt C Y D} {z l} (h : f' (name z) = f (name z) ++ l) (lt : rank z < (f (name z)).length) :
    forced f' z = forced f z := by
  rcases z with (⟨a, x, i, c⟩ | ⟨a, x, i⟩) | x <;> simp only [name, rank] at h lt <;>
    simp only [forced, h, List.getElem?_append_left lt]
  rw [List.getElem?_append_left (Nat.lt_of_succ_lt lt)]
theorem laid_free {f : Open X Salt C Y D} {z} (T) (h : (f (name z)).length ≤ rank z) : laid f T z = T z := by rw [laid, forced_none h]; rfl
/-- The point that gives the label of the next version. -/
def Leads (l : List (Salt × C × Y × D)) (x : X) : Salt × X × ℕ ⊕ X → Prop
  | .inl z => ∃ r ∈ l.getLast?, z = (r.1, x, l.length - 1)
  | .inr x' => l = [] ∧ x' = x
theorem laid_snoc (f : Open X Salt C Y D) (T) (x a c y d) :
    let f' := update f x (f x ++ [(a, c, y, d)]); let z := Sum.inl (Sum.inl (a, x, (f x).length, c))
    (∀ p, Leads (f x) x (.inl p) → laid f' T = put (put (laid f T) (.inl (.inr p)) y) z d) ∧
    (f x = [] → laid f' T = put (put (laid f T) (.inr x) y) z d) := by
  intro f' z
  have self : laid f' T z = some d := by simp [laid, forced, f', z]
  have other (z') (n : z' ≠ z) (h : ∀ p, Leads (f x) x p → z' ≠ p.elim (.inl ∘ .inr) .inr) : laid f' T z' = laid f T z' := by
    refine congrArg (Option.or · (T z')) ?_
    by_cases q : name z' = x
    swap; · exact forced_congr (update_of_ne q ..)
    rcases lt_trichotomy (rank z') (f x).length with l | l | l
    · exact forced_append (by rw [q]; exact update_self ..) (q ▸ l)
    · rw [forced_none (f := f) (q ▸ l.ge)]
      rcases z' with (⟨a', x', i, c'⟩ | ⟨a', x', i⟩) | x' <;> obtain rfl : x' = x := q
      · obtain rfl : i = _ := l
        simpa [forced, f', z] using fun e e' => n (by rw [← show a = a' from e, ← show c = c' from e'])
      · have l : i + 1 = (f x').length := l
        have := h (.inl (a', x', i))
        simp only [forced, f', update_self, List.getElem?_append_left (show i < (f x').length by omega), Option.bind_eq_none_iff]
        refine fun r e => if_neg fun w => this ⟨r, by rw [List.getLast?_eq_getElem?, ← l]; exact e, by rw [w, ← l]; rfl⟩ rfl
      · exact absurd rfl (h (.inr x') ⟨List.length_eq_zero_iff.1 l.symm, rfl⟩)
    · rw [forced_none (f := f) (q ▸ l.le), forced_none (by rw [q]; simpa [f'] using l)]
  refine ⟨fun p hp => funext fun z' => ?_, fun e => funext fun z' => ?_⟩ <;> by_cases q : z' = z
  · rw [q, self, put_self]
  · rw [put_ne q]
    obtain ⟨r, hr, rfl⟩ := hp
    by_cases w : z' = .inl (.inr (r.1, x, (f x).length - 1))
    · obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.1 hr
      rw [w, put_self]; simp [laid, forced, f', e]
    · rw [put_ne w]
      refine other z' q ?_
      rintro (p | p) hp
      · obtain ⟨r', hr', rfl⟩ := hp
        exact Option.mem_unique hr hr' ▸ w
      · simp [hp.1] at hr
  · rw [q, self, put_self]
  · rw [put_ne q]
    by_cases w : z' = .inr x
    · rw [w, put_self]; simp [laid, forced, f', e]
    · rw [put_ne w]
      refine other z' q ?_
      rintro (p | p) hp
      · simp [Leads, e] at hp
      · exact hp.2 ▸ w
variable (ν : (z : Point X Salt C ⊕ X) → PMF (Oracles X Salt C Y D z))
theorem ro_put {z} {T : Table X Salt C Y D} (h : T z = none) : ro ν z T = (ν z).map fun v => (v, put T z v) := ro_none ν h
abbrev read (o : Open X Salt C Y D) (z T) := lawWith (ro ν) (programmed o z) T
theorem read_none {o : Open X Salt C Y D} {z} (h : forced o z = none) (T) : read ν o z T = ro ν z T := by
  simp only [read, programmed, h, Option.elim, lawWith_call]
theorem read_some {o : Open X Salt C Y D} {z v} (h : forced o z = some v) (T) : read ν o z T = .pure (v, T) := by
  simp only [read, programmed, h, Option.elim, lawWith_pure]
theorem mem_read {o : Open X Salt C Y D} {z T r} (m : r ∈ (read ν o z T).support) :
    (∀ z', z' ≠ z → r.2 z' = T z') ∧ (∀ v, T z = some v → r.2 z = some v) ∧ (forced o z = none → r.2 z = some r.1) := by
  rcases h : forced o z with _ | v
  · rw [read_none ν h] at m
    obtain ⟨a, b⟩ := mem_ro ν m
    exact ⟨fun _ n => a ▸ up_ne n, fun v e => by rw [a, b v e]; exact up_self, fun _ => a ▸ up_self⟩
  · rw [read_some ν h] at m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨fun _ _ => rfl, fun _ => id, nofun⟩
/-- The table with all forced values answers as the simulator does, if the unopened records force nothing new. -/
theorem ro_laid {o f : Open X Salt C Y D} {z T} (h : forced f z = forced o z ∨ forced o z = none ∧ forced f z = T z) (G) :
    mean (ro ν z (laid f T)) G = mean (read ν o z T) fun r => G (r.1, laid f r.2) := by
  rcases e : forced o z with _ | v
  · rw [read_none ν e]
    rcases w : T z with _ | v
    · have n : forced f z = none := h.elim (·.trans e) (·.2.trans w)
      rw [ro_put ν w, ro_put ν (by simp [laid, n, w]), mean_map, mean_map]; simp only [laid_put n]
    · rw [ro_some ν w, ro_some ν (v := v) (by rcases h with h | h <;> simp [laid, h, e, w]), mean_pure, mean_pure]
  · rw [read_some ν e, ro_some ν (v := v) (by simp [laid, h.resolve_right (by simp [e]), e]), mean_pure, mean_pure]

/-! ## A salt for each member of a list -/
variable [Fintype Salt] [Nonempty Salt]
def salted : List β → PMF (List (Salt × β))
  | [] => .pure []
  | a :: l => (unif Salt).bind fun s => (salted l).map ((s, a) :: ·)
theorem law_salted {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (l : List β) (s : σ) :
    lawWith h (l.mapM fun r => (·, r) <$> sample (unif Salt)) s = (salted l).map (·, s) := by
  induction l with
  | nil => simp [salted, PMF.pure_map]
  | cons a l ih => simp only [List.mapM_cons, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map, comp_def, ih, salted,
      PMF.map_bind, lawWith_pure]; rfl
theorem salted_shape {l : List β} {m} (h : m ∈ (salted (Salt := Salt) l).support) : m.map (·.2) = l := by
  induction l generalizing m with
  | nil => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; rfl
  | cons a l ih =>
    obtain ⟨s, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨m, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [List.map_cons, ih h']
theorem mean_snoc (l : List β) (a : β) (F : List (Salt × β) → ℝ≥0∞) :
    mean (salted (l ++ [a])) F = mean (salted l) fun m => mean (unif Salt) fun s => F (m ++ [(s, a)]) := by
  induction l generalizing F with
  | nil => simp [salted]
  | cons b l ih => simp [salted, ih]
/-- The salts of one name, and those of the others. -/
def mine (x : X) (m : List (Salt × X × β)) : List (Salt × β) := (m.filter (·.2.1 = x)).map fun r => (r.1, r.2.2)
theorem mean_split (x : X) (l : List (X × β)) (F : List (Salt × β) → List (Salt × X × β) → ℝ≥0∞) :
    mean (salted l) (fun m => F (mine x m) (m.filter (·.2.1 ≠ x))) =
      mean (salted ((l.filter (·.1 = x)).map (·.2))) fun a => mean (salted (l.filter (·.1 ≠ x))) (F a) := by
  induction l generalizing F with
  | nil => simp [salted, mine]
  | cons b l ih =>
    by_cases h : b.1 = x
    · simpa [salted, mine, h] using mean_congr _ fun s _ => ih fun a m => F ((s, b.2) :: a) m
    · have := fun s => ih fun a m => F a ((s, b) :: m)
      simp only [mine] at this
      simp only [salted, mine, mean_bind, mean_map, List.filter_cons, h, ne_eq, not_false_eq_true, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, this]
      exact mean_comm ..
theorem mean_at (l : List β) (i : ℕ) (P : Salt → Prop) :
    mean (salted l) (fun m => ind (∃ r ∈ m[i]?, P r.1)) ≤ mean (unif Salt) fun s => ind (P s) := by
  induction l generalizing i with
  | nil => simp [salted, ind]
  | cons b l ih =>
    rcases i with _ | i
    · simp [salted]
    · simpa [salted] using ih i
end Vrf.Transparency.Salted

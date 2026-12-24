import Deniable.Hybrids.Algorithms
import Deniable.Hybrids.Reorder

/-!
# Hybrid arguments

Inside the proofs, a distinguisher is a probabilistic polynomial-time algorithm with advice, and `μ ≋ ν` says that none succeeds.
For ensembles of bit strings this is the same as `Indistinguishable μ ν`, but it also makes sense for lists and records, and a
reduction can be written as an ordinary program.

A step of a hybrid argument goes as it does on paper. What is drawn first is *fixed* (`Alike.fix`) and becomes advice, one draw
is *replaced* by another that looks like it, and the reduction does the rest of the experiment (`Alike.replace`, `Alike.reduce`).
The tactic `advice [a, b, …]` proves that the reduction takes polynomial time when it is given `a`, `b`, ….
-/

noncomputable section
namespace Deniable
open Complexity Cryptography Filter Shared

variable {X Y A : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)]

/-! ## Advice -/

/-- `∀ᶠ e in advised, P e` says that `P` holds for every input code `e` that contains certain advice of polynomial length. -/
def advised : Filter (ℕ → Tree) where
  sets := {s | ∃ advice : ℕ → Tree, PBound enc (fun n => (advice n).size) ∧ ∀ e, PTree e advice → e ∈ s}
  univ_sets := ⟨enc, PBound.size, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨a, short, h⟩ le => ⟨a, short, fun e he => le (h e he)⟩
  inter_sets := fun ⟨a, short, h⟩ ⟨b, short', h'⟩ =>
    ⟨fun n => .node (a n) (b n), (short.add short').add (.const 1), fun e he => ⟨h e he.fst, h' e he.snd⟩⟩

/-- The sequence `x` can be given as advice. -/
abbrev Short (x : ∀ n, X n) : Prop := ∀ᶠ e in advised, PTime e x

/-- Probabilistic polynomial time with advice. -/
abbrev Feasible (f : ∀ n, X n → Law (Y n)) : Prop := ∀ᶠ e in advised, PSample (ext e X) fun p => f p.1 p.2

theorem short_of_size {x : ∀ n, X n} (h : PSize enc x) : Short x := ⟨fun n => enc (x n), h, fun _ he => he⟩

theorem short_parameter : Short fun n : ℕ => n := short_of_size PBound.size

theorem short_of_bounded (x : ∀ n, X n) (h : Bounded enc X) : Short x := short_of_size (h.psize x)

theorem exists_of_advised {P : (ℕ → Tree) → Prop} (h : ∀ᶠ e in advised, P e) :
    ∃ e, PBound enc (fun n => (e n).size) ∧ PTime e (fun n => n) ∧ P e :=
  let ⟨e, short, h⟩ := short_parameter.and h
  ⟨e, short, h e .self⟩

theorem short_of_mem_support {ρ : ∀ n, Law (X n)} {x : ∀ n, X n} (mem : ∀ n, x n ∈ (ρ n).support)
    (h : ∀ᶠ e in advised, PSample e ρ) : Short x :=
  let ⟨_, short, _, h⟩ := exists_of_advised h
  let ⟨_, hb, le⟩ := small_support h
  short_of_size ((hb.pull_of_size id short).of_le fun n => le n _ (mem n))

/-- Each term is a sequence of values of polynomial length, or a fact that holds given enough advice. -/
syntax "advice" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| advice) => `(tactic| advice [])
  | `(tactic| advice []) => `(tactic| (refine short_parameter.mono ?_; (try dsimp only); intros; polytime))
  | `(tactic| advice [$x]) => `(tactic|
    ((first | refine Eventually.mp (f := advised) $x ?_ | refine (short_of_bounded $x (by polytime)).mp ?_); advice []))
  | `(tactic| advice [$x, $rest,*]) => `(tactic|
    ((first | refine Eventually.mp (f := advised) $x ?_ | refine (short_of_bounded $x (by polytime)).mp ?_); advice [$rest,*]))

/-! ## Indistinguishability -/

/-- No probabilistic polynomial-time test with advice tells the two ensembles apart. -/
def Alike (μ ν : ∀ n, Law (X n)) : Prop :=
  ∀ D : ∀ n, X n → Law F2, Feasible D → Negligible fun n => advantage (D n) (μ n) (ν n)

@[inherit_doc] scoped infix:50 " ≋ " => Alike

section OneLength
variable {α β : Type} (D : α → Law F2) (μ ν π : Law α)

theorem advantage_nonneg : 0 ≤ advantage D μ ν := abs_nonneg _

theorem abs_advantage : |advantage D μ ν| = advantage D μ ν := abs_abs _

theorem advantage_triangle : advantage D μ π ≤ advantage D μ ν + advantage D ν π := abs_sub_le _ _ _

/-- Some outcome of the first draw does as well as the average, and it can be taken outside a rare event. -/
theorem exists_best_outcome (ρ : Law β) (f g : β → Law α) (bad : β → Prop) :
    ∃ b ∈ ρ.support, (ρ.pr bad < 1 / 2 → ¬bad b) ∧
      advantage D (ρ.bind f) (ρ.bind g) ≤ advantage D (f b) (g b) + (ρ.pr bad + ρ.pr bad) := by
  classical
  obtain ⟨b, mem, best⟩ := ρ.exists_mem_ex_le fun b => advantage D (f b) (g b) - 2 * if bad b then 1 else 0
  rw [Law.ex_sub, Law.ex_const_mul, ← Law.pr_eq] at best
  have average : advantage D (ρ.bind f) (ρ.bind g) ≤ ρ.ex fun b => advantage D (f b) (g b) := ρ.abs_ex_sub_le fun _ => le_rfl
  have nonneg := advantage_nonneg D (ρ.bind f) (ρ.bind g)
  have le_one : advantage D (f b) (g b) ≤ 1 := close_one _ _ _
  refine ⟨b, mem, fun rare h => ?_, ?_⟩
  · rw [ite_eq_left h] at best
    linarith
  · split_ifs at best <;> linarith

/-- Some step of a hybrid argument has its share of the advantage. -/
theorem exists_best_step (H : ℕ → Law α) (m : ℕ) :
    ∃ i : Fin (m + 1), (0 < m → i.val < m) ∧ advantage D (H 0) (H m) ≤ m * advantage D (H i) (H (i + 1)) := by
  rcases m.eq_zero_or_pos with rfl | pos
  · exact ⟨0, id, by simp [advantage]⟩
  obtain ⟨i, mem, best⟩ := (Finset.range m).exists_max_image (fun i => advantage D (H i) (H (i + 1))) ⟨0, Finset.mem_range.2 pos⟩
  have lt := Finset.mem_range.1 mem
  refine ⟨⟨i, by omega⟩, fun _ => lt, ?_⟩
  calc advantage D (H 0) (H m)
    _ ≤ ∑ j ∈ Finset.range m, advantage D (H j) (H (j + 1)) := dist_le_range_sum_dist (fun j => ((H j).bind D).pr (· = 1)) m
    _ ≤ m * advantage D (H i) (H (i + 1)) := by simpa using Finset.sum_le_card_nsmul _ _ _ best

end OneLength

namespace Alike
variable {μ ν π : ∀ n, Law (X n)} {μ' ν' : ∀ n, Law (Y n)}

theorem of_close {δ : ℕ → ℝ} (small : Negligible δ) (h : ∀ᶠ n in atTop, Close (δ n) (μ n) (ν n)) : μ ≋ ν :=
  fun D _ => small.of_le (h.mono fun n h => (abs_advantage ..).trans_le (h.bind_left (D n) _))

theorem of_eventuallyEq (h : ∀ᶠ n in atTop, μ n = ν n) : μ ≋ ν := of_close .zero (h.mono fun _ h => .of_eq h le_rfl)

theorem of_eq (h : ∀ n, μ n = ν n) : μ ≋ ν := of_eventuallyEq (.of_forall h)

/-- Two ensembles are alike if, at each length, they are either equal or a given pair that is alike. -/
theorem or_eq {μ' ν' : ∀ n, Law (X n)} (h : μ ≋ ν) (cases : ∀ n, μ' n = μ n ∧ ν' n = ν n ∨ μ' n = ν' n) : μ' ≋ ν' :=
  fun D hD => (h D hD).of_le <| .of_forall fun n => by rcases cases n with ⟨_, _⟩ | _ <;> simp [advantage, *]

theorem symm (h : μ ≋ ν) : ν ≋ μ := fun D hD =>
  (h D hD).of_le (.of_forall fun _ => ((abs_advantage ..).trans (abs_sub_comm _ _)).le)

theorem trans (h : μ ≋ ν) (h' : ν ≋ π) : μ ≋ π := fun D hD =>
  ((h D hD).add (h' D hD)).of_le (.of_forall fun _ => (abs_advantage ..).trans_le (advantage_triangle ..))

instance : Trans (Alike (X := X)) Alike Alike := ⟨trans⟩

/-- A reduction: both experiments come from running `f` on a challenge. -/
theorem reduce (h : μ ≋ ν) (f : ∀ n, X n → Law (Y n)) (time : Feasible f)
    (left : ∀ n, μ' n = μ n >>= f n := by intro; rfl) (right : ∀ n, ν' n = ν n >>= f n := by intro; rfl) : μ' ≋ ν' := by
  intro D hD
  simp only [left, right]
  refine h (fun n x => f n x >>= D n) ((time.and hD).mono fun e ⟨hf, hD⟩ => ?_)
  exact hf.bind (hD.pull _ (ptree_ext.ext_map Y))

/-- The first draw of an experiment is replaced. -/
theorem replace (h : μ ≋ ν) {f : ∀ n, X n → Law (Y n)} (time : Feasible f)
    (left : ∀ n, μ' n = μ n >>= f n := by intro; rfl) : μ' ≋ fun n => ν n >>= f n :=
  h.reduce f time left

/-- A draw with which both experiments begin may be fixed, to a value outside any event of negligible probability. -/
theorem fix_unless {ρ : ∀ n, Law (A n)} {f g : ∀ n, A n → Law (X n)} {bad : ∀ n, A n → Prop}
    (rare : Negligible fun n => (ρ n).pr (bad n))
    (h : ∀ a : ∀ n, A n, (∀ n, a n ∈ (ρ n).support) → (∀ᶠ n in atTop, ¬bad n (a n)) →
      (fun n => f n (a n)) ≋ fun n => g n (a n)) : (fun n => ρ n >>= f n) ≋ fun n => ρ n >>= g n := by
  intro D hD
  choose a mem good best using fun n => exists_best_outcome (D n) (ρ n) (f n) (g n) (bad n)
  refine ((h a mem ?_ D hD).add (rare.add rare)).of_le (.of_forall fun n => (abs_advantage ..).trans_le (best n))
  filter_upwards [(rare 0).eventually_lt_const one_half_pos] with n small
  exact good n (by simpa using small)

/-- A draw with which both experiments begin may be fixed. -/
theorem fix {ρ : ∀ n, Law (A n)} {f g : ∀ n, A n → Law (X n)}
    (h : ∀ a : ∀ n, A n, (∀ n, a n ∈ (ρ n).support) → (fun n => f n (a n)) ≋ fun n => g n (a n)) :
    (fun n => ρ n >>= f n) ≋ fun n => ρ n >>= g n :=
  fix_unless (bad := fun _ _ => False) (by simpa using Negligible.zero) fun a mem _ => h a mem

/-- Two independent draws are replaced, one after the other. -/
theorem both {Z : ℕ → Type} [∀ n, Coded (Z n)] (h : μ ≋ ν) (h' : μ' ≋ ν') (f : ∀ n, X n → Y n → Z n)
    (time : ∀ᶠ e in advised, PTime (ext e fun n => X n × Y n) fun p => f p.1 p.2.1 p.2.2) (hX : Bounded enc X := by ptime)
    (hY : Bounded enc Y := by ptime) :
    (fun n => do let x ← μ n; let y ← μ' n; pure (f n x y)) ≋ (fun n => do let x ← ν n; let y ← ν' n; pure (f n x y)) :=
  calc _
    _ ≋ (fun n => do let x ← μ n; let y ← ν' n; pure (f n x y)) := fix fun x _ => h'.replace (by advice [x, time])
    _ ≋ (fun n => do let y ← ν' n; let x ← μ n; pure (f n x y)) := of_eq (by reorder)
    _ ≋ (fun n => do let y ← ν' n; let x ← ν n; pure (f n x y)) := fix fun y _ => h.replace (by advice [y, time])
    _ ≋ _ := of_eq (by reorder)

/-- **The hybrid argument,** with polynomially many steps. -/
theorem hybrid (m : Length) (H : ∀ n, ℕ → Law (X n))
    (step : ∀ i : ∀ n, Fin (m n + 1), (∀ n, 0 < m n → (i n).val < m n) → (fun n => H n (i n)) ≋ fun n => H n (i n + 1)) :
    (fun n => H n 0) ≋ fun n => H n (m n) := by
  intro D hD
  choose i lt best using fun n => exists_best_step (D n) (H n) (m n)
  exact ((step i lt D hD).poly_mul (polyBounded_of_pbound m.time.pbound)).of_le
    (.of_forall fun n => (abs_advantage ..).trans_le (best n))

/-- An event that can be tested has nearly the same probability in both ensembles. -/
theorem pr_sub (h : μ ≋ ν) (E : ∀ n, X n → Prop) (time : ∀ᶠ e in advised, PDec (ext e X) fun p => E p.1 p.2) :
    Negligible fun n => (μ n).pr (E n) - (ν n).pr (E n) := by
  classical
  have test (n) (ρ : Law (X n)) : (ρ.bind fun x => .pure (if E n x then 1 else 0 : F2)).pr (· = 1) = ρ.pr (E n) :=
    ρ.pr_congr (E := fun x => (if E n x then 1 else 0 : F2) = 1) fun x => by split_ifs <;> simp [*]
  refine (h (fun n x => .pure (if E n x then 1 else 0)) (time.mono fun _ h => .pure (.ite h (.const 1) (.const 0)))).of_le
    (.of_forall fun n => ?_)
  rw [advantage, test, test]

/-- An event that can be tested, and never happens in one ensemble, is rare in the other. -/
theorem rare (h : μ ≋ ν) (E : ∀ n, X n → Prop) (time : ∀ᶠ e in advised, PDec (ext e X) fun p => E p.1 p.2)
    (never : ∀ n, ∀ x ∈ (ν n).support, ¬E n x) : Negligible fun n => (μ n).pr (E n) := by
  simpa only [Law.pr_eq_zero_iff.2 (never _), sub_zero] using h.pr_sub E time

/-- **Many independent samples under one public value.** It suffices to compare one sample at a time. -/
theorem many (t : Length) {ρ : ∀ n, Law (X n)} {f g : ∀ n, X n → ℕ → Law (Y n)}
    (hf : Feasible fun n (p : X n × ℕ) => f n p.1 p.2) (hg : Feasible fun n (p : X n × ℕ) => g n p.1 p.2)
    (h : ∀ i : ℕ → ℕ, Short i → (fun n => do let x ← ρ n; let y ← f n x (i n); pure (x, y)) ≋
      fun n => do let x ← ρ n; let y ← g n x (i n); pure (x, y)) :
    (fun n => do let x ← ρ n; let y ← Law.pi fun i : Fin (t n) => f n x i; pure (x, y)) ≋
      (fun n => do let x ← ρ n; let y ← Law.pi fun i : Fin (t n) => g n x i; pure (x, y)) := by
  have resample (n i : ℕ) (F F' : Fin (t n) → Law (Y n)) (ν : Law (Y n)) (h : ∀ j, F' j = if j.val = i then ν else F j) :
      Law.pi F' = ν.bind fun y => (Law.pi F).map fun z j => if j.val = i then y else z j := by
    by_cases lt : i < t n
    · have update {β : Type} (z : Fin (t n) → β) (y) : (fun j => if j.val = i then y else z j) = Function.update z ⟨i, lt⟩ y :=
        funext fun j => by simp [Function.update_apply, Fin.ext_iff]
      rw [funext h]
      reorder [update, Law.pi_update]
    · have ne (j : Fin (t n)) : j.val ≠ i := by omega
      rw [funext h]
      simp [ne]
  have := hybrid t (fun n i => do
    let x ← ρ n
    let y ← Law.pi fun j : Fin (t n) => if j.val < i then g n x j else f n x j
    pure (x, y)) fun i _ => ?_
  · simpa using this
  refine (h (fun n => i n) (by advice [i])).reduce (fun n (x, y) => do
    let z ← Law.pi fun j : Fin (t n) => if j.val < i n then g n x j else f n x j
    pure (x, fun j => if j.val = i n then y else z j)) (by advice [i, hf, hg]) (fun n => ?_) fun n => ?_
  all_goals
    refine (ρ n).bind_congr fun x => congrArg (Law.map · (x, ·)) (resample n (i n) _ _ _ fun j => ?_)
    grind

end Alike

/-! ## Advice and circuits are the same -/

section Circuits
variable [∀ n, Bits (X n)] [∀ n, Coded (Idx (X n))] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))] {μ ν : ∀ n, Law (X n)}

/-- A circuit can be given as advice. -/
theorem advised_of_polySize {f : ∀ n, X n → Y n} (h : PolySize f) (hX : PSpace enc X := by ptime)
    (hY : PSpace enc Y := by ptime) : ∀ᶠ e in advised, PTime (ext e X) fun p => f p.1 p.2 :=
  let ⟨_, hs, circ⟩ := h
  let ⟨a, _, short, time⟩ := exists_advice circ (pbound_of_polyBounded hs) hX hY
  ⟨a, short, fun _ he => time.pull (fun p => p) (PTree.ext_map (φ := fun n => n) he X)⟩

theorem Alike.indistinguishable (h : μ ≋ ν) (hX : PSpace enc X := by ptime) : Indistinguishable μ ν :=
  indistinguishable_iff_negligible.2 fun D hD => h.pr_sub (fun n x => D n x = 1)
    ((advised_of_polySize hD hX (.const F2)).mono fun _ h => .eq h (.const 1))

theorem Alike.of_indistinguishable (h : Indistinguishable μ ν) (hX : PSpace enc X := by ptime)
    (bounded : Bounded enc X := by ptime) : μ ≋ ν := by
  intro D hD
  obtain ⟨e, short, hn, hD⟩ := exists_of_advised hD
  obtain ⟨r, g, hr, hg, eq⟩ := hD.common (Z := fun _ _ => F2) (bounded.pull id hn)
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := e) (f := fun n (p : X n × Str (r n)) => g n p.1 p.2) (by ptime)
    ((hX.pull id hn).prod (.cube hr)) (.const F2)
  have random (n) : HasRandomCirc (D n) (r n + s n) := ⟨r n, Nat.le_add_right .., _, (circ n).mono (Nat.le_add_left ..), eq n⟩
  have outputs : Indistinguishable (fun n => (μ n).bind (D n)) fun n => (ν n).bind (D n) :=
    h.reduce (polyBounded_of_pbound ((hr.pbound.add hs).pull_of_size id short)) (.const 1)
      (.of_forall fun n _ _ h => by simpa using h.bind_random (random n) le_rfl)
  simpa only [negligible_def, advantage, abs_abs] using
    indistinguishable_iff_negligible.1 outputs (fun _ b => b) (.of_isProj fun _ => IsProj.id)

end Circuits

attribute [irreducible] Alike

end Deniable

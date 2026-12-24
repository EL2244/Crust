import NoAdvice.Method.FastTime
import NoAdvice.Circuits.Labels
import NoAdvice.Circuits.Programs
import ThreeXors.IndependentFactors.ShallowCircuit.EncryptingUnderLabelPairs

/-! # From labels to runs

For each item and each pair of values of its two hidden bits, a table is filled with the sum of two values of the weak
function f, under the two labels for these values. Three of the four tables involve a uniform label, and look uniform.
The fourth is a function of the hidden bits with a small branching program, since the labels are shallow. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical
open Pke.WeakPrfs (Desc law_pairPad_tables)

section Exact
variable {X W Car K Ω β : Type} [Fintype X] [Fintype W] [Fintype Car] (win : Car → Finset X) (pair : Car → W × W)

/-- Every label is evaluated at one point for each item, pair of values, summand and entry. -/
abbrev Address (X Car : Type) : Type := Car × ((F2 × F2) × F2) × (X → F2)

/-- The four tables of each item, from the values z under all the labels. -/
def fourTables (z : W → F2 → Address X Car → F2) (i : Car) (b : F2 × F2) : Table X :=
  fun x => pairPad id pair Prod.mk z i b (zeroOn (win i) x)

/-- The table that the hidden bits c select, if their labels are L and the evaluation points of all labels are z. -/
def selectedTable (f : K → β → F2) (L : W → K) (c : W → F2) (z : W × F2 → Address X Car → β) (i : Car) : Table X :=
  fourTables win pair (fun v _ x => f (L v) (z (v, c v) x)) i (c (pair i).1, c (pair i).2)

/-- The evaluation points of all labels, when the labels that c does not select are taken from the coins ξ. -/
def drawPoints (P : Ω → K → β) (L : W → K) (c : W → F2) (ξ : W × F2 → Ω × K) (i : W × F2) : β :=
  P (ξ i).1 (if i.2 = c i.1 then L i.1 else (ξ i).2)

/-- If the values under the unselected labels are uniform, so are the three unselected tables. -/
theorem law_fourTables (τ : W → Address X Car → F2) (c : W → F2) :
    (law fun u : W × F2 → Address X Car → F2 => fourTables win pair (plant₂ τ c fun v b => u (v, b))) =
      law fun idle : ∀ i, F2 × F2 → Bl (win i) => plantPair pair c
        (fun i => fourTables win pair (fun v _ => τ v) i (c (pair i).1, c (pair i).2)) fun i b => idle i b := by
  have tables := (law_comp (law_restrict (Ω := Address X Car → F2) (e := fun v : W => (v, c v + 1))
    fun _ _ h => congrArg Prod.fst h) fun T => pairPad id pair Prod.mk (plant₂ τ c fun v _ => T v)).trans
      (law_pairPad_tables pair (fun _ _ h => h) τ c)
  have idle := law_pi_congr fun i => law_pi_congr fun _ : F2 × F2 => law_comp_zeroOn (win i)
  refine Eq.trans (law_congr fun u => ?_) ((law_comp_congr tables fun T i b x => T i b (zeroOn (win i) x)).trans
    (Eq.trans (law_congr fun u => funext₂ fun i b => ?_) (law_comp_congr idle (plantPair pair c _))))
  · exact congrArg (fourTables win pair) (plant₂_idle τ c fun v b => u (v, b)).symm
  · by_cases h : b = (c (pair i).1, c (pair i).2) <;> simp only [plantPair, h, ite_true, ite_false]
    rfl

end Exact

variable {α : Type} {e : α → Unif.Tree} {X W Car Jx R : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (Car a)] [∀ a, Fintype (Car a)] [∀ a, Coded (Jx a)]
  [∀ a, Fintype (Jx a)] [∀ a, Coded (R a)] {κ π B T : α → ℕ} {f : ∀ a, V (κ a) → V (π a) → F2}

/-- An entry of the selected table has a small branching program in the hidden bits. -/
theorem uProg_selected {L : ∀ a, (W a → F2) → W a → V (κ a)} {q : ∀ a, W a × W a} {d : ∀ a, Desc (π a)}
    (hf : UProg e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) B) (hL : UProgs e L T) (hW : Unif.Listed e W)
    (hκ : PTime e κ) (hq : PTime e q) (hd : PTime e d) :
    UProg e (fun a c => f a (L a c (q a).1) (d a (c (q a).1, c (q a).2)).1 +
        f a (L a c (q a).2) (d a (c (q a).1, c (q a).2)).2)
      fun a => 8 * (B a * (κ a * T a + 1)) + 13 := by
  have idx : Unif.Listed e fun a => Idx (W a → F2) := by ptime
  have call {v : ∀ b : Σ _ : α, F2 × F2, W b.1} {x : ∀ b : Σ _ : α, F2 × F2, V (π b.1)}
      (hv : PTime (ext e fun _ => F2 × F2) v) (hx : PTime (ext e fun _ => F2 × F2) x) :=
    ((hf.pull _ ptree_ext).comp_affine (f := fun b (k : V (κ b.1)) => (k, x b)) (by ptime) (by ptime)).subst
      ((hL.pull _ ptree_ext).app hv) (idx.pull _ ptree_ext)
  have bit {v : ∀ b : Σ _ : α, F2 × F2, W b.1} {s : (Σ _ : α, F2 × F2) → F2} (hv : PTime (ext e fun _ => F2 × F2) v)
      (hs : PTime (ext e fun _ => F2 × F2) s) :
      UProg (ext e fun _ => F2 × F2) (fun b (c : W b.1 → F2) => c (v b) + s b + 1) fun _ => 1 :=
    UAffine.uProg (by ptime)
  refine (UProg.cases_of_indicator (ι := fun _ => F2 × F2) (c := fun a (c : W a → F2) => (c (q a).1, c (q a).2))
    (f := fun a b c => f a (L a c (q a).1) (d a b).1 + f a (L a c (q a).2) (d a b).2) (T := fun _ => 2)
    (S := fun a => 2 * (B a * (κ a * T a + 1)) + 1) idx (.const _)
    (((bit hq.weaken.fst PTime.var.fst).mul (bit hq.weaken.snd PTime.var.snd)).congr fun b c =>
      (by decide : ∀ x b : F2 × F2, (if x = b then 1 else 0 : F2) = (x.1 + b.1 + 1) * (x.2 + b.2 + 1)) _ _)
    (((call hq.weaken.fst hd.unlam.fst).add (call hq.weaken.snd hd.unlam.snd)).mono fun _ => ?_)).mono fun _ => ?_
  all_goals
    simp
    omega

/-- From an instance, its hidden bits and the evaluation points, an algorithm computes a run whose outputs are the
selected tables. The coefficients of its program do not depend on the hidden bits. -/
theorem exists_selected_run {φ : ∀ a, R a × (W a → F2) → W a → V (κ a)} {S : α → ℕ}
    (hf : UProg e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) B)
    (hφ : UProgs (ext e R) (fun ρ c => φ ρ.1 (ρ.2, c)) fun ρ => T ρ.1) (win : ∀ a, Car a → Finset (X a))
    (pair : ∀ a, Car a → W a × W a) (size : ∀ a, 8 * (B a * (κ a * T a + 1)) + 13 ≤ S a)
    (room : ∀ a, (S a + 1) * (Fintype.card (W a) + 1) ≤ Fintype.card (Jx a)) (hZ : Unif.Listed e fun a => X a → F2)
    (hW : Unif.Listed e W) (hJx : Unif.Listed e Jx) (hκ : PTime e κ) (hS : PTime e S)
    (hwin : PTime e win) (hpair : PTime e pair) :
    ∃ (rank : ∀ a, Jx a → ℕ) (run : ∀ a, R a × (W a → F2) → (W a × F2 → Address (X a) (Car a) → V (π a)) →
        Run (wiring (Car a) (rank a)) (X a) (W a)), PTime e rank ∧
      PTime (ext (ext e fun a => R a × (W a → F2)) fun s => W s.1 × F2 → Address (X s.1) (Car s.1) → V (π s.1))
        (fun z => run z.1.1 z.1.2 z.2) ∧
      ∀ a s z, IsRun (win a) (run a s z) ∧ (run a s z).1 = (run a (s.1, 0) z).1 ∧ (run a s z).2.1 = s.2 ∧
        (run a s z).2.2.2 = selectedTable (win a) (pair a) (f a) (φ a s) s.2 z := by
  have := hwin.listed
  obtain ⟨name, role, hname, hrole, inv⟩ := Unif.Listed.exists_retraction (ι := fun a => Fin (S a + 1) × Option (W a))
    (by ptime) hJx fun a => by simpa using room a
  -- A has the coefficients of the branching program for an instance, an item and the eight points of one entry.
  have code : PTree (ext (ext (ext e R) fun ρ => Car ρ.1) fun i => Desc (π i.1.1)) fun d => ext e R d.1.1 :=
    ptree_ext.pull _ ptree_ext
  obtain ⟨A, hA, program⟩ := ((uProg_selected (q := fun d => pair d.1.1.1 d.1.2) (hf.pull _ code.fst) (hφ.pull _ code)
    (by ptime) (by ptime) (by ptime) .var).mono fun d => size d.1.1.1).exists_pathSum hS.weaken.weaken.weaken
  let eight (a) (z : W a × F2 → Address (X a) (Car a) → V (π a)) (i x) : Desc (π a) := fun b =>
    (z ((pair a i).1, b.1) (i, (b, 0), zeroOn (win a i) x), z ((pair a i).2, b.2) (i, (b, 1), zeroOn (win a i) x))
  refine ⟨fun a j => (role a j).1, fun a s z => programRun (name a) (role a)
      (fun i u v o x => A ⟨⟨⟨a, s.1⟩, i⟩, eight a z i x⟩ u v (o.map position)) s.2,
    by have := hrole.unlam; ptime, ?time, fun a s z => ⟨isRun_programRun _ (inv a) ?blind, rfl, rfl, ?outputs⟩⟩
  case time =>
    exact (ptime_programRun
      (e := ext (ext e fun a => R a × (W a → F2)) fun s => W s.1 × F2 → Address (X s.1) (Car s.1) → V (π s.1))
      (A := fun z i u v o x => A ⟨⟨⟨z.1.1, z.1.2.1⟩, i⟩, eight z.1.1 z.2 i x⟩ u v (o.map position))
      (c := fun z => z.1.2.2) (by ptime) hS.weaken.weaken hname.weaken.weaken hrole.weaken.weaken
      (by unfold eight; ptime) (by ptime) :)
  case blind =>
    intro i u v o x x' same
    have : zeroOn (win a i) x = zeroOn (win a i) x' :=
      funext fun c => by by_cases h : c ∈ win a i <;> simp [zeroOn, h, same]
    exact congrArg (fun d => A ⟨⟨⟨a, s.1⟩, i⟩, d⟩ u v (o.map position))
      (show eight a z i x = eight a z i x' by simp only [eight, this])
  case outputs =>
    refine funext₂ fun i x => Eq.trans ?_ (program ⟨⟨⟨a, s.1⟩, i⟩, eight a z i x⟩ s.2).symm
    simp only [affForm_bits]
    rfl

variable [HasInput α]

/-- Beside all the evaluation points, the three tables of each item that are not selected look uniform. This is the
second part of Proposition 17.2 of the paper. -/
theorem secure_fourTables {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
    (f : ∀ a, V (κ a) → V (π a) → F2) (P : ∀ a, Ω a → V (κ a) → Address (X a) (Car a) → V (π a))
    (win : ∀ a, Car a → Finset (X a)) (pair : ∀ a, Car a → W a × W a) (L : ∀ a, W a → V (κ a)) (c : ∀ a, W a → F2)
    (hides : Secure e (fun a => law fun p : Ω a × V (κ a) => (P a p.1 p.2, fun i => f a p.2 (P a p.1 p.2 i)))
      fun a => law fun p : (Ω a × V (κ a)) × (Address (X a) (Car a) → F2) => (P a p.1.1 p.1.2, p.2))
    (hL : PTime e L) (hc : PTime e c := by ptime) (hwin : PTime e win := by ptime) (hpair : PTime e pair := by ptime)
    (hZ : Unif.Listed e fun a => X a → F2 := by ptime) (hκ : PTime e κ := by ptime) (hΩ : Coins e Ω := by ptime)
    (hP : PTime (ext (ext e Ω) fun p => V (κ p.1)) fun q => P q.1.1 q.1.2 q.2 := by ptime)
    (hf : PTime (ext (ext e fun a => V (κ a)) fun k => V (π k.1)) fun x => f x.1.1 x.1.2 x.2 := by ptime) :
    Secure e (fun a => law fun p : (W a × F2 → Ω a) × (W a → F2 → V (κ a)) =>
        let Y := plant₂ (L a) (c a) p.2
        let z i := P a (p.1 i) (Y i.1 i.2)
        (z, fourTables (win a) (pair a) fun v b x => f a (Y v b) (z (v, b) x)))
      fun a => law fun p : (W a × F2 → Ω a × V (κ a)) × ∀ i, F2 × F2 → Bl (win a i) =>
        let z := drawPoints (P a) (L a) (c a) p.1
        (z, plantPair (pair a) (c a) (selectedTable (win a) (pair a) (f a) (L a) (c a) z) fun i b => p.2 i b) := by
  have := hwin.listed
  have := hc.listed
  let key (a) (i : W a × F2) (k : V (κ a)) := if i.2 = c a i.1 then L a i.1 else k
  let points (a i) (k : Ω a × V (κ a)) := P a k.1 (key a i k.2)
  let values (a i) (k : Ω a × V (κ a)) (x) := f a (key a i k.2) (points a i k x)
  -- The values under each label that is not selected are replaced by uniform bits.
  have each : Secure (ext e fun a => W a × F2) (fun i => law fun k => (points i.1 i.2 k, values i.1 i.2 k))
      fun i => law fun k : _ × (Address (X i.1) (Car i.1) → F2) =>
        (points i.1 i.2 k.1, if i.2.2 = c i.1 i.2.1 then values i.1 i.2 k.1 else k.2) :=
    .of_sub (fun i => i.2.2 ≠ c i.1 i.2.1) (hides.weaken.restrict.congr
      (fun i => by simp only [values, points, key, ite_eq_right i.2]) fun i => by simp only [points, key, ite_eq_right i.2])
      fun i h => by simp only [ite_eq_left (not_not.1 h)]; exact (law_fst _).symm
  refine ((each.family (hf := by unfold values points key; ptime) (hg := by unfold values points key; ptime)).map
    (fun a z => (fun i => (z i).1, fourTables (win a) (pair a) fun v b => (z (v, b)).2))
    (by unfold fourTables pairPad id; ptime)).congr (fun a => ?_) fun a => ?_
  · exact (law_equiv ⟨fun ξ : W a × F2 → Ω a × V (κ a) => (fun i => (ξ i).1, fun v b => (ξ (v, b)).2),
      fun p i => (p.1 i, p.2 i.1 i.2), fun _ => rfl, fun _ => rfl⟩ _).symm
  refine Eq.trans (law_prod_congr fun ξ => ?_) (law_equiv (Equiv.arrowProdEquivProdArrow ..).symm _)
  let z := drawPoints (P a) (L a) (c a) ξ
  have tables := law_fourTables (win a) (pair a) (fun v x => f a (L a v) (z (v, c a v) x)) (c a)
  have same (u : W a × F2 → Address (X a) (Car a) → F2) :
      (plant₂ (fun v x => f a (L a v) (z (v, c a v) x)) (c a) fun v b => u (v, b)) =
        fun v b => if b = c a v then values a (v, b) (ξ (v, b)) else u (v, b) := by
    refine funext₂ fun v b => if_ctx_congr .rfl (fun selected : b = c a v => ?_) fun _ => rfl
    subst selected
    exact funext fun x => congrArg (f a · (z (v, c a v) x)) (ite_eq_left rfl).symm
  exact (law_comp_congr tables.symm fun t => (z, t)).trans
    (law_congr fun u => (congrArg (fun y => (z, fourTables (win a) (pair a) y)) (same u) :))

/-- **From labels to runs** (Proposition 17.5 of the paper). If a hint problem is hard on average, and its labels and
the weak function have small branching programs, then for any items, windows and pairs of hidden bits a run can be
drawn whose hidden bit v₀ is unpredictable. -/
theorem hardRuns_of_labels {φ : ∀ a, R a × (W a → F2) → W a → V (κ a)} {v₀ : ∀ a, W a} {S : α → ℕ}
    (hard : HardOnAverage e φ v₀) (secure : SecureFunction e (fun a => Address (X a) (Car a)) f)
    (hf : UProg e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) B)
    (hφ : UProgs (ext e R) (fun ρ c => φ ρ.1 (ρ.2, c)) fun ρ => T ρ.1)
    (time : PTime (ext e fun a => R a × (W a → F2)) fun s => φ s.1 s.2) (win : ∀ a, Car a → Finset (X a))
    (pair : ∀ a, Car a → W a × W a) (size : ∀ a, 8 * (B a * (κ a * T a + 1)) + 13 ≤ S a)
    (room : ∀ a, (S a + 1) * (Fintype.card (W a) + 1) ≤ Fintype.card (Jx a)) (hZ : Unif.Listed e fun a => X a → F2)
    (hW : Unif.Listed e W) (hJx : Unif.Listed e Jx) (hκ : PTime e κ) (hS : PTime e S) (hv : PTime e v₀)
    (hwin : PTime e win) (hpair : PTime e pair) :
    ∃ rank : ∀ a, Jx a → ℕ, PTime e rank ∧ HardRuns e (fun a => wiring (Car a) (rank a)) win pair v₀ := by
  have := hwin.listed
  obtain ⟨Ω, _, _, _, P, hΩ, hP, -, hides⟩ := secure
  have value : PTime (ext (ext e fun a => V (κ a)) fun k => V (π k.1)) fun x => f x.1.1 x.1.2 x.2 :=
    (hf.pull (e' := ext (ext e fun a => V (κ a)) fun k => V (π k.1)) (·.1.1) (ptree_ext.pull _ ptree_ext)).ptime
      (x := fun x => (x.1.2, x.2)) (by ptime) (by ptime)
  have tables := secure_fourTables (e := ext e fun a => R a × (W a → F2)) (fun s => f s.1) (fun s => P s.1)
    (fun s => win s.1) (fun s => pair s.1) (fun s => φ s.1 s.2) (fun s => s.2.2) hides.weaken time
  obtain ⟨rank, run, hrank, hrun, facts⟩ := exists_selected_run hf hφ win pair size room hZ hW hJx hκ hS hwin hpair
  choose isRun coef hidden outputs using facts
  -- The reduction evaluates f under all the labels that it is given, and writes the program from the points.
  obtain ⟨Ω', _, _, _, draw, coins, hdraw, unpredictable⟩ := hard.through
    (fun a (ω : W a × F2 → Ω a) p => ((run a (p.1, 0) fun i => P a (ω i) (p.2 i.1 i.2)).1,
      fourTables (win a) (pair a) fun v b x => f a (p.2 v b) (P a (ω (v, b)) (p.2 v b) x)))
    (fun a s (ξ : W a × F2 → Ω a × V (κ a)) (idle : ∀ i, F2 × F2 → Bl (win a i)) =>
      shownOfRun (pair a) (run a s (drawPoints (P a) (φ a s) s.2 ξ)) idle) hv (by ptime)
    (by unfold fourTables pairPad id; ptime) <| by
      have shown := tables.map fun s y => ((run s.1 (s.2.1, 0) y.1).1, y.2)
      refine shown.congr (fun s => ?_) fun s => ?_
      · rfl
      · simp only [shownOfRun, coef s.1 s.2, hidden, outputs]
        rfl
  exact ⟨rank, hrank, fun a => Ω' a × (W a × F2 → Ω a × V (κ a)), inferInstance, inferInstance, inferInstance,
    fun a ξ => run a (draw a ξ.1) (drawPoints (P a) (φ a (draw a ξ.1)) (draw a ξ.1).2 ξ.2), by ptime,
    by unfold drawPoints; ptime, fun _ _ => isRun .., by simpa only [hidden] using unpredictable⟩

end NoAdvice

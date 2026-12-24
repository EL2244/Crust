import BlockCiphers.ShortWitnesses.Summation.ReplacingUnselectedKeys
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit

/-! Distributions indistinguishable from a mixture of planted matrices (`Planted`) are closed under uniform mixing
and under joining independent parts. A small circuit that maps every instance of one hint problem to such a
distribution for another turns a solver for the second into a solver for the first (`Finds.of_planted`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

variable {lam s : ℕ} {δ δ' : ℝ}

namespace Coord

/-- A coordinate set in which every coordinate is one-sided. -/
abbrev oneSided (ι : Type) [Fintype ι] : Coord := ⟨ι, fun _ => True⟩
/-- The disjoint union of a family of coordinate sets. -/
abbrev sigma {ι : Type} [Fintype ι] (c : ι → Coord) : Coord := ⟨Σ i, (c i).X, fun p => (c p.1).one p.2⟩

variable {c c₀ : Coord} {O O' : Type} [Bits O] [Bits O']

theorem hasSides_mixed (c : Coord) : c.HasSides .mixed := fun _ _ => rfl
theorem hasSides_two {ι : Type} [Fintype ι] {k : Sides} : (two ι).HasSides k := fun _ => False.elim
theorem HasSides.sum {k : Sides} (h₀ : c₀.HasSides k) (h : c.HasSides k) : (c₀.sum c).HasSides k :=
  Sum.rec h₀ h
theorem HasSides.sigma {ι : Type} [Fintype ι] {c : ι → Coord} {k : Sides} (h : ∀ i, (c i).HasSides k) :
    (sigma c).HasSides k := fun p => h p.1 p.2

/-- Planting uses only the values at live coordinates. -/
theorem plant_congr {G G' : c.X → Key lam} {x : c.X → F2} (h : ∀ a, ¬(c.one a ∧ x a = 0) → G a = G' a) (Z : c.Mat lam) :
    c.plant G x Z = c.plant G' x Z := by
  funext a b; unfold plant; split_ifs with hb
  · exact h a hb.2
  · rfl
theorem sel_plant (G : c.X → Key lam) (x : c.X → F2) (Z : c.Mat lam) (a : c.X) (h : ¬(c.one a ∧ x a = 0)) :
    c.sel (c.plant G x Z) x a = G a := by
  simp only [sel, plant, h, ite_false, not_false_eq_true, and_self, ite_true]

/-- If the view is a shift of each pad separately, every key other than the planted ones can be replaced. -/
theorem idle (c : Coord) {K P β : Type} [Finite K] [Nonempty K] [Finite P] [Nonempty P] [Bits P] [Bits β] {ε : ℝ}
    {pad : K → P} (h : Pseudorandom s ε pad) {Φ : (c.X → F2 → P) → β} (hΦ : EntryShift Φ) (G : c.X → K)
    (x : c.X → F2) : (law fun Z => Φ fun a b => pad (c.plant G x Z a b)) ≈[s, 2 * Fintype.card c.X * ε]
      law fun U => Φ (c.plant (fun a => pad (G a)) x U) := by
  classical
  refine (hΦ.replace h (fun a b => b = x a ∧ ¬(c.one a ∧ x a = 0)) G).mono le_rfl
    (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [mul_comm])

variable {μ μ' : Law (O × c.Mat lam)} {g : O → (c.X → F2) → c.X → Key lam} {good : O → (c.X → F2) → Prop}

theorem Planted.trans (h : μ ≈[s, δ] μ') (h' : c.Planted s δ' μ' g good) : c.Planted s (δ + δ') μ g good := by
  obtain ⟨Ξ, _, _, o, x, hg, e⟩ := h'
  exact ⟨Ξ, inferInstance, inferInstance, o, x, hg, h.trans e⟩
theorem Planted.congr {Ω : Type} [Finite Ω] [Nonempty Ω] {X Y : Ω → O × c.Mat lam} (h : c.Planted s δ (law X) g good)
    (e : ∀ ω, Y ω = X ω) : c.Planted s δ (law Y) g good := law_congr e ▸ h
theorem Planted.mono (h : c.Planted s δ μ g good) (hδ : δ ≤ δ') : c.Planted s δ' μ g good := by
  obtain ⟨Ξ, _, _, o, x, hg, e⟩ := h
  exact ⟨Ξ, inferInstance, inferInstance, o, x, hg, e.mono le_rfl hδ⟩

/-- Advice: a uniform mixture of planted laws is planted. -/
theorem Planted.mix {Ξ : Type} [Finite Ξ] [Nonempty Ξ] {μ : Ξ → Law (O × c.Mat lam)}
    (h : ∀ ξ, c.Planted s δ (μ ξ) g good) : c.Planted s δ ((unif Ξ).bind μ) g good := by
  choose Ω _ _ o x hg e using h
  refine ⟨Ξ × ∀ ξ, Ω ξ, inferInstance, inferInstance, fun p => o p.1 (p.2 p.1), fun p => x p.1 (p.2 p.1),
    fun p => hg _ _, ?_⟩
  rw [← law_equiv (Equiv.prodAssoc ..).symm, law_prod]
  refine Indist.bind _ fun ξ => ?_
  convert e ξ using 1
  exact law_comp_fst (fun _ => law_apply ξ) fun p => (o ξ p.1, c.plant (g (o ξ p.1) (x ξ p.1)) (x ξ p.1) p.2)

/-- A uniform matrix together with a string that depends only on the selected entries and determines them. -/
theorem Planted.replant {Ξ : Type} [Finite Ξ] [Nonempty Ξ] (x : Ξ → c.X → F2) (t : Ξ → (c.X → Key lam) → O)
    (hg : ∀ ξ Y a, ¬(c.one a ∧ x ξ a = 0) → g (t ξ (c.sel Y (x ξ))) (x ξ) a = Y a (x ξ a))
    (hgood : ∀ ξ Y, good (t ξ (c.sel Y (x ξ))) (x ξ)) :
    c.Planted s 0 (law fun p : Ξ × c.Mat lam => (t p.1 (c.sel p.2 (x p.1)), p.2)) g good := by
  refine ⟨Ξ × c.Mat lam, inferInstance, inferInstance, fun p => t p.1 (c.sel p.2 (x p.1)), fun p => x p.1,
    fun p => hgood _ _, Indist.of_eq ?_⟩
  -- swap the live entries between two uniform matrices
  let put (ξ : Ξ) (Y Z : c.Mat lam) : c.Mat lam := c.plant (fun a => Y a (x ξ a)) (x ξ) Z
  have inv : Function.Involutive fun p : (Ξ × c.Mat lam) × c.Mat lam =>
      ((p.1.1, put p.1.1 p.1.2 p.2), put p.1.1 p.2 p.1.2) := by
    rintro ⟨⟨ξ, Y⟩, Z⟩
    have back (Y Z : c.Mat lam) : put ξ (put ξ Y Z) (put ξ Z Y) = Y := by
      funext a b
      simp only [put, plant]
      split_ifs with h h' <;> simp_all
    simp only [back]
  rw [← law_comp (law_fst_of_bijective inv.bijective)]
  refine law_congr fun p =>
    Prod.ext (congrArg (t _) (funext fun a => ?_)) (plant_congr (fun a h => (hg _ _ a h).symm) _)
  by_cases h : c.one a ∧ x p.1.1 a = 0
  · simp only [sel, h, and_self, ite_true]
  · rw [sel_plant _ _ _ _ h, sel, ite_eq_right h]

/-- Independent planted parts, together with a part planted at fixed values. -/
theorem Planted.glue {ι : Type} [Fintype ι] {c : ι → Coord} {O Ω : ι → Type} [∀ i, Bits (O i)] [∀ i, Finite (Ω i)]
    [∀ i, Nonempty (Ω i)] {X : ∀ i, Ω i → O i × (c i).Mat lam} {g : ∀ i, O i → ((c i).X → F2) → (c i).X → Key lam}
    {good : ∀ i, O i → ((c i).X → F2) → Prop} (h : ∀ i, (c i).Planted s δ (law (X i)) (g i) (good i))
    {F : (∀ i, O i) → O'} (hF : IsShift F) (G₀ : c₀.X → Key lam) (x₀ : c₀.X → F2)
    {g' : O' → ((c₀.sum (sigma c)).X → F2) → (c₀.sum (sigma c)).X → Key lam}
    {good' : O' → ((c₀.sum (sigma c)).X → F2) → Prop}
    (spec : ∀ o (x : ∀ i, (c i).X → F2), (∀ i, good i (o i) (x i)) →
      good' (F o) (Sum.elim x₀ fun p => x p.1 p.2) ∧
      (∀ a, ¬(c₀.one a ∧ x₀ a = 0) → g' (F o) (Sum.elim x₀ fun p => x p.1 p.2) (.inl a) = G₀ a) ∧
      ∀ i a, g' (F o) (Sum.elim x₀ fun p => x p.1 p.2) (.inr ⟨i, a⟩) = g i (o i) (x i) a) :
    (c₀.sum (sigma c)).Planted s (Fintype.card ι * δ) (law fun p : c₀.Mat lam × ∀ i, Ω i =>
      (F fun i => (X i (p.2 i)).1, Sum.elim (c₀.plant G₀ x₀ p.1) fun q => (X q.1 (p.2 q.1)).2 q.2)) g' good' := by
  choose Ξ _ _ o x hg e using h
  refine ⟨∀ i, Ξ i, inferInstance, inferInstance, fun ξ => F fun i => o i (ξ i),
    fun ξ => Sum.elim x₀ fun p => x p.1 (ξ p.1) p.2, fun ξ => (spec _ _ fun i => hg i (ξ i)).1, ?_⟩
  have := (Indist.pi e).shift_advice (Ξ := c₀.Mat lam) (Φ := fun Z T =>
    ((F fun i => (T i).1, Sum.elim (c₀.plant G₀ x₀ Z) fun q => (T q.1).2 q.2) : O' × (c₀.sum (sigma c)).Mat lam))
    fun Z => (hF.comp (by fun_prop)).prodMk (.sumElim (.const _) (by fun_prop))
  let split : c₀.Mat lam × (∀ i, Ξ i × (c i).Mat lam) ≃ (∀ i, Ξ i) × (c₀.sum (sigma c)).Mat lam :=
    { toFun p := (fun i => (p.2 i).1, Sum.elim p.1 fun q => (p.2 q.1).2 q.2)
      invFun p := (fun a => p.2 (.inl a), fun i => (p.1 i, fun a => p.2 (.inr ⟨i, a⟩)))
      left_inv _ := rfl
      right_inv p := Prod.ext rfl (funext fun a => by cases a <;> rfl) }
  rw [← law_equiv split]
  convert this using 2
  · simp
  funext p
  obtain ⟨-, h₀, h₁⟩ := spec (fun i => o i (p.2 i).1) (fun i => x i (p.2 i).1) fun i => hg i _
  refine Prod.ext rfl (funext fun a => funext fun b => ?_)
  rcases a with a | ⟨i, a⟩
  · exact congrFun₂ (plant_congr (c := c₀) h₀ p.1) a b
  · exact congrFun₂ (plant_congr (c := c i) (fun a _ => h₁ i a) (p.2 i).2) a b

/-- Any instance that is mapped to a mixture of planted instances is solved by a solver for the planted ones. -/
theorem Finds.of_planted {c' : Coord} {D D' Ω : Type} [Bits D] [Bits D'] [Finite Ω] [Nonempty Ω]
    {g : D → (c.X → F2) → c.X → Key lam} {g' : D' → (c'.X → F2) → c'.X → Key lam} {τ : (c.X → F2) → F2}
    {τ' : (c'.X → F2) → F2} {R : Ω → D × c.Mat lam → D' × c'.Mat lam} {S w : ℕ} {η : ℝ} (hR : ∀ ω, HasCirc (R ω) w)
    (h : ∀ d x, c'.Planted s δ (law fun p : Ω × c.Mat lam => R p.1 (d, c.plant (g d x) x p.2)) g'
      fun _ x' => τ' x' = τ x) (hS : S ≤ s) (hf : c'.Finds g' τ' S η) : c.Finds g τ (S + w) (η + δ) := by
  obtain ⟨Ω', _, _, A, hA, err⟩ := hf
  refine ⟨Ω' × Ω, inferInstance, inferInstance, fun ω y => A ω.1 (R ω.2 y), fun ω => (hA _).comp (hR _), fun d x => ?_⟩
  obtain ⟨Ξ, _, _, o, x', hx, e⟩ := h d x
  let E (p : Ω × c.Mat lam) := R p.1 (d, c.plant (g d x) x p.2)
  let M (p : Ξ × c'.Mat lam) := (o p.1, c'.plant (g' (o p.1) (x' p.1)) (x' p.1) p.2)
  calc _ = (unif Ω').ex fun ω => (law E).pr fun y => A ω y ≠ τ x := by
        rw [← law_bijective (Equiv.prodAssoc ..).symm.bijective, law_prod]
        rfl
    _ ≤ (unif Ω').ex fun ω => ((law M).pr fun y => A ω y ≠ τ x) + δ :=
        Law.ex_mono _ fun ω => e.pr_ne ((hA ω).mono hS) _
    _ = ((unif Ξ).ex fun ξ => (unif (Ω' × c'.Mat lam)).pr fun p => A p.1 (M (ξ, p.2)) ≠ τ x) + δ := by
        rw [Law.ex_add, Law.ex_const, law_prod, unif_prod]
        exact congrArg (fun μ : Law F2 => (μ.pr (· ≠ τ x)) + δ)
          ((unif _).bind_comm (unif Ξ) fun ω ξ => law fun Z => A ω (M (ξ, Z)))
    _ ≤ _ := add_le_add_left ((Law.ex_mono _ fun ξ => hx ξ ▸ err (o ξ) (x' ξ)).trans (Law.ex_const ..).le) _

end Coord

namespace Queries
variable {c c' : Coord} {Pt : Str}

theorem bit_point (Q : Queries c Pt) (x : c.X → F2) (q : Q.Q) (j : Idx Pt) :
    bit j (Q.point x q) = (Q.src q j).elim 0 x := bit_bitsEquiv_symm ..
theorem isProj_point (Q : Queries c Pt) (q : Q.Q) : IsProj (Q.point · q) := fun j => by
  simp only [bit_point]
  exact IsProj.elim (Q.src q j) (.const 0) .id ()

/-- One family of queries per index, each read through an embedding of coordinates. -/
def lift {ι : Type} [Fintype ι] {c : ι → Coord} (Q : ∀ i, Queries (c i) Pt) (e : ∀ i, (c i).X → c'.X)
    (he : ∀ i a, c'.one (e i a) → (c i).one a) : Queries c' Pt where
  Q := Σ i, (Q i).Q
  src q j := ((Q q.1).src q.2 j).map (e q.1)
  two q j a h := by
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    exact fun h1 => (Q q.1).two q.2 j b hb (he _ _ h1)
theorem point_lift {ι : Type} [Fintype ι] {c : ι → Coord} (Q : ∀ i, Queries (c i) Pt) (e : ∀ i, (c i).X → c'.X)
    (he : ∀ i a, c'.one (e i a) → (c i).one a) (x : c'.X → F2) (i : ι) (q : (Q i).Q) :
    (lift Q e he).point x ⟨i, q⟩ = (Q i).point (fun a => x (e i a)) q :=
  congrArg _ (funext fun j => by cases h : (Q i).src q j <;> simp [lift, h])
end Queries

theorem LockSig.Small.mono {Pt K A : Str} {σ : LockSig lam Pt K A} {S S' C C' g g' : ℕ} (h : σ.Small S C g)
    (hS : S ≤ S') (hC : C ≤ C') (hg : g ≤ g') : σ.Small S' C' g' :=
  ⟨h.len_T.trans hS, h.len_Env.trans hS, h.card_X.trans hS, h.len_ans.trans hS, h.op_circ.mono hC, h.card_Q.trans hg⟩

namespace Release
variable {Pt K A : Str} {σ : LockSig lam Pt K A} {D : Type} [Fintype D]

/-- The construction unchanged, with the error increased. -/
def weaken (R : Release σ D s δ) (h : δ ≤ δ') : Release σ D s δ' :=
  { R with secure := fun P env I β => (R.secure P env I β).mono h }

theorem Small.mono {R : Release σ D s δ} {S S' g g' : ℕ} (h : R.Small S g) (hS : S ≤ S') (hg : g ≤ g') :
    R.Small S' g' :=
  ⟨h.card_Call.trans hS, h.len_Out.trans hS, h.card_X.trans hS, h.op_circ.mono hS, h.card_Q.trans hg⟩

theorem Small.weaken {R : Release σ D s δ} {S g : ℕ} (h : R.Small S g) (hδ : δ ≤ δ') : (R.weaken hδ).Small S g :=
  ⟨h.card_Call, h.len_Out, h.card_X, h.op_circ, h.card_Q⟩

/-- Replacement of calls of locks that are close to simulated ones. -/
theorem replace (R : Release σ D s δ) {P : Pt → K} {env : R.Call → σ.Env} (I : ∀ c, σ.Ideal P (env c)) (β : D → F2)
    {Ω : R.Call → Type} [∀ c, Finite (Ω c)] [∀ c, Nonempty (Ω c)] (make : ∀ c, Ω c → D → (F2 → A) → σ.X.Mat lam → σ.T)
    (h : ∀ c j a Y, (law fun ω => make c ω j a Y) ≈[s, δ'] law ((I c).run (a (β j)) Y)) :
    R.X.Planted s (Fintype.card R.Call * δ' + δ) (law fun p : R.Ω × ∀ c, Ω c =>
        (R.asm p.1 fun c => make c (p.2 c) (R.idx p.1 c) (R.pay p.1 c) (R.sub p.1 c), R.mat p.1))
      (fun o x => R.op (env, o, x, fun q => P (R.Q.point x q))) fun _ x => x R.sum = ∑ j, β j := by
  refine Coord.Planted.trans (Indist.law_prod fun ω => ?_) (R.secure P env I β)
  have := (Indist.pi fun c => h c (R.idx ω c) (R.pay ω c) (R.sub ω c)).map_shift
    (f := fun T => (R.asm ω T, R.mat ω)) ((R.shift ω).prodMk (.const _))
  simpa using this

end Release

end Pke.Kdm

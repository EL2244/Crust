import AnyHardCode.Basic.Circuits
import AnyHardCode.Calculus.Literals

/-! # When a line hides

If a test cannot tell the two letters of certain literals apart, and these literals satisfy a line, then the test cannot
read that line. This is the hybrid argument over the places of the first message. We phrase it for a test on bit strings
that is run on a writing with any other bits before and after it, since that passes from the inputs of a gate to the gate. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {X : Type} [Coded X] {T : Word → ℝ} {ε δ : ℝ}

/-- Whatever bits surround a sample, the mean of `T` changes by at most `ε` if it is drawn from `ν` in place of `μ`. -/
def Blind (T : Word → ℝ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ before after, |(μ.ex fun x => T (before ++ encode x ++ after)) - ν.ex fun x => T (before ++ encode x ++ after)| ≤ ε

theorem Blind.refl (nonneg : 0 ≤ ε) (μ : Law X) : Blind T ε μ μ := fun _ _ => by simpa

theorem Blind.symm {μ ν : Law X} (h : Blind T ε μ ν) : Blind T ε ν μ := fun u v => (abs_sub_comm ..).trans_le (h u v)

theorem Blind.mono {μ ν : Law X} (h : Blind T ε μ ν) (le : ε ≤ δ) : Blind T δ μ ν := fun u v => (h u v).trans le

theorem Blind.trans {μ ν π : Law X} (h : Blind T ε μ ν) (h' : Blind T δ ν π) : Blind T (ε + δ) μ π := fun u v =>
  (abs_sub_le ..).trans (add_le_add (h u v) (h' u v))

variable {ι : Type} [Fintype ι] [Coded ι]

/-- One entry of a tuple is a segment of its code. -/
theorem Tuple.encode_update [DecidableEq ι] {D : ι → Type} [∀ i, Coded (D i)] (d : ∀ i, D i) (i : ι) :
    ∃ before after, ∀ x, encode (Tuple.mk (Function.update d i x)) = before ++ encode x ++ after := by
  obtain ⟨l, r, all⟩ := List.append_of_mem (mem_allOf i)
  have distinct : (l ++ i :: r).Nodup := all ▸ nodup_allOf
  let code (d : ∀ i, D i) (l : List ι) : Word := l.flatMap fun j => true :: encode (d j)
  refine ⟨code d l ++ [true], code d r ++ [false], fun x => ?_⟩
  have same (l : List ι) (h : i ∉ l) : code d l = code (Function.update d i x) l :=
    List.flatMap_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  rw [same l (by grind), same r (by grind)]
  simp [encode_eq, all, code]

/-- The hybrid argument. -/
theorem Blind.tuple {D : ι → Type} [∀ i, Coded (D i)] {μ ν : ∀ i, Law (D i)} (h : ∀ i, Blind T ε (μ i) (ν i)) :
    Blind T (Fintype.card ι * ε) ((Law.pi μ).map Tuple.mk) ((Law.pi ν).map Tuple.mk) := by
  classical
  suffices hybrid : ∀ S : Finset ι,
      Blind T (S.card * ε) ((Law.pi μ).map Tuple.mk) ((Law.pi (S.piecewise ν μ)).map Tuple.mk) by
    simpa using hybrid Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Blind.refl le_rfl _
  | insert i S new ih =>
    refine (ih.trans (δ := ε) fun u v => ?_).mono (by simp [new, add_mul])
    rw [Finset.piecewise_insert, Law.pi_update, Law.ex_map, Law.ex_pi_update _ i]
    refine (Law.pi (S.piecewise ν μ)).abs_ex_sub_le_const fun d => ?_
    obtain ⟨before, after, segment⟩ := Tuple.encode_update d i
    simpa [segment, new] using h i (u ++ before) (after ++ v)

variable {F : Type} [Field F] [Fintype F] [Coded F]

/-- The test `T` cannot read the line `A`. -/
def Line.Hides (A : Line F) (T : Word → ℝ) (ε : ℝ) : Prop := ∀ v w, Blind T ε (A.write v) (A.write w)

theorem Line.Hides.mono {A : Line F} (h : A.Hides T ε) (le : ε ≤ δ) : A.Hides T δ := fun v w => (h v w).mono le

/-- A literal hides if its letters look alike. -/
theorem hides_literal {G : Type} [Group G] [Finite G] [Coded G] [MulAction G X] [Finite X] {H : Masking G} {y₀ y₁ : X}
    (nonneg : 0 ≤ ε) (h : Blind T ε (masked H y₀) (masked H y₁)) : (literal F H y₀ y₁).Hides T (Fintype.card F * ε) :=
  fun _ _ => Blind.tuple fun β => by
    split_ifs
    exacts [.refl nonneg _, h.symm, h, .refl nonneg _]

/-- A gate hides if the inputs that hide support a sharing of 1. -/
theorem hides_gate {Ξ : Gate F ι} {A : ι → Line F} {c : ι → F} (nonneg : 0 ≤ ε) (witness : Ξ.Shares 1 c)
    (h : ∀ i, c i ≠ 0 → (A i).Hides T ε) : (gate Ξ A).Hides T (Fintype.card ι * ε) := fun v w before after => by
  rw [show (gate Ξ A).write v = _ from (Gate.draw_shift (witness.mul (v - w)) _).symm]
  refine Ξ.draw.abs_ex_sub_le_const fun p => ?_
  have shares := Blind.tuple (T := T) (ε := ε) (μ := fun i => (A i).write ((v - w) * c i + p.2 i))
    (ν := fun i => (A i).write (p.2 i)) (fun i => by
      by_cases used : c i = 0
      · simpa [used] using Blind.refl nonneg _
      · exact h i used _ _) (before ++ true :: encode (w - p.1)) after
  have code (t : F) (d : Tuple fun i => (A i).Data) :
      before ++ encode (β := (gate Ξ A).Data) (t, d) = before ++ true :: encode t ++ encode d := by
    rw [List.append_assoc]
    rfl
  simp only [Law.ex_map, ← code] at shares
  simp only [show v - ((v - w) * 1 + p.1) = w - p.1 by ring]
  exact shares

theorem hides_all {A : ι → Line F} {N : ℝ} (nonneg : 0 ≤ ε) (few : Fintype.card ι ≤ N) (h : ∀ i, (A i).Hides T ε) :
    (⋀ i, A i).Hides T (N * ε) :=
  (hides_gate (c := fun _ => 1) nonneg (by simp) fun i _ => h i).mono (by gcongr)

open Classical in
theorem hides_any {A : ι → Line F} {N : ℝ} (nonneg : 0 ≤ ε) (few : Fintype.card ι ≤ N) (i : ι) (h : (A i).Hides T ε) :
    (⋁ i, A i).Hides T (N * ε) :=
  (hides_gate (c := fun j => if j = i then 1 else 0) nonneg (by simp) (by simpa using h)).mono (by gcongr)

/-! ## Circuits as tests -/

/-- Suppose that a line hides from every test that is blind to the laws on `X` which look alike to circuits. Then its writings
look alike to circuits that are only polynomially smaller. -/
theorem exists_alike_of_hides {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Coded (X a)] {A : α → Line F} (hX : Bounded e X)
    (hA : Bounded e fun a => (A a).Data) : ∃ s, PBound e s ∧ ∀ a S γ ε,
      (∀ T, (∀ μ ν : Law (X a), Alike (S + s a) γ μ ν → Blind T γ μ ν) → (A a).Hides T ε) →
        Alike S ε ((A a).write 1) ((A a).write 0) := by
  obtain ⟨b, bound, short⟩ := hA
  obtain ⟨W, hW, le⟩ := bound.exists_ptime
  let read (a : α) (w : Word) : Tree := (Tree.parse (w.take (W a))).fst
  have words : Bounded e fun a => {w : Word // w.length ≤ W a} := (Listed.const Bool).bounded.list hW.pbound
  obtain ⟨s, hs, alike⟩ := PTime.alike_advice (f := fun a z (x : X a) => read a (z.1.1 ++ encode x ++ z.2.1))
    (PTree.fst (.parse (by polytime))) (words.prod words) hX
  refine ⟨s, hs, fun a S γ ε hides m D circuit => ?_⟩
  let T (w : Word) : ℝ := (Law.pure (read a w)).pr fun t => D (codeBits m t) = 1
  have whole (d : (A a).Data) : T ([] ++ encode d ++ []) = (Law.pure d).pr fun d => D (codeBits m d) = 1 := by
    simp only [T, read, List.nil_append, List.append_nil]
    rw [List.take_of_length_le ((codeLength_eq d).trans_le ((short a d).trans (le a))), ← List.append_nil (encode d)]
    erw [Tree.parse_word_append]
    rfl
  have blind := hides T (fun μ ν h u v => by
    have cut (x : X a) : T (u ++ encode x ++ v) = T (u.take (W a) ++ encode x ++ v.take (W a)) := by
      simp only [T, read, List.take_append, List.take_take, List.length_append, List.length_take, min_self]
      congr 6 <;> first | omega | (congr 1; omega)
    simp only [cut]
    exact alike a (⟨_, List.length_take_le _ u⟩, ⟨_, List.length_take_le _ v⟩) h m D circuit) 1 0 [] []
  simp only [whole] at blind
  exact blind

end AnyHardCode

import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorFromComponents
import ThreeXors.ThinTables.Tables.SamplingThinSpaces
import Foundations.PolyTime.Program.Closure

/-! # A generator that stretches by one bit

This is a form of Lemma 13.15(b). A secure quadratic generator with few components and large windows gives a
pseudorandom generator from N to N + 1 bits, with small branching programs that are written in polynomial time
(`exists_uStep_of_quadratic`). The seed lists the free entries of all components, and the output is the generated table
at its first N + 1 points. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Unif

/-- The first N + 1 entries of a pseudorandom table are pseudorandom. -/
private theorem pseudorandom_firstPoints {n N s : ℕ} {ε : ℝ} {T : V N → V n → F2} (h : Pseudorandom s ε T)
    (lt : N < 2 ^ n) : Pseudorandom s ε fun k => ((fun i : Fin N => T k (bin n i), T k (bin n N)) : V N × F2) :=
  (h.restrict (e := fun i : Fin (N + 1) => bin n i) fun i j e =>
    Fin.ext (bin_injOn (i.2.trans_le lt) (j.2.trans_le lt) e)).map_proj
    (f := fun y => (fun i : Fin N => y i.castSucc, y (Fin.last N))) (by fun_prop)
    (law_bijective ((Fin.snocEquiv fun _ => F2).symm.trans (Equiv.prodComm ..)).bijective)

/-- A secure quadratic generator is pseudorandom as a function of N seed bits. There is one bit for each component and
each setting of the coordinates outside its window, and `φ` numbers them. -/
private theorem Quadratic.HoldsOn.pseudorandom {X Pr Co : Type} [Fintype X] [DecidableEq X] [Fintype Pr] [Fintype Co]
    {q : Quadratic X Pr Co} {s N : ℕ} {ε : ℝ} (h : q.HoldsOn ∅ s ε) (φ : (Σ γ, {c // c ∉ q.win γ} → F2) ≃ Fin N) :
    Pseudorandom s ε fun (b : V N) (x : X → F2) => Quadratic.value q.word fun γ => b (φ ⟨γ, fun c => x c⟩) := by
  let f : V N →+ ∀ γ, Bl (∅ ∪ q.win γ) := .mk' (fun b γ => ⟨fun x => b (φ ⟨γ, fun c => x c⟩), fun x x' same =>
    congrArg (fun y => b (φ ⟨γ, y⟩)) (funext fun c => same c (by simpa using c.2))⟩) fun _ _ => rfl
  have onto : Function.Surjective f := fun t =>
    let g (k : Σ γ, {c // c ∉ q.win γ} → F2) : F2 := (t k.1).1 fun c => if h : c ∉ q.win k.1 then k.2 ⟨c, h⟩ else 0
    ⟨fun k => g (φ.symm k), funext fun γ => Subtype.ext <| funext fun x => (congrArg g (φ.symm_apply_apply _)).trans
      ((t γ).2 _ _ fun c hc => dite_eq_left (by simpa using hc))⟩
  rw [Quadratic.HoldsOn, ← law_comp (law_of_surjective f onto), ← law_comp_zeroOn] at h
  rw [Pseudorandom]
  convert h using 1
  · exact law_congr fun b => funext fun x => (Quadratic.value_apply q.word (fun γ => (f b γ : Table X)) x).symm
  · exact law_id.symm.trans (law_congr fun T => funext fun x => congrArg T (funext fun c => by simp [zeroOn]))

variable {α : Type} {e : α → Unif.Tree} {n : α → ℕ} {Pr Co : α → Type} [∀ a, Fintype (Pr a)] [∀ a, Fintype (Co a)]
  [∀ a, Coded (Pr a)] [∀ a, Coded (Co a)] {q : ∀ a, Quadratic (Fin (n a)) (Pr a) (Co a)}

/-- An entry of the generated table is an affine form plus one product of two affine forms for each type. So it has a
branching program of size linear in the number of types. -/
private theorem uProg_value {Y : α → Type} [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))]
    {word : ∀ a, Co a → Option (Pr a × Fin 2)} {t : ∀ a, Co a → Y a → F2} (hY : Listed e fun a => Idx (Y a))
    (hPr : Listed e Pr) (hword : PTime e word) (ht : UAffine (ext e Co) fun p => t p.1 p.2) :
    UProg e (fun a y => Quadratic.value (word a) (t a · y)) fun a => 1 + (Fintype.card (Pr a) * (1 + 1) + 1) + 1 := by
  classical
  have total {β : Type} {e' : β → Unif.Tree} {π : β → α} (hπ : PTree e' fun p => e (π p))
      {o : ∀ p, Option (Pr (π p) × Fin 2)} (ho : PTime e' o) :
      UProg e' (fun p y => Quadratic.total (word (π p)) (t (π p) · y) (o p)) fun _ => 1 := by
    have := hword.pull π hπ
    have := this.listed
    exact UAffine.uProg (.sum (hY.pull π hπ) (by ptime) (ht.pull _ (hπ.ext_map _)))
  exact (total (π := id) .self .none).add (.sum_univ hY hPr
    ((total ptree_ext (PTime.var.pair (.const 0)).some).mul (total ptree_ext (PTime.var.pair (.const 1)).some)))

/-- A form of Lemma 13.15(b). The programs for `G` are written from the roles and the windows alone. If there are at
most 2^i components and every window has more than `i` elements, then the seed is shorter than a table, and `G` is as
secure as the quadratic generator. -/
theorem exists_uStep_of_quadratic (hn : PTime e n) (points : PBound e fun a => 2 ^ n a) (hPr : Listed e Pr)
    (hCo : Listed e Co) (word : PTime (ext e Co) fun p => (q p.1).word p.2)
    (win : PTime (ext e Co) fun p => (q p.1).win p.2) :
    ∃ (N c : α → ℕ) (G : ∀ a, V (N a) → V (N a) × F2), UStep e G c ∧ ∀ a i d, Fintype.card (Co a) ≤ 2 ^ i → i < d →
      (∀ γ, d ≤ ((q a).win γ).card) → ∀ s ε, (q a).HoldsOn ∅ s ε → Pseudorandom s ε (G a) := by
  -- List and number the bits of the seed: a component with a setting of the coordinates outside its window.
  have coords : Listed e fun a => Fin (n a) := .fin hn
  have outside : Listed (ext e Co) fun p => {x // x ∉ (q p.1).win p.2} := by ptime
  have places : Listed e fun a => Σ γ, {x // x ∉ (q a).win γ} → F2 :=
    .sigma hCo (.tables outside ((points.pull _ ptree_ext).of_le fun _ =>
      Nat.pow_le_pow_right two_pos ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))))
  obtain ⟨N, φ, hN, hφ⟩ : ∃ (N : α → ℕ) (φ : ∀ a, (Σ γ, {x // x ∉ (q a).win γ} → F2) ≃ Fin (N a)),
      PTime e N ∧ PTime e fun a => ⇑(φ a) :=
    let ⟨φ, hφ, _⟩ := places.exists_equivFin
    ⟨_, φ, .fintypeCard places, hφ⟩
  have seeds : Listed (ext e fun a => V (n a)) fun p => Idx (V (N p.1)) := by ptime
  -- The seed bit that a component reads at a point.
  have place : PTime (ext (ext e fun a => V (n a)) fun p => Co p.1) fun p => φ p.1.1 ⟨p.2, fun x => p.1.2 x⟩ :=
    have rest : PTime (ext (ext e fun a => V (n a)) fun p => Co p.1)
        fun p (x : {x // x ∉ (q p.1.1).win p.2}) => p.1.2 x := .lam outside⟪fun p => ⟨p.1.1, p.2⟩⟫ (by ptime)
    .substAlong (f := fun a i => φ a i) hφ.unlam _ (ptree_ext.pull _ ptree_ext) (PTree.node PTime.var rest)
  -- The whole table `T` has a small program for each entry, and is pseudorandom.
  obtain ⟨T, value, safe⟩ : ∃ T : ∀ a, V (N a) → V (n a) → F2, UProg (ext e fun a => V (n a)) (fun p => (T p.1 · p.2))
      (fun p => 1 + (Fintype.card (Pr p.1) * (1 + 1) + 1) + 1) ∧
      ∀ a s ε, (q a).HoldsOn ∅ s ε → Pseudorandom s ε (T a) :=
    ⟨_, uProg_value (t := fun p γ b => b (φ p.1 ⟨γ, fun x => p.2 x⟩)) seeds (hPr.pull _ ptree_ext)
      ((PTime.lam (f := fun a => (q a).word) hCo word).pull _ ptree_ext)
      ((UProj.app _ _ UProj.id place).uAffine (seeds.pull _ ptree_ext)),
      fun a _ _ holds => holds.pseudorandom (φ a)⟩
  -- Output its first N + 1 entries.
  refine ⟨N, _, fun a b => (fun i => T a b (bin (n a) i), T a b (bin (n a) (N a))),
    ⟨hN, ?_, .prodMk (.pi (uProgs_F2.2 value⟪fun p => ⟨p.1, bin (n p.1) p.2⟩⟫))
      (uProgs_F2.2 value⟪fun a => ⟨a, bin (n a) (N a)⟩⟫)⟩, fun a i d few lt large s ε holds => ?_⟩
  · have := PTime.fintypeCard hPr
    ptime
  -- The table has that many entries, because the components are few and their windows large.
  refine pseudorandom_firstPoints (safe a s ε holds) (Nat.lt_of_mul_lt_mul_right (a := 2 ^ d)
    ((places_mul_le (φ a) few large).trans_lt ?_))
  rw [Fintype.card_fin, ← pow_add]
  exact Nat.pow_lt_pow_right one_lt_two (by omega)

end Pke.IndependentFactors

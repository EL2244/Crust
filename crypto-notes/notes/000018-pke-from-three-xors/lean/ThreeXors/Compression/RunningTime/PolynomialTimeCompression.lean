import ThreeXors.Compression.Decoding.ShortEncodingsFromTables
import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import Foundations.PolyTime.Machine.Circuit
import Foundations.PolyTime.Search.Solve

/-! # A computable compression scheme

The second half of Theorem 13.8(c). If the encodings are computable as full tables, then the compression scheme is
computable from the input and the list of points (`UTables.exists_uTexts`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {n₁ n₂ d σ M q : α → ℕ} {Ω K K' A R : α → Type} [∀ a, Bits (Ω a)]
  [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))]
  [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))] [∀ a, Bits (A a)] [∀ a, Coded (A a)]
  [∀ a, Coded (Idx (A a))] [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))]
  {X : ∀ a, SeededTables (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (d a)}

/-- The linear systems of the decoder are solved in polynomial time, by Gaussian elimination. -/
theorem exists_solves_ptime (hd : PTime e d) : ∃ solve : ∀ a, (Fin (M a) → V (d a)) → V (d a) → V (M a),
    (∀ a, Solves (solve a)) ∧
      PTime (ext e fun a => (Fin (M a) → V (d a)) × V (d a)) fun p => solve p.1 p.2.1 p.2.2 := by
  obtain ⟨S, hS, solves⟩ := (PTime.var (e := e) (ι := fun a => Fin (M a) → V (d a))).exists_solver (by ptime)
  refine ⟨fun a v b j => ∑ k, b k * S ⟨a, v⟩ k j, fun a v => solves ⟨a, v⟩, ?_⟩
  have matrix : PTime (ext e fun a => (Fin (M a) → V (d a)) × V (d a)) fun p => S ⟨p.1, p.2.1⟩ :=
    hS⟪fun p => ⟨p.1, p.2.1⟩⟫
  have list := (PTime.var (e := e) (ι := fun a => (Fin (M a) → V (d a)) × V (d a))).fst.listed
  ptime

theorem UStep.pull {α' : Type} {e' : α' → Unif.Tree} {n c : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2} (h : UStep e G c)
    (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UStep e' (fun a => G (φ a)) fun a => c (φ a) :=
  ⟨h.seed.pull φ hφ, h.size.pull φ hφ, h.progs.pull φ hφ⟩

theorem UTables.pull {α' : Type} {e' : α' → Unif.Tree} (h : UTables e X σ) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : UTables e' (fun a => X (φ a)) fun a => σ (φ a) :=
  let ⟨hΩ, hK, hK', hA, hR⟩ := h.spaces
  ⟨h.rows.pull φ hφ, h.cols.pull φ hφ, h.dim.pull φ hφ, h.points.pull φ hφ,
    ⟨hΩ.pull φ hφ, hK.pull φ hφ, hK'.pull φ hφ, hA.pull φ hφ, hR.pull φ hφ⟩, h.coin.pull _ (hφ.ext_map _),
    h.columns.pull _ (hφ.ext_map _), h.ind.pull _ (hφ.ext_map _), h.span.pull _ (hφ.ext_map _),
    h.aux.pull _ (hφ.ext_map _), h.table.pull _ (hφ.ext_map _)⟩

theorem UTables.listed_rows (h : UTables e X σ) : Listed e fun a => V (n₁ a) :=
  .words h.rows (h.points.of_le fun _ => Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))

theorem UTables.listed_cols (h : UTables e X σ) : Listed e fun a => V (n₂ a) :=
  .words h.cols (h.points.of_le fun _ => Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))

/-- The vectors of all the points are computed from the seed. -/
theorem UTables.vector (h : UTables e X σ) : PTime (ext e K) fun p => (X p.1).vector p.2 := by
  have := h.listed_rows
  have := h.listed_cols
  have := h.ind
  have := h.span
  unfold SeededTables.vector
  ptime

/-- The compression scheme with `q` encodings and a list of `M` points is computable from the input and the list. Its
circuit for `make` has about qMσ gates. -/
theorem UTables.exists_uTexts (h : UTables e X σ) (hM : PTime e M) (hq : PTime e q) :
    ∃ solve : ∀ a, (Fin (M a) → V (d a)) → V (d a) → V (M a), (∀ a, Solves (solve a)) ∧
      UTexts (ext e fun a => Fin (M a) → V (n₁ a) × V (n₂ a)) (fun p => (X p.1).texts p.2 (solve p.1) (q p.1))
        fun p => q p.1 * (M p.1 * (σ p.1 + 2) + len (R p.1)) + len (Cellwise (V (n₁ p.1)) (V (n₂ p.1)) (Ω p.1)) := by
  obtain ⟨solve, solves, solver⟩ := exists_solves_ptime (M := M) h.dim
  obtain ⟨hΩ, hK, hK', hA, hR⟩ := h.spaces
  have list := PSpace.cube hM
  have dim := h.dim
  have ind := h.ind
  have aux := h.aux
  have vector := h.vector
  -- The coefficients of a point are computed from the seed and the list.
  have coef : PTime (ext (ext e fun a => Fin (M a) → V (n₁ a) × V (n₂ a)) fun p => K p.1 × V (n₁ p.1) × V (n₂ p.1))
      fun p => solve p.1.1 (fun j => (X p.1.1).vector p.2.1 (p.1.2 j)) ((X p.1.1).vector p.2.1 p.2.2) :=
    solver⟪fun p => ⟨p.1.1, fun j => (X p.1.1).vector p.2.1 (p.1.2 j), (X p.1.1).vector p.2.1 p.2.2⟩⟫
  -- Then the precomputation, the test for good points and the decoder take polynomial time.
  refine ⟨solve, solves, h.rows.weaken, h.cols.weaken, h.points.pull _ ptree_ext,
    ⟨hΩ.pull _ ptree_ext, hK.pull _ ptree_ext, hK'.pull _ ptree_ext, (hA.prod list).pull _ ptree_ext,
      (PSpace.arrow (.fin hq) hR).pull _ ptree_ext, (PSpace.arrow (.fin hq) list).pull _ ptree_ext⟩,
    h.coin⟪fun p => ⟨p.1.1, p.2⟩⟫, h.columns⟪fun p => ⟨p.1.1, p.2⟩⟫, ?_, ?_, ?_, ?_, fun p => ?_⟩
  · unfold SeededTables.texts
    ptime
  · unfold SeededTables.texts
    ptime
  · unfold SeededTables.texts majority
    ptime
  -- The circuit for a compressed encoding has a copy of the circuit for one entry, for each encoding and each point of
  -- the list.
  · refine .mono (s := fun p => Fintype.card (Fin (q p.1)) * (Fintype.card (Fin (M p.1)) * (0 + σ p.1 + 1)))
      (.pi_const (by ptime) (.pi_const (by ptime) (.mul (UProj.uCirc (by ptime)) ?_))) fun p => ?_
    · let P := Σ p : Σ p : Σ a, Fin (M a) → V (n₁ a) × V (n₂ a), Fin (q p.1), Fin (M p.1.1)
      exact (h.table.pull (fun p : P => ⟨p.1.1.1, p.1.1.2 p.2⟩) (by ptree)).comp_proj
        (f := fun (p : P) (x : ((_ × _) × _) × (_ → _)) => ((x.1.1.1, x.1.2), x.2 p.1.2)) (by ptime)
    · simp only [Fintype.card_fin]
      exact le_add_right (Nat.mul_le_mul_left _ (le_add_right (Nat.mul_le_mul_left _ (by omega))))
  -- The lengths.
  · rw [len_fun (α := R _), len_fun (α := V _), Fintype.card_fin, add_assoc, ← mul_add, add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by simp [mul_add]; omega)) _

/-- For computable encodings, the work on the seeds has circuits of polynomial size. -/
theorem UTables.exists_sized (h : UTables e X σ) : ∃ Z, PBound e Z ∧
    ∀ a, (X a).Sized (Z a) (σ a) (len (Cellwise (V (n₁ a)) (V (n₂ a)) (Ω a)) + len (R a) + d a) := by
  obtain ⟨hΩ, hK, hK', hA, hR⟩ := h.spaces
  have points := h.listed_rows.prod h.listed_cols
  have row := PSpace.arrow h.listed_cols (.const F2)
  obtain ⟨s₁, h₁, aux⟩ := PTime.hasCirc (f := fun a => (X a).aux) h.aux (hK.prod hK') hA
  obtain ⟨s₂, h₂, columns⟩ := PTime.hasCirc (f := fun a => (X a).columns) h.columns hK' row
  obtain ⟨s₃, h₃, coin⟩ := PTime.hasCirc (f := fun a p => (X a).coin p.1 p.2) h.coin (hK'.prod hΩ) row
  obtain ⟨s₄, h₄, ind⟩ := PTime.hasCirc (f := fun a => (X a).ind) h.ind hK (.arrow points (.const F2))
  obtain ⟨s₅, h₅, span⟩ := PTime.hasCirc (f := fun a => (X a).span) h.span hK (.arrow points (.cube h.dim))
  have seeds := ((PTime.len hK.idx).pbound.add (PTime.len hK'.idx).pbound).add (PTime.len hA.idx).pbound
  exact ⟨_, ((((h₁.add h₂).add h₃).add h₄).add h₅).add seeds, fun a => ⟨(aux a).mono (by omega),
    (columns a).mono (by omega), fun o => ((coin a).comp_proj (f := fun k => (k, o)) (by fun_prop)).mono (by omega),
    (ind a).mono (by omega), (span a).mono (by omega), Nat.le_add_left .., fun x => h.table.hasCirc ⟨a, x⟩, le_rfl⟩⟩

end Pke.IndependentFactors

import NoAdvice.PublicKeys.Notions
import NoAdvice.Method.Private
import NoAdvice.Tools.Notions
import ThreeXors.IndependentFactors.RunningTime.OneBitStretchAtCut

/-! # One bit of stretch from the quadratic generator

The quadratic generator makes a whole table from thin ones. If they have N bits in all, then the first N + 1 entries of
the table are a generator whose bits have small branching programs. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Finset Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif
reuse Pke.IndependentFactors in ThreeXors.IndependentFactors.RunningTime.OneBitStretchGenerator : uProg_value

/-- Uniform thin tables are given by their entries. -/
theorem law_entries {X Pr Co : Type} [Fintype X] [DecidableEq X] [Fintype Pr] [Fintype Co] {q : Quadratic X Pr Co}
    {N : ℕ} (φ : (Σ γ, {c // c ∉ q.win γ} → F2) ≃ Fin N) :
    (law fun (b : V N) (x : X → F2) => Quadratic.value q.word fun γ => b (φ ⟨γ, fun c => x c⟩)) =
      law fun t : ∀ γ, Bl (∅ ∪ q.win γ) => Quadratic.value q.word fun γ => (t γ : Table X) := by
  let f : V N →+ ∀ γ, Bl (∅ ∪ q.win γ) := .mk' (fun b γ => ⟨fun x => b (φ ⟨γ, fun c => x c⟩), fun x x' same =>
    congrArg (fun y => b (φ ⟨γ, y⟩)) (funext fun c => same c (by simpa using c.2))⟩) fun _ _ => rfl
  have onto : Function.Surjective f := fun t =>
    let g (k : Σ γ, {c // c ∉ q.win γ} → F2) : F2 := (t k.1).1 fun c => if h : c ∉ q.win k.1 then k.2 ⟨c, h⟩ else 0
    ⟨fun k => g (φ.symm k), funext fun γ => Subtype.ext <| funext fun x => (congrArg g (φ.symm_apply_apply _)).trans
      ((t γ).2 _ _ fun c hc => dite_eq_left (by simpa using hc))⟩
  rw [← law_comp (law_of_surjective f onto)]
  exact law_congr fun b => funext fun x => (Quadratic.value_apply q.word (fun γ => (f b γ : Table X)) x).symm

/-- The first N + 1 entries of a table. -/
def firstEntries {n : ℕ} (N : ℕ) (t : V n → F2) : V N × F2 := (fun i => t (bin n i), t (bin n N))

theorem law_firstEntries {n N : ℕ} (short : N < 2 ^ n) : law (firstEntries (n := n) N) = unif _ :=
  (law_comp (law_restrict (e := fun i : Fin (N + 1) => bin n i) fun i j eq =>
    Fin.ext (bin_injOn (i.2.trans_le short) (j.2.trans_le short) eq)) _).trans
    (law_bijective ((Fin.snocEquiv fun _ => F2).symm.trans (Equiv.prodComm ..)).bijective)

variable {α : Type} {e : α → Unif.Tree} {n : α → ℕ} {Pr Co : α → Type} [∀ a, Fintype (Pr a)] [∀ a, Fintype (Co a)]
  [∀ a, Coded (Pr a)] [∀ a, Coded (Co a)] {q : ∀ a, Quadratic (Fin (n a)) (Pr a) (Co a)}

/-- A computed quadratic generator gives a computed map with one bit of stretch. It is pseudorandom wherever the
quadratic generator is secure and its windows are large, so that the thin tables have fewer bits than the whole one. -/
theorem exists_step_of_quadratic (hn : PTime e n) (points : PBound e fun a => 2 ^ n a) (hPr : Listed e Pr)
    (hCo : Listed e Co) (word : PTime (ext e Co) fun p => (q p.1).word p.2)
    (win : PTime (ext e Co) fun p => (q p.1).win p.2) :
    ∃ (N c : α → ℕ) (G : ∀ a, V (N a) → V (N a) × F2), UStep e G c ∧
      ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (∀ x, ∃ i d, Fintype.card (Co (ψ x)) ≤ 2 ^ i ∧ i < d ∧ ∀ γ, d ≤ ((q (ψ x)).win γ).card) →
        SecureQuadratic e' (fun x => q (ψ x)) (fun _ => ∅) → LooksUniform e' fun x => G (ψ x) := by
  -- Number the entries of the thin tables.
  have coords : Listed e fun a => Fin (n a) := .fin hn
  have outside : Listed (ext e Co) fun p => {x // x ∉ (q p.1).win p.2} := by ptime
  have places : Listed e fun a => Σ γ, {x // x ∉ (q a).win γ} → F2 :=
    .sigma hCo (.tables outside ((points.pull _ ptree_ext).of_le fun _ =>
      Nat.pow_le_pow_right two_pos ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))))
  obtain ⟨N, φ, hN, hφ⟩ : ∃ (N : α → ℕ) (φ : ∀ a, (Σ γ, {x // x ∉ (q a).win γ} → F2) ≃ Fin (N a)),
      PTime e N ∧ PTime e fun a => ⇑(φ a) :=
    let ⟨φ, hφ, _⟩ := places.exists_equivFin
    ⟨_, φ, .fintypeCard places, hφ⟩
  -- Every entry of the whole table T has a small branching program.
  have seeds : Listed (ext e fun a => V (n a)) fun p => Idx (V (N p.1)) := by ptime
  have place : PTime (ext (ext e fun a => V (n a)) fun p => Co p.1) fun p => φ p.1.1 ⟨p.2, fun x => p.1.2 x⟩ :=
    have rest : PTime (ext (ext e fun a => V (n a)) fun p => Co p.1)
        fun p (x : {x // x ∉ (q p.1.1).win p.2}) => p.1.2 x := .lam outside⟪fun p => ⟨p.1.1, p.2⟩⟫ (by ptime)
    .substAlong (f := fun a i => φ a i) hφ.unlam _ (ptree_ext.pull _ ptree_ext) (PTree.node PTime.var rest)
  obtain ⟨T, value, same_law⟩ : ∃ T : ∀ a, V (N a) → V (n a) → F2,
      UProg (ext e fun a => V (n a)) (fun p => (T p.1 · p.2)) (fun p => 1 + (Fintype.card (Pr p.1) * (1 + 1) + 1) + 1) ∧
      ∀ a, law (T a) = law fun t : ∀ γ, Bl (∅ ∪ (q a).win γ) => Quadratic.value (q a).word fun γ => (t γ).1 :=
    ⟨_, uProg_value (t := fun p γ b => b (φ p.1 ⟨γ, fun x => p.2 x⟩)) seeds (hPr.pull _ ptree_ext)
      ((PTime.lam (f := fun a => (q a).word) hCo word).pull _ ptree_ext)
      ((UProj.app _ _ UProj.id place).uAffine (seeds.pull _ ptree_ext)),
      fun a => law_entries (φ a)⟩
  refine ⟨N, _, fun a b => firstEntries (N a) (T a b),
    ⟨hN, ?_, .prodMk (.pi (uProgs_F2.2 value⟪fun p => ⟨p.1, bin (n p.1) p.2⟩⟫))
      (uProgs_F2.2 value⟪fun a => ⟨a, bin (n a) (N a)⟩⟫)⟩, fun γ _ e' ψ hψ large holds => ?_⟩
  · have := PTime.fintypeCard hPr
    ptime
  -- The table looks uniform, and it has more than N entries.
  have table : LooksUniform e' fun x => T (ψ x) := Secure.congr holds (fun _ => same_law _) fun _ =>
    (law_bijective ⟨Subtype.val_injective, fun t => ⟨⟨t, by simp⟩, rfl⟩⟩).symm
  have short (x) : N (ψ x) < 2 ^ n (ψ x) := by
    obtain ⟨i, d, few, lt, large⟩ := large x
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ d) ((places_mul_le (φ _) few large).trans_lt ?_)
    rw [Fintype.card_fin, ← pow_add]
    exact Nat.pow_lt_pow_right one_lt_two (by omega)
  have time : PTime (ext e fun a => V (n a) → F2) fun p => firstEntries (N p.1) p.2 := by
    unfold firstEntries
    ptime
  exact Generator.image table (fun x => firstEntries (N (ψ x))) (fun x => law_firstEntries (short x))
    (ptime_along time ψ hψ)

/-- The same for the quadratic generator at a cut. Its windows are large because they contain short terms, and in the
set system every short term has many coordinates. -/
theorem exists_step_of_cutLaw {α : Type} {e : α → Unif.Tree} {n : α → ℕ} {Nd Src Ty Cmp : α → Type} {C : α → Codes}
    [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (Src a)] [∀ a, Coded (Ty a)]
    [∀ a, Coded (Cmp a)] [∀ a, Fintype (Ty a)] [∀ a, Fintype (Cmp a)] {σ : ∀ a, System (Nd a) (C a) (Fin (n a))}
    {L : ∀ a, CutLaw (σ a) (Src a) (Ty a) (Cmp a)} {so : ∀ a, Src a} {name : ∀ a, (C a).Area → (C a).Chunk}
    (h : UCutWindows e L) (hn : PTime e n) (points : PBound e fun a => 2 ^ n a) (hso : PTime e so)
    (hname : PTime e name) : ∃ (N c : α → ℕ) (G : ∀ a, V (N a) → V (N a) × F2), UStep e G c ∧
      ∀ ⦃γ : Type⦄ [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (∀ x, ∃ ka i d, (Fintype.card (Ty (ψ x)) * 2 + 1) * Fintype.card (Cmp (ψ x)) ≤ 2 ^ i ∧ i < d ∧
          (L (ψ x)).size ≤ ka ∧ (σ (ψ x)).Meets ka d) →
        (SecureLaw e' fun x => L (ψ x)) → LooksUniform e' fun x => G (ψ x) := by
  obtain ⟨N, c, G, step, safe⟩ := exists_step_of_quadratic (q := fun a => (L a).law (so a) (name a) ∅) hn points h.ty
    ((h.ty.prod (.const _)).option.prod h.cmp) PTime.var.fst
    ((h.pull _ ptree_ext).win_of hso.weaken hname.weaken .empty .var)
  refine ⟨N, c, G, step, fun γ _ e' ψ hψ large holds => safe ψ hψ (fun x => ?_) ?_⟩
  · obtain ⟨ka, i, d, few, lt, short, meets⟩ := large x
    refine ⟨i, d, by simpa using few, lt, fun γ => ?_⟩
    obtain ⟨t, ht, sub⟩ := (L (ψ x)).short (so (ψ x)) (name (ψ x)) ∅ γ
    exact (meets .all t (ht.card_le.trans short) ht.noClash).trans (card_le_card sub)
  · have request : PTime e fun a => (so a, name a, (∅ : Finset (Fin (n a)))) := hso.pair (hname.pair .empty)
    unfold SecureLaw at holds
    exact Secure.pull (e' := e') holds (fun x => ⟨x, so (ψ x), name (ψ x), ∅⟩) (request.pull ψ hψ).ptree_ext

end NoAdvice

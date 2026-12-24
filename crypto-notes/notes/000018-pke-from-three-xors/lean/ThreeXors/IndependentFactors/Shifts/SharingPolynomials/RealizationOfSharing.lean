import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.MonomialsOfSharing
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.RealizingMasksAlongLevels
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SharingHidesFactors
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.WindowsContainShortTerms
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.WindowsKeepCommonSet

/-! # Sharing products of polynomials

Theorem 23.35. Pads and secure row schemes realize the symbolic sharing (`Stair.holds_share`). Its windows are large
(`covered_share`) and keep the carriers of the origins (`carried_share`), and its classes and sides do not depend on
windows or names. -/

open scoped Classical

section
noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

variable {X Cl : Type} [Fintype X] [DecidableEq X]

/-- A realization of the sharing, for abstract row schemes and split masks. Each origin loses the advantage of one row
for each left component, and that of one split mask for each task. -/
theorem Top.holds_share {T : PadTree X} {O I I' Name Col Mask Sy J Cp Kd : Type} [Fintype O] [Fintype I] [Fintype I']
    [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Sy] [Fintype J] [Fintype Kd] {a : Top T O I I' Name Col Mask}
    {D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp} {κ : DrawRole → Cl} {A : Set Cl}
    (kind : Name ⊕ Col × T.Node → Kd) {idx idx' size s : ℕ} {ε η δ : ℝ} (good : a.Good) (fit : a.Fit D A)
    (inj : Function.Injective κ) (rows : ∀ o i, (a.G o i).Holds idx s η)
    (pad : T.Holds idx' size s ε) (h : ∀ o c, (D o c).Holds s δ) :
    (a.share D κ A kind).Holds s (Fintype.card O * (Fintype.card I * (η + Fintype.card Col * ε) +
      Fintype.card (TopTask I I' Name Col T.Node) * δ)) := by
  -- Lemma 20.16 for each left component, with a single row
  have one (o i) : (a.G o i).own = fun y => (a.G o i).own y ∪ (a.G o i).base :=
    funext fun y => (Finset.union_eq_left.2 (good.base_own o i y)).symm
  choose f hf using fun o i => (rows o i).keyed pad (a.S o i) (I := Unit) (by simpa using Nat.one_le_two_pow)
    (fun _ => subset_rfl) (fun _ => good.base_common o i) (R := fun _ => (a.G o i).own) fun _ => congrFun (one o i)
  -- with the realizations of the split masks this gives the polynomials, whose properties were proved for any values of
  -- the symbols
  let P : a.Parts D s δ := ⟨f, fun o c => (h o c).some⟩
  refine ⟨{ K := P.Key, pad _ k := Parts.pad k MvPolynomial.X, mul _ k := Parts.mul k MvPolynomial.X kind
            mask _ k := Parts.masks k MvPolynomial.X kind, cof _ k := Parts.cof k kind
            fst _ k := Parts.fst k MvPolynomial.X, snd _ k := Parts.snd k
            snd_mem o k j := (P.M o j.1).snd_mem _ _, pad_mem hv k := ?_, mul_mem hv k l := ?_, mask_mem hv k l := ?_
            fst_mem hv k j := ?_, rest_mem hv _ _ _ _ _ _ hx hy k o := ?_, hides t := ?_ }⟩ <;>
    simp only [Symbols.value_eq_aeval, Parts.map_pad, Parts.map_mul, Parts.map_masks, Parts.map_fst, aeval_X]
  exacts [Parts.pad_mem k hv good inj, Parts.mul_mem k hv good l, Parts.masks_mem k hv fit l, Parts.fst_mem k hv fit j,
    Parts.rest_mem good fit inj hv hx hy k o, Parts.hides (P := P) kind fit hf t]

end Pke.IndependentFactors
end
end

noncomputable section

namespace Pke.IndependentFactors.Stair

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Stair σ)
  {Cl : Type} (κ : ℕ × DrawRole → Cl) (n : ℕ) {O I I' : Type} (α : O → I → Finset X) (β : O → I' → Finset X)
  (nt : O × F.TopProd I → C.Area → C.Chunk) (nm : O × F.Out n I I' → C.Area → C.Chunk)

/-- The sharing uses only classes of the heights up to `n + 1`. -/
theorem share_cls : (F.share κ n α β nt nm).cls ⊆ κ '' {i | i.1 ≤ n + 1} := union_range_subset κ n

/-- Theorem 23.35(a): the class of a symbol does not depend on its origin, the windows or the names. -/
theorem share_cl (o : O) (ν : F.OriginSymbol n I I') :
    ((F.share κ n α β nt nm).sym o).cl ν = κ (F.originSymbolRole n ν) := by
  rcases ν with ⟨_, _ | _ | _⟩ | ν
  exacts [rfl, rfl, rfl, F.draw_cl κ n _ _ _ ν.2]

/-- Theorem 23.35(a): the side of a share does not depend on its origin, the windows or the names. -/
theorem share_side (o : O) : (F.share κ n α β nt nm).side o = F.outSide n :=
  funext fun j => congrArg (· + j.1.2.2) (congrFun (F.draw_side κ n _ _ _) j.2)

/-- The inclusions for the carrier in Theorem 23.35(b) and (Remainder form). -/
theorem carried_share {Y : O → Finset X} (hα : ∀ o i, Y o ⊆ α o i) (hβ : ∀ o j, Y o ⊆ β o j) :
    (F.share κ n α β nt nm).Carried Y :=
  F.carried κ n α β nt nm hα hβ

/-- The claims on large and base-large windows in Theorem 23.35(b), (c) and (Remainder form), for injective names. -/
theorem covered_share (top : F.Λ.B = n + 1) (distinct : F.Distinct (n + 1)) (cells : Set.InjOn F.cell {k | k ≤ n})
    (ht : Function.Injective nt) (hm : Function.Injective nm) :
    (F.share κ n α β nt nm).Covered (F.outKind n) (Inside σ (F.Own n) 20) (Inside σ (· = F.step 0) 9 univ) :=
  F.covered n κ α β nt nm top distinct cells ht hm

/-- **Theorem 23.35(d),** with `M ^ (n + 2)` in place of M₁, where `M` bounds the index sets of a step and of an origin.
The hypotheses `pad`, `law`, `lawTop` and `few` are the paper's (Rows). -/
theorem holds_share [Fintype O] [Fintype I] [Fintype I'] (hκ : Set.InjOn κ {i | i.1 ≤ n + 1}) {idx idx' size s M : ℕ}
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (pad : F.full.Holds idx' size s ε)
    (law : ∀ b < n, ∀ D Sg S, Disjoint D Sg → (rows (F.cut b) F.V F.Jx D Sg S).Holds idx s η)
    (lawTop : ∀ D Sg S, Disjoint D Sg → (rows F.full F.V F.Jx D Sg S).Holds idx s η)
    (few : ∀ b < n, Fintype.card (F.Row b) + Fintype.card (F.Col b) + 1 ≤ 2 ^ idx)
    (child : ∀ b < n, Fintype.card (F.Child b) + Fintype.card (F.Col b) + 1 ≤ M)
    (task : Fintype.card I + Fintype.card (F.Task I I') + Fintype.card F.TopCol + 1 ≤ M) :
    (F.share κ n α β nt nm).Holds s (Fintype.card O * M ^ (n + 2) * (η + ε)) := by
  -- the schemes of the left components are secure, and Proposition 23.31 realizes the split masks
  have rows (o i) : ((F.top n α β nt).G o i).Holds idx s η := by
    rw [top_G]
    exact lawTop _ _ _ disjoint_sdiff
  refine (Top.holds_share kind (F.good_top n α β nt) (F.fit_top κ n α β nt fun o c j => nm (o, c, j))
    (injective_level hκ) rows pad fun o c => F.holds_draw κ n _ _ _
      (hκ.mono fun _ h => Nat.le_succ_of_le h) hε hη pad law few child).mono le_rfl ?_
  -- an origin has at most `M` rows and tasks, and each loses at most `M ^ (n + 1) * (η + ε)`
  have hI : (Fintype.card I + Fintype.card (F.Task I I') : ℝ) ≤ M := by exact_mod_cast (by omega)
  have hC : (Fintype.card F.TopCol + 1 : ℝ) ≤ M := by exact_mod_cast (by omega)
  have one : (1 : ℝ) ≤ M := le_trans (le_add_of_nonneg_left (by positivity)) hC
  have row : η + Fintype.card F.TopCol * ε ≤ M ^ (n + 1) * (η + ε) :=
    calc _ ≤ (Fintype.card F.TopCol + 1) * (η + ε) := by
          have : (0 : ℝ) ≤ Fintype.card F.TopCol * η := by positivity
          linarith
      _ ≤ M ^ (n + 1) * (η + ε) := by gcongr; exact hC.trans (le_self_pow₀ one n.succ_ne_zero)
  rw [mul_assoc]
  gcongr _ * ?_
  calc _ ≤ Fintype.card I * (M ^ (n + 1) * (η + ε)) + Fintype.card (F.Task I I') * (M ^ (n + 1) * (η + ε)) := by
        gcongr; exact n.le_succ
    _ = (Fintype.card I + Fintype.card (F.Task I I')) * (M ^ (n + 1) * (η + ε)) := by ring
    _ ≤ M * (M ^ (n + 1) * (η + ε)) := by gcongr
    _ = _ := by ring

end Pke.IndependentFactors.Stair

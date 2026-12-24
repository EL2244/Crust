import Mathlib
import ThreeXors.IndependentFactors.Shifts.Reduction.FinitenessOfIndexSets
import ThreeXors.IndependentFactors.Shifts.Reduction.RenamingsAndTargets
import ThreeXors.IndependentFactors.Shifts.Reduction.SelectorsAndEdges

/-! # The forest and the normal form of a batch

The valid roots form the forest of Definition 26.23 (`Ledger.F`), and every known table of the first component is the
value of a polynomial in its vertices. The valid wires form a wire system (`Engine.wires`).

The first step of a pass gathers all unknown terms of a batch into one product for each bin and type (Construction
26.31). It uses a renaming for each open vertex (`Engine.ren`) and a normal form (`Engine.norm`), whose conditions are
checked here as in Lemma 26.32. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Ledger
variable (S : Ledger)

/-- The valid roots. -/
abbrev Rt : Type := {r // S.IsRoot r}

/-- The valid batches. -/
abbrev Us : Type := {u // S.IsUse u}

/-- The valid wires. -/
abbrev Wr : Type := {g // S.IsWire g}

/-- The valid leaves. -/
abbrev Lf : Type := {l // S.IsLeaf l}

/-- The valid terminals. -/
abbrev Fn : Type := {φ // S.IsFinal φ}

/-- The valid unknown terms. -/
abbrev Db : Type := {d // S.IsDebt d}

/-- The pairs of a leaf and an assignment to the support of its junta. There is one ciphertext for each. -/
abbrev Tri : Type := {q : Leaf S.toSetting × (Fin S.t → F2) // S.IsLeaf q.1 ∧ q.1.sel.Cube q.2}

/-- The unknown terms of a batch. -/
abbrev Dbt (u : S.Us) : Type := {d // S.IsDebt d ∧ d.1.use = u.1}

/-- The bins of a batch. -/
abbrev Tgs (u : S.Us) : Type := {y // S.IsTg u.1 y}

/-- The indices of the open vertices in the unknown terms of a batch. -/
abbrev Pos (u : S.Us) : Type := Fin u.1.kind.TN.length

/-- The subjects of a renaming: the vertices that occur as open vertex number `j` in some unknown term of the batch. -/
abbrev Cells (u : S.Us) (j : S.Pos u) : Type := {ν // ∃ d : S.Dbt u, d.1.2[j.1]? = some ν}

/-- The key cores for side `a` of a noise product. -/
abbrev Cores (π : Plane S.p) (a : Bool) : Type := {K // S.IsKey π a K}

instance : Finite S.Tri :=
  .of_injective (β := S.Lf × _) (fun q => (⟨_, q.2.1⟩, q.1.2)) fun _ _ e =>
    Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2) e))
instance (u : S.Us) : Finite (S.Dbt u) :=
  .of_injective (β := S.Db) (fun d => ⟨_, d.2.1⟩) fun _ _ e => Subtype.ext (congrArg (·.1) e)
instance (u : S.Us) (j) : Finite (S.Cells u j) :=
  ((Set.finite_range fun d : S.Dbt u => d.1.2[j.1]?).preimage (Option.some_injective _).injOn).to_subtype

noncomputable instance : Fintype S.Rt := .ofFinite _
noncomputable instance : Fintype S.Us := .ofFinite _
noncomputable instance : Fintype S.Wr := .ofFinite _
noncomputable instance : Fintype S.Lf := .ofFinite _
noncomputable instance : Fintype S.Fn := .ofFinite _
noncomputable instance : Fintype S.Db := .ofFinite _
noncomputable instance : Fintype S.Tri := .ofFinite _
noncomputable instance (u : S.Us) : Fintype (S.Dbt u) := .ofFinite _
noncomputable instance (u : S.Us) : Fintype (S.Tgs u) := .ofFinite _
noncomputable instance (u : S.Us) (j) : Fintype (S.Cells u j) := .ofFinite _
noncomputable instance (π a) : Fintype (S.Cores π a) := .ofFinite _
noncomputable instance : Fintype (Edge S.toSetting) := .ofFinite _
noncomputable instance (s) : Fintype {o // S.A.IsIdx s o} := .ofFinite _
noncomputable instance : Fintype S.Short := .ofFinite _

/-- The forest of the valid roots (Definition 26.23). -/
noncomputable def F : Forest S.law S.Rt (RC S.R) :=
  ⟨fun r => r.1.cls, fun r => S.rootWin r.1, fun r => S.rootCut r.1, fun ν => S.nm.node (ν.1.1, ν.2), S.src, S.code⟩

/-- Polynomials in the vertices of the forest, with tables as coefficients. -/
abbrev P : Type := Poly S.X S.F.Node

/-- A vertex of the forest, without the proof that its root is valid. -/
def raw (ν : S.F.Node) : Node S.toSetting := (ν.1.1, ν.2)

theorem win_raw (ν : S.F.Node) : S.F.win ν = S.win (S.raw ν) := rfl

theorem cl_raw (ν : S.F.Node) : S.F.cl ν = (S.raw ν).cl := rfl

/-- A vertex expanded in its descendants `d` steps down, or 0 if its root is not valid. -/
noncomputable def ex (ν : Node S.toSetting) (d : ℕ) : S.P :=
  if h : S.IsRoot ν.1 then S.F.expand (⟨ν.1, h⟩, ν.2) d else 0

/-- The variable of a vertex, or 0 if its root is not valid. -/
noncomputable def sym (ν : Node S.toSetting) : S.P := if h : S.IsRoot ν.1 then X (⟨ν.1, h⟩, ν.2) else 0

/-- A key for every root, which generates the tables of its tree. -/
abbrev FKey : Type := ∀ r, S.F.Key S.depth r

/-- The table that a polynomial becomes under the keys `k`. -/
noncomputable def ev (k : S.FKey) : S.P →+* S.Tb := eval (S.F.value k)

/-- The setting is well colored, and its numbers and its naming meet their conditions. -/
structure Good : Prop where
  painted : S.Painted
  graded : S.Graded
  named : S.Named

end Ledger

/-- A setting with a naming that meets all the conditions (`Ledger.Good`). The gadgets of the first component are built
from it. -/
structure Engine : Type 1 extends Ledger where
  good : toLedger.Good

namespace Engine
variable (S : Engine)

theorem isWire_kid {g g' : Wire S.toSetting} {e z} (h : S.IsWire g) (e' : g.kid e z = some g') : S.IsWire g' :=
  h.kid e'

/-- A tail among the valid wires is a tail of the underlying wire. -/
theorem tail_val_eq {g g' : S.Wr} {e z}
    (h : ((g.1.kid e z).pmap (fun g' h => ⟨g', S.isWire_kid g.2 h⟩) fun _ h => h) = some g') :
    g.1.kid e z = some g'.1 := by
  obtain ⟨_, hk, -, rfl⟩ := Option.pmap_eq_some_iff.1 h
  exact hk

/-- The wire system of the valid wires (Lemma 26.27). The circuits `Γ` decide only which hidden bits are read on level
0. -/
@[reducible] noncomputable def wires (Γ : S.Circ) : Wires S.X S.V where
  Wire := S.Wr
  Ed := Edge S.toSetting
  level g := g.1.level
  inp g := match g.1 with
    | .slot l b _ w => (Γ.slot (places l.sel.S S.t) b l.part).inp w
    | _ => S.v₀
  kid g e z := (g.1.kid e z).pmap (fun g' h => ⟨g', S.isWire_kid g.2 h⟩) fun _ h => h
  win g := S.wireWin g.1
  kid_level g _ _ _ h := g.2.kid_level (S.tail_val_eq h)
  kid_win _ _ _ _ h := Ledger.kid_win (S.tail_val_eq h)

variable (u : S.Us)

theorem isNamed_subject (j) (κ : S.Cells u j) : S.IsNamed κ.1 :=
  let ⟨d, e⟩ := κ.2
  d.2.1.isNamed (List.mem_of_getElem? e)

theorem isRoot_subject (j) (κ : S.Cells u j) : S.IsRoot κ.1.1 := (S.isNamed_subject u j κ).1

/-- The roots of the renamings of a batch are valid. -/
theorem isRoot_ren (j) (κ : S.Cells u j) (st ty h) : S.IsRoot (.ren u.1 j κ.1.1 κ.1.2 st ty h) :=
  let ⟨d, e⟩ := κ.2
  Ledger.IsNew.isRoot ⟨rfl, d.1, by have := d.2.1; rwa [Ledger.IsDebt, d.2.2] at this, d.2.2, e⟩ u.2.pass

/-- The subjects of a renaming have the class that the format prescribes. -/
theorem class_of_subject (j) (κ : S.Cells u j) : κ.1.cl = u.1.kind.TN[j] := by
  obtain ⟨d, e⟩ := κ.2
  have := d.2.2 ▸ d.2.1.getElem?_openClass e
  exact (List.getElem?_eq_some_iff.1 this).2.symm

theorem getElem?_openClasses (j : S.Pos u) : u.1.kind.TN[j.1]? = some u.1.kind.TN[j] := List.getElem?_eq_getElem j.2

theorem old_openClass (j : S.Pos u) : u.1.kind.TN[j].1.Old u.1.chain u.1.pass :=
  u.2.kind.old_of_mem (List.getElem_mem j.2)

/-- The renaming for open vertex number `j` of the batch `u`. -/
noncomputable def ren (j : S.Pos u) : S.F.Rename (S.Cells u j) (S.m u.1.pass) where
  D κ := S.win κ.1
  src := (S.renamingSets u.1 j u.1.kind.TN[j] S.win).src
  code := (S.renamingSets u.1 j u.1.kind.TN[j] S.win).code
  name κ := (S.renamingSets u.1 j u.1.kind.TN[j] S.win).name κ.1
  distinct := u.2.distinct S.good.graded S.good.painted S.good.named (S.getElem?_openClasses u j) Subtype.val_injective
    (S.isNamed_subject u j) _
  -- The subjects and the new roots lie in the forest, with the classes, cuts, windows and names that are required.
  node κ := (⟨κ.1.1, S.isRoot_subject u j κ⟩, κ.1.2)
  pad o h := ⟨_, S.isRoot_ren u j o.1 o.2.1 o.2.2 h⟩
  cl := u.1.kind.TN[j]
  padCls p := .ren u.1.chain u.1.pass j p
  cl_node := S.class_of_subject u j
  cut_node κ := by
    have free : (if κ.1.2 = [] then S.rootCut κ.1.1 else none) = none :=
      ite_eq_right_iff.2 fun e =>
        u.2.kind.rootCut_eq_none (by rw [← e, S.class_of_subject u j κ]; exact List.getElem_mem _)
    exact (congrArg (Option.getD · _) free).trans
      (congrArg (fun c => S.σ.coded true (S.code c) _) (S.class_of_subject u j κ))
  D_subset _ := Subset.rfl
  src_cl := rfl
  src_pad _ := rfl
  padCls_ne p := ((S.old_openClass u j).ne_ren j p).symm
  cls_pad _ _ := rfl
  cut_pad o _ :=
    congrArg (fun c => some ((S.renamingSets u.1 j c fun _ => ∅).cut o.1.1 o.2.1.child)) (S.class_of_subject u j o.1)
  win_pad o h := by
    refine congrArg (S.win o.1.1 ∪ ·) ?_
    rw [show Node.cl (o.1.1.1, o.1.1.2) = _ from S.class_of_subject u j o.1]
    obtain ⟨κ, ⟨⟨_ | _, _⟩, _⟩, ty⟩ := o <;> rfl
  name_pad κ st k k' e := by
    have := S.good.named.node ((S.isRoot_ren u j κ st k.1 k.2).isNamed_nil nofun)
      ((S.isRoot_ren u j κ st k'.1 k'.2).isNamed_nil nofun) e
    simpa [Prod.ext_iff] using this

theorem lt_length (d : S.Dbt u) (j : S.Pos u) : j.1 < d.1.2.length := by
  rw [d.2.1.length, d.2.2]
  exact j.2

/-- The sets of the normal form of a batch: the strings and windows of its unknown terms, and the carriers and cuts of
its bins. -/
noncomputable def normSets : CutLaw.Norming (fun j => (S.ren u j).toRenaming) (S.Dbt u) (S.Tgs u) where
  cell d j := ⟨d.1.2[j.1]'(S.lt_length u d j), d, List.getElem?_eq_getElem _⟩
  word d := ⟨(S.nm.word d.1).1, (S.nm.word d.1).2.trans_eq (by rw [d.2.2])⟩
  Y d := S.A.cset d.1.1.Y
  B d := S.beSet d.1.1
  car y := S.A.cset y.1.1
  cut y := S.normCut u.1 y.1
  near d := {y | y.1.2 = d.1.1.pay ∧ S.Near d.1.1 y.1.1}
  src := S.src (.nrm u.1.chain u.1.pass, [])
  area := BiasedNoise.r₀ S.C

theorem mem_near {d : S.Dbt u} {y : S.Tgs u} : y ∈ (S.normSets u).near d ↔ y.1.2 = d.1.1.pay ∧ S.Near d.1.1 y.1.1 :=
  mem_filter_univ y

theorem length_eq (d : S.Dbt u) : d.1.2.length = u.1.kind.TN.length := d.2.1.length.trans (by rw [d.2.2])

/-- The roots of the normal form of a batch are valid. -/
theorem isRoot_nrm (o : S.Dbt u × Choice (S.Pos u) S.Ty) (h : (S.normSets u).Comp o.1) :
    S.IsRoot (.nrm o.1.1.1 o.1.1.2 (.ofFn o.2.1) h.1.1.1.1 (.ofFn fun j => ((h.2 j).1.1, (h.2 j).2))) := by
  have len := S.length_eq u o.1
  refine Ledger.IsNew.isRoot ⟨rfl, o.1.2.1, by simp [len], ?_, ((S.mem_near u).1 h.1.2).2, by simp [len],
    fun j hj hj' => ?_⟩ o.1.2.1.head.use.pass
  · obtain ⟨j, ne⟩ := Function.ne_iff.1 o.2.2
    obtain ⟨ty, e⟩ := Option.ne_none_iff_exists'.1 ne
    exact ⟨ty, List.mem_ofFn.2 ⟨j, e⟩⟩
  · rw [List.getElem_ofFn, o.1.2.2,
      show Node.cl o.1.1.2[j] = _ from S.class_of_subject u ⟨j, len ▸ hj'⟩ ((S.normSets u).cell o.1 ⟨j, len ▸ hj'⟩)]
    exact (h.2 _).1.2

/-- These sets meet the conditions for a normal form. At the passes 0 and 1 there is a single open vertex, so the bin of
the unknown term itself is enough; later the carriers are merged. -/
theorem normSets_good : (S.normSets u).Good where
  length d := (S.good.named.length d.1).trans (by rw [d.2.2])
  word d d' e := Subtype.ext (S.good.named.word u.1 d.2 d'.2 (congrArg Subtype.val e))
  Y_subset d _ := (d.2.1.node _ (List.getElem_mem _)).2.2
  owner _ κ := let ⟨d, e⟩ := κ.2; ⟨d, (d.2.1.node _ (List.mem_of_getElem? e)).2.2⟩
  near _ _ hy := ((S.mem_near u).1 hy).2.cset_subset
  meet d e j₀ := by
    obtain ⟨Y, near, sub⟩ : ∃ Y, S.Near d.1.1 Y ∧ ∀ j ≠ j₀, S.A.cset Y ⊆ S.A.cset (e j).1.1.Y := by
      obtain le | lt := le_or_gt u.1.pass 1
      · obtain ⟨-, c, one, -⟩ := u.2.kind.early le
        have one : u.1.kind.TN.length = 1 := by simp [one]
        exact ⟨_, d.2.1.head.near_self S.good.graded, fun j ne => absurd (Fin.ext (by omega)) ne⟩
      · obtain ⟨Y, near, sub⟩ := d.2.1.head.exists_near S.good.graded (by rwa [d.2.2]) univ
          (by simpa using u.2.length_le S.good.graded) fun j => ⟨(e j).2.1.head, (e j).2.2.trans d.2.2.symm⟩
        exact ⟨Y, near, fun j _ => sub j (mem_univ j)⟩
    exact ⟨⟨(Y, d.1.1.pay), by have := near.1; rwa [d.2.2] at this⟩, (S.mem_near u).2 ⟨rfl, near⟩, sub⟩
  apart j j' ne :=
    u.2.renamings_apart (D := S.win) (D' := S.win) S.good.graded S.good.painted (S.getElem?_openClasses u j)
      (S.getElem?_openClasses u j') (Fin.val_ne_of_ne ne)
  apart_src j :=
    (u.2.normalForm_apart_renaming (D := S.win) S.good.graded S.good.painted (S.getElem?_openClasses u j)).mono
      (fun _ => .inl) le_rfl

/-- The windows that were given to the roots of the normal form are the ones that it requires. -/
theorem normRootWinAt_eq (o : S.Dbt u × Choice (S.Pos u) S.Ty) (h : (S.normSets u).Comp o.1) (j : S.Pos u) :
    S.normRootWinAt o.1.1 (.ofFn o.2.1) (.ofFn fun j => ((h.2 j).1.1, (h.2 j).2)) j =
      (o.2.1 j).elim (S.σ.meet (h.2 j).1) fun ty =>
        (S.ren u j).left ((S.normSets u).cell o.1 j) ((S.normSets u).word o.1) ty (h.2 j).2 := by
  have left {u'} (e : u' = u.1) (κ : S.Cells u j) (x : Word (S.m u'.pass)) (hx ty h) :
      (S.renamingSets u' j κ.1.cl fun _ => ∅).left κ.1 x ty h = (S.ren u j).left κ ⟨x.1, hx⟩ ty h := by
    subst e
    rw [S.class_of_subject u j κ]
    obtain ⟨_ | _, _⟩ := x <;> rfl
  simp only [Ledger.normRootWinAt, List.getElem?_eq_getElem (S.lt_length u o.1 j), List.getElem?_ofFn, j.2, dite_true,
    Fin.eta]
  cases o.2.1 j
  exacts [rfl, left o.1.2.2 ((S.normSets u).cell o.1 j) ..]

/-- The normal form of a batch (Construction 26.31). It gathers the unknown terms into one product for each bin and
type, keeping different unknowns apart. -/
noncomputable def norm : S.F.Norm (S.Cells u) (S.m u.1.pass) (S.Dbt u) (S.Tgs u) (Payee S.toSetting) where
  ren := S.ren u
  sets := S.normSets u
  good := S.normSets_good u
  used _ := True
  label d := d.1.1.pay
  labelTg y := y.1.2
  label_near _ _ hy := ((S.mem_near u).1 hy).1
  -- The new roots lie in the forest, with the classes, cuts and windows that are required.
  pad o h := ⟨_, S.isRoot_nrm u o h⟩
  padCls := .nrm u.1.chain u.1.pass
  src_pad := rfl
  cls_pad o _ := congrArg (fun u : Use S.toSetting => RC.nrm u.chain u.pass) o.1.2.2
  cut_pad o h := congrArg some (congrArg₂ S.normCut o.1.2.2 (Prod.ext rfl ((S.mem_near u).1 h.1.2).1.symm))
  win_pad o h := by
    refine congrArg (fun t : Finset S.X => (_ : Finset S.X) ∪ (_ : Finset S.X) ∩ t) ?_
    rw [S.length_eq u o.1, ← _root_.funext (S.normRootWinAt_eq u o h)]
    exact le_antisymm (Finset.le_inf fun j _ => inf_le (mem_range.2 j.2))
      (Finset.le_inf fun j hj => inf_le (mem_univ (⟨j, mem_range.1 hj⟩ : S.Pos u)))
  -- They have different names, because a root records its unknown term, choice, bin and components.
  name_pad := by
    rintro ⟨⟨d, τ⟩, y, h⟩ ⟨⟨d', τ'⟩, y', h'⟩ e
    have := S.good.named.node ((S.isRoot_nrm u (d, τ) (y, h)).isNamed_nil nofun)
      ((S.isRoot_nrm u (d', τ') (y', h')).isNamed_nil nofun) e
    simp only [Prod.mk.injEq, Root.nrm.injEq, List.ofFn_inj, and_true] at this
    obtain ⟨head, nodes, choice, car, comp⟩ := this
    obtain rfl : d = d' := Subtype.ext (Prod.ext head nodes)
    obtain rfl : τ = τ' := Subtype.ext choice
    obtain rfl : y = y' := Subtype.ext (Subtype.ext (Prod.ext car
      (((S.mem_near u).1 y.2).1.trans ((S.mem_near u).1 y'.2).1.symm)))
    obtain rfl : h = h' := _root_.funext fun j =>
      Prod.ext (Subtype.ext (Prod.ext_iff.1 (congrFun comp j)).1) (Prod.ext_iff.1 (congrFun comp j)).2
    rfl
  -- The classes of different indices, and that of the new roots, are incomparable.
  unrelated j j' ne
    | none, none =>
      u.2.openClasses_unrelated (S.getElem?_openClasses u j) (S.getElem?_openClasses u j') (Fin.val_ne_of_ne ne)
    | none, some p => fun r => (S.old_openClass u j).ne_ren j' p r.1
    | some p, none => fun r => (S.old_openClass u j').ne_ren j p r.1.symm
    | some _, some _ => fun r => ne (Fin.ext (RC.ren.inj r.1).2.2.1)
  unrelated_pad j
    | none => (S.old_openClass u j).ne_nrm
    | some _ => nofun

end Engine

end Pke.IndependentFactors.Shift

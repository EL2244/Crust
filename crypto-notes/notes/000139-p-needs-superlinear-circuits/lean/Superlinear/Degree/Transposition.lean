import Superlinear.Degree.Translating
import Superlinear.Networks.Basic

/-! # A node of large degree needs a transposition (Steps 1 and 2 of Lemma 13.1)

Take a static network of degree `2 ^ v`, and group `2 ^ v` sites into one. The copies of each wire form one bundle. Each
copy of a node has a bundle too, with the bits at all its ports, and its tensor is a table of that bundle.

It remains to test that the bundles of the nodes are the transpose of the bundles of the wires. A transposition
translates the diagonal `g` by `g`, so a node needs one translation at each position of the bundles. All positions run
the same circuit, so a few more bundles tell each position the name `g` of its diagonal.

Throughout, `φ` splits an old site into a copy in `Word v` and a new site in `K`, the bits of a wire are named by `B`,
and `port` names the wire ends at each node. -/

noncomputable section
namespace Superlinear.Transposition
open Complexity Finset Translations
set_option synthInstance.maxSize 2048
variable {G K B Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup B] [Fintype B] [DecidableEq B] [Bits Δ] {v : ℕ}
variable (N : Network G Δ) (φ : Word v × K ≃+ G) (port : N.Wire × Bool → Word v)

/-- There is a bundle for each copy of a node, for each wire, and for each bit of the name of a position. -/
abbrev Bundle (v : ℕ) : Type := (N.Node × Word v) ⊕ N.Wire ⊕ Fin v

/-- The contents of all bundles. A position in a bundle consists of `v` bits, which name a copy of a wire or a port of a
node, and of the index in `B` of a bit. -/
abbrev Contents (v : ℕ) (B K : Type) : Type := (Word v × B) × K → Bundle N v → F2

/-- The bits at the port `j` of the node `u` at the site `a`. An unused port has zeros. -/
def atPort (Z : N.Wire × G → B → F2) (u : N.Node) (j : Word v) (a : G) (z : B) : F2 :=
  if h : ∃ i, N.node i = u ∧ port i = j then Z (h.choose.1, a + N.offset h.choose) z else 0

/-- The contents that belong to the bits `Z` on the wires. -/
def intended (Z : N.Wire × G → B → F2) : Contents N v B K := fun p =>
  Sum.elim (fun copy => atPort N port Z copy.1 p.1.1 (φ (copy.2, p.2)) p.1.2) <|
    Sum.elim (fun wire => Z (wire, φ (p.1.1, p.2)) p.1.2) p.1.1

/-- The bits that the bundles of the wires hold. -/
def onWires (Y : Contents N v B K) (e : N.Wire × G) (z : B) : F2 :=
  Y (((φ.symm e.2).1, z), (φ.symm e.2).2) (.inr (.inl e.1))

theorem onWires_intended (Z : N.Wire × G → B → F2) : onWires N φ (intended N φ port Z) = Z := by
  funext e z
  simp [onWires, intended]

/-- The position `g` compares the diagonal `g` of the bundles of the nodes with the same diagonal of the bundles of the
wires. It reads the offset, which should be `g`, from the bundles of the names. -/
def diagonals (Y : Contents N v B K) : TranslationTests ((Word v × B) × K) N.Node v := fun p =>
  (fun k => Y p (.inr (.inr k)), fun u f => Y ((f + p.1.1, p.1.2), p.2) (.inl (u, f)),
    fun u j => atPort N port (onWires N φ Y) u j (φ (j + p.1.1, p.2)) p.1.2)

theorem diagonals_wiring : HasCirc (diagonals (B := B) N φ port) 0 := by
  unfold diagonals atPort onWires
  gates

/-- Every position finds its diagonal at the same offsets from itself. -/
theorem diagonals_commute (q : (Word v × B) × K) (Y : Contents N v B K) :
    diagonals N φ port (fun p => Y (p + q)) = fun p => diagonals N φ port Y (p + q) := by
  obtain ⟨⟨g', z'⟩, b'⟩ := q
  funext ⟨⟨g, z⟩, b⟩
  simp only [diagonals, atPort, onWires, Prod.mk_add_mk, map_add, AddEquiv.symm_apply_apply, Prod.fst_add,
    Prod.snd_add, add_comm, add_left_comm, add_assoc]

/-- The contents pass all tests, and have the right names, exactly if they are as intended. -/
theorem passes_iff (Y : Contents N v B K) :
    AllTranslated (diagonals N φ port Y) ∧ (∀ p k, Y p (.inr (.inr k)) = p.1.1 k) ↔ ∃ Z, intended N φ port Z = Y := by
  constructor
  · rintro ⟨translated, named⟩
    refine ⟨onWires N φ Y, funext fun ⟨⟨j, z⟩, b⟩ => funext ?_⟩
    rintro (⟨u, f⟩ | e | k)
    · have := translated ((f + j, z), b) u f
      simp only [diagonals, named] at this
      rwa [show (fun k => (f + j) k) = f + j from rfl, LinearBits.add_add_cancel_right,
        LinearBits.add_add_cancel_left] at this
    · simp [intended, onWires]
    · exact (named _ k).symm
  · rintro ⟨Z, rfl⟩
    refine ⟨fun p u f => ?_, fun _ _ => rfl⟩
    show atPort N port (onWires N φ _) u (f + p.1.1) (φ (f + p.1.1 + p.1.1, p.2)) p.1.2 = _
    rw [onWires_intended, LinearBits.add_add_cancel_right]
    rfl

/-! ## The tables -/

variable (A : Translations G Δ)

/-- The bundle of a copy of a node has its tensor as table. The bundles of the names test that they hold the names. -/
def table : Bundle N v → Δ → (Word v × B → F2) → ℝ
  | .inl (u, f), δ, y => N.tensor u (A.act (φ (f, 0)) δ) fun i => wireNumber fun z => y (port i, z)
  | .inr (.inl _), _, _ => 1
  | .inr (.inr k), _, y => 𝟙[∀ x, y x = x.1 k]

theorem table_reads {r : ℕ} (reads : ∀ u, Reads r (N.tensor u)) : ∀ j, Reads r (table (B := B) N φ port A j)
  | .inl (u, f) =>
    ((reads u).comp (A.wiring (φ (f, 0)))).determines fun _ _ same => funext fun _ => congrFun same _
  | .inr (.inl _) | .inr (.inr _) => (Reads.const ()).determines fun _ _ _ => rfl

theorem table_values (values : ∀ u δ z, HasHeight 0 (N.tensor u δ z)) :
    ∀ j δ y, HasHeight 0 (table (B := B) N φ port A j δ y)
  | .inl _, _, _ => values _ _ _
  | .inr (.inl _), _, _ => .one
  | .inr (.inr _), _, _ => .ind _

/-- The product of the tables of all bundles at all sites. -/
def allTables (δ : Δ) (Y : Contents N v B K) : ℝ :=
  ∏ b, ∏ j, table N φ port A j (A.act (φ (0, b)) δ) fun x => Y (x, b) j

/-- The part of this product that comes from the nodes. -/
def nodeTables (δ : Δ) (Y : Contents N v B K) : ℝ :=
  ∏ b, ∏ j, table N φ port A (.inl j) (A.act (φ (0, b)) δ) fun x => Y (x, b) (.inl j)

/-- The translations and the tables of the names together test that the contents are as intended. -/
theorem test_mul_allTables (δ : Δ) (Y : Contents N v B K) :
    𝟙[AllTranslated (diagonals N φ port Y)] * allTables N φ port A δ Y =
      𝟙[∃ Z, intended N φ port Z = Y] * nodeTables N φ port A δ Y := by
  have named : (∀ b k x, Y (x, b) (.inr (.inr k)) = x.1 k) ↔ ∀ p k, Y p (.inr (.inr k)) = p.1.1 k :=
    ⟨fun h p k => h p.2 k p.1, fun h b k x => h (x, b) k⟩
  rw [← passes_iff, ind_and, ← named]
  simp only [allTables, nodeTables, Fintype.prod_sum_type, prod_mul_distrib, table, prod_const_one, prod_ind]
  ring

variable (distinct : ∀ i i', N.node i = N.node i' → port i = port i' → i = i')
include distinct

/-- On the intended contents, the tables of the nodes are the tensors of the network. -/
theorem nodeTables_intended (δ : Δ) (Z : N.Wire × G → B → F2) : nodeTables N φ port A δ (intended N φ port Z) =
    ∏ a, ∏ u, N.tensor u (A.act a δ) fun i => wireNumber (Z (i.1, a + N.offset i)) := by
  symm
  rw [← φ.toEquiv.prod_comp, Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun b _ => ?_
  rw [Fintype.prod_prod_type, prod_comm]
  refine prod_congr rfl fun u _ => prod_congr rfl fun f _ => ?_
  simp only [table, act_act, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine N.tensor_local _ _ _ _ fun i here => congrArg wireNumber (funext fun z => ?_)
  have used : ∃ i', N.node i' = u ∧ port i' = port i := ⟨i, here, rfl⟩
  refine Eq.symm ((dite_eq_left used).trans ?_)
  rw [distinct _ i (used.choose_spec.1.trans here.symm) used.choose_spec.2]
  rfl

/-- **With an exact test for translations, the network would be a bundled sum.** Compare equation (13.1). -/
theorem contraction_eq (static : N.IsStatic (Fintype.card B)) (δ : Δ) : N.contraction A δ =
    ∑ Y : Contents N v B K, 𝟙[AllTranslated (diagonals N φ port Y)] * allTables N φ port A δ Y := by
  rw [N.contraction_static A B static, sum_congr rfl fun Y _ => test_mul_allTables N φ port A δ Y]
  refine Fintype.sum_of_injective (intended N φ port) (Function.LeftInverse.injective (onWires_intended N φ port)) _ _
    (fun Y other => mul_eq_zero_of_left (ind_neg other) _) fun Z => ?_
  rw [ind_pos ⟨Z, rfl⟩, one_mul, nodeTables_intended N φ port A distinct]

end Superlinear.Transposition

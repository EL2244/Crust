import ThreeXors.IndependentFactors.Shifts.Reduction.RoughValidity
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.ErrorTermNormalForm
import Foundations.Math.CardFinset

/-! # Counting wires, bins and headers (a form of Lemma 27.18(a))

`CardLe U α a` says that α has at most U^a elements, or in the paper's words that it has the *exponent* a. In a setting
that is small compared with U = 2^u (`Setting.Small`), the rough juntas, items, wires, unknowns, batches, bins and
headers have constant exponents. Each of them is a tuple of objects counted before it.

The lemmas in `Setting.Small` are named after what they count. -/

open scoped Classical

noncomputable section

namespace Pke

namespace CardLe
variable {α : Type} {U a : ℕ}

/-- The exponent of the lists of at most `m` elements of a set. -/
theorem shortLists {P : α → Prop} (h : CardLe U {x // P x} a) (m : ℕ) :
    CardLe U {l : List α // l.length ≤ m ∧ ∀ x ∈ l, P x} ((a + 1) * m) := (h.lists m).of_imp fun _ => And.symm

/-- Change of base from 2 to `2 ^ u`. -/
theorem two_pow {b u : ℕ} (h : CardLe 2 α a) (hu : 0 < u) (le : a ≤ b * u) : CardLe (2 ^ u) α b :=
  ⟨Nat.le_self_pow hu.ne' 2, h.finite, h.le.trans (by rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right two_pos le)⟩

/-- The bound with exponent `a` for a type with at most `a` elements. -/
theorem of_le_exp [Fintype α] (hU : 2 ≤ U) (h : Fintype.card α ≤ a) : CardLe U α a :=
  ⟨hU, inferInstance, Nat.card_eq_fintype_card.trans_le (h.trans (Nat.lt_pow_self hU).le)⟩

/-- The numbers up to `n` have any exponent above `n`. -/
theorem le_exp {n : ℕ} (hU : 2 ≤ U) (h : n < a) : CardLe U {j // j ≤ n} a :=
  (lt hU (n := a) (Nat.lt_pow_self hU).le).of_imp fun _ hj => hj.trans_lt h

end CardLe

namespace IndependentFactors

open Pke.Keys Finset

/-- A set with names of length `l`, over an alphabet of at most `U` letters, has the exponent `l`. -/
theorem Naming.cardLe {α H : Type} [Fintype α] [Fintype H] {l U : ℕ} (N : Naming α H l) (h : CardLe U H 1) :
    CardLe U α l :=
  ⟨h.two_le, inferInstance, Nat.card_eq_fintype_card.trans_le <| N.card_le.trans <|
    Nat.pow_le_pow_left (Nat.card_eq_fintype_card.ge.trans (h.le.trans_eq (pow_one U))) l⟩

/-- The exponent of the grids of term width `m`, as in Lemma 24.56. -/
theorem Palette.cardLe_valid_of_le {p : Consts} {Nd : Type} {C : Codes} [Finite Nd] (L : Palette p Nd C) (c : Bool)
    {U a : ℕ} (hU : p.R + 2 ≤ U) (lits : Fintype.card (Lit Nd C) + 1 ≤ U ^ a) (m : ℕ) :
    CardLe U {x : Grid p Nd C // L.Valid c m x} (Fintype.card (Fam p.R) * (p.R + 1) * (a * m + 2)) := by
  have two : 2 ≤ U := by omega
  have num : CardLe U {j // j < p.R + 2} 1 := .lt two (by rwa [pow_one])
  have terms : CardLe U {t : Finset (Lit Nd C) // #t ≤ m} (a * m) := ⟨two, inferInstance, card_terms_le lits _⟩
  refine (((terms.prod (num.prod num)).fun (ι := Fam p.R × p.Ix)).of_injective
    (f := fun x i => (⟨x.1.term i.1 i.2, (x.2.fresh ..).card_le⟩, ⟨x.1.len i.1, Nat.lt_succ_of_le (x.2.len_le _)⟩,
      ⟨x.1.dep i.2, by have := x.2.dep_lt i.2; omega⟩)) fun x y e => Subtype.ext ?_).mono (by simp)
  simp only [funext_iff, Prod.mk.injEq, Subtype.mk.injEq, Prod.forall] at e
  exact Grid.ext (funext fun f => (e f 0).2.1) (funext₂ fun f q => (e f q).1) (funext fun q => (e .inp q).2.2)

namespace Shift

open Noise

/-- There are at most 2 to this power formats. -/
def expFormat (c : ℕ) : ℕ := 2 * (c * c) + c + 2 * ((8 * c + (c + 3) * c + 1) * c)

/-- An exponent for the paths and for the terms of at most `c` literals. Later exponents are given in multiples of
it. -/
def unit (c : ℕ) : ℕ := (c + 4) * c

/-- The exponent for the number of unknowns. -/
def expUnknown (c : ℕ) : ℕ := 6 * unit c

/-- The exponent for the number of unknown terms over a set of roots of exponent `r`. -/
def expTermOver (c r : ℕ) : ℕ := 11 * unit c + (r + unit c + 1) * c

/-- The exponent for the number of roots that exist when a pass begins. Here `a` and `b` are as in `Setting.Small`. -/
def expRoot (c a b : ℕ) : ℕ → ℕ
  | 0 => 10 * unit c + a + b
  | n + 1 => 8 * expTermOver c (expRoot c a b n)

/-- The exponent for the number of unknown terms of pass `n`. -/
def expDebt (c a b n : ℕ) : ℕ := expTermOver c (expRoot c a b n)

namespace Setting

variable {T : Setting} {k u a b c : ℕ}

/-- The number of classes is bounded by a constant. -/
theorem Bounded.classes (h : T.Bounded k c) : CardLe 2 {x : T.Cl // RoughClass x} (8 * c + (c + 3) * c) := by
  have := h.le
  have := h.depth_lt
  have := h.height_add_two_le
  have := h.sN _ le_rfl
  -- Each part of a root class ranges over at most 2^c values.
  have small {α : Type} [Fintype α] (e : Fintype.card α ≤ 60 := by decide) : CardLe 2 α c :=
    .of_le_exp le_rfl (e.trans h.le)
  have role : Fintype.card DrawRole ≤ 60 :=
    (Fintype.card_le_of_injective (fun r : DrawRole => (match r with
      | .mask => 0 | .left => 1 | .shared => 2 | .col false => 3 | .col true => 4 : Fin 5))
      (by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) e <;> first | rfl | exact absurd e (by decide))).trans
      (by simp)
  have num : CardLe 2 {j // j < c} c := .lt le_rfl Nat.lt_two_pow_self.le
  have fam : CardLe 2 (Fam T.R) c :=
    .of_le_exp le_rfl ((card_fam_le _).trans (by simp only [Setting.depth] at *; omega))
  -- A root class is given by its constructor and seven such parts.
  have roots : CardLe 2 {r : RC T.R // r.Valid T.s T.ht} (8 * c) := by
    refine (((small (α := Fin 11)).prod ((small (α := Noise.Sym)).prod ((small (α := Bool)).prod (fam.prod (fam.prod
      (num.prod (num.prod (small (α := DrawRole) role)))))))).of_range (fun (t, V, z, f, f', i, j, r) => match t with
        | 0 => .cell V z f | 1 => .real | 2 => .copy f | 3 => .shift | 4 => .lane | 5 => .rek f i z f' | 6 => .item i z
        | 7 => .ren f i j z | 8 => .nrm f i | 9 => .shr i (j, r) | 10 => .cp i) ?_).mono
    have o : {j // j < c} := ⟨0, by omega⟩
    have R {i} (hi : i ≤ T.R) : i < c := by simp only [Setting.depth] at *; omega
    rintro (⟨V, z, f⟩ | _ | f | _ | _ | ⟨f, i, z, f'⟩ | ⟨i, z⟩ | ⟨f, i, j, z⟩ | ⟨f, i⟩ | ⟨i, j, r⟩ | i) hr
    exacts [⟨(0, V, z, f, f, o, o, .mask), rfl⟩, ⟨(1, .B, false, .inp, .inp, o, o, .mask), rfl⟩,
      ⟨(2, .B, false, f, f, o, o, .mask), rfl⟩, ⟨(3, .B, false, .inp, .inp, o, o, .mask), rfl⟩,
      ⟨(4, .B, false, .inp, .inp, o, o, .mask), rfl⟩, ⟨(5, .B, z, f, f', ⟨i, R hr.1⟩, o, .mask), rfl⟩,
      ⟨(6, .B, z, .inp, .inp, ⟨i, R hr⟩, o, .mask), rfl⟩,
      ⟨(7, .B, z, f, f, ⟨i, R hr.1⟩, ⟨j, hr.2.trans_le ‹_›⟩, .mask), rfl⟩,
      ⟨(8, .B, false, f, f, ⟨i, R hr⟩, o, .mask), rfl⟩,
      ⟨(9, .B, false, .inp, .inp, ⟨i, R hr.1⟩, ⟨j, by have := hr.2; omega⟩, r), rfl⟩,
      ⟨(10, .B, false, .inp, .inp, ⟨i, R hr⟩, o, .mask), rfl⟩]
  -- A class adds a string of at most c roles.
  have roles := ((CardLe.of_le_exp le_rfl h.ty).prod (.fin le_rfl (n := 2) (a := 1) le_rfl)).option
  exact (roots.prod (roles.lists' c)).of_range (fun x => (x.1.1, x.2.1)) fun x hx =>
    ⟨(⟨_, hx.1⟩, ⟨_, hx.2.trans (by omega)⟩), rfl⟩

/-- The number of formats is bounded by a constant. -/
theorem Bounded.cardLe_formats (h : T.Bounded k c) : CardLe 2 {x : BatchFormat T // RoughFormat c x} (expFormat c) := by
  have lt : T.R < c := by have := h.depth_lt; simp only [Setting.depth] at this; omega
  have deps := ((CardLe.le_exp le_rfl lt).fun (ι := T.p.Ix)).mono (b := c * c)
    (Nat.mul_le_mul_right _ (by simpa using lt))
  have cls := h.classes.shortLists c
  refine ((deps.prod (deps.prod ((CardLe.lt le_rfl (n := c) Nat.lt_two_pow_self.le).prod (cls.prod cls)))).of_range
    (fun x => ⟨fun q => x.1 q, fun q => x.2.1 q, x.2.2.1, x.2.2.2.1.1, x.2.2.2.2⟩) ?_).mono (by unfold expFormat; omega)
  rintro ⟨dep, depT, grade, TM, TN⟩ hx
  induction TM using Quotient.inductionOn
  exact ⟨(fun q => ⟨_, (hx.dep q).1⟩, fun q => ⟨_, (hx.dep q).2⟩, ⟨_, hx.grade⟩, ⟨_, hx.TM⟩, ⟨_, hx.TN⟩), rfl⟩

variable (T) in
/-- The setting is small compared with 2^u, as in Section 27.6. The constants are at most `c`, the indices of cofactors
have the exponent `a`, and those of helper names have the exponent `b`. -/
structure Small (k u a b c : ℕ) : Prop extends T.Bounded k c where
  /-- The configuration is small for the levels of each noise design (Definition 24.55). -/
  A : T.w.Small T.A.L₀ k u
  B : T.w.Small T.B.L₀ k u
  level : T.L₀ < 2 ^ u
  ids : T.L.nI ≤ 2 ^ u
  consts : 2 ^ c ≤ u
  kind : expFormat c ≤ u
  V : Fintype.card T.V ≤ 2 ^ u
  W₀ : Fintype.card T.W₀ ≤ 2 ^ u
  W₁ : Fintype.card T.W₁ ≤ 2 ^ u
  J : Fintype.card T.J ≤ 2 ^ u
  Pb : Fintype.card T.Pb ≤ 2 ^ u
  π : T.π ≤ 2 ^ u
  cmp : Fintype.card T.Cmp ≤ (2 ^ u) ^ c
  nLegA : T.A.nLeg ≤ (2 ^ u) ^ a
  nLegB : T.B.nLeg ≤ (2 ^ u) ^ a
  nHA : ∀ e, T.A.nH e ≤ (2 ^ u) ^ b
  nHB : ∀ e, T.B.nH e ≤ (2 ^ u) ^ b
  /-- The strings of a pass are no longer than the exponent of its unknown terms calls for. -/
  word : ∀ n ≤ T.R, T.m n ≤ expDebt c a b n * u

namespace Small

variable (h : T.Small k u a b c) (p₀ : Sel T → ℕ)
include h

theorem two_le : 2 ≤ 2 ^ u := h.A.two_le

theorem pos : 0 < u := Nat.one_le_two_pow.trans h.consts

/-- A few multiples of `c` fit into one unit. -/
theorem le_unit : 64 * c ≤ unit c := Nat.mul_le_mul_right _ (by have := h.le; omega)

theorem le_pow : c ≤ 2 ^ u := (Nat.lt_two_pow_self.le.trans h.consts).trans Nat.lt_two_pow_self.le

theorem of_card {α : Type} [Fintype α] (e : Fintype.card α ≤ 2 ^ u) : CardLe (2 ^ u) α 1 :=
  .of_le h.two_le (Nat.card_eq_fintype_card.trans_le e)

/-- The types of the generator family. -/
theorem productTypes : CardLe (2 ^ u) T.Ty 1 := h.of_card (h.ty.trans h.le_pow)

/-- The components of the generator family. -/
theorem generatorComponents : CardLe (2 ^ u) T.Cmp c :=
  ⟨h.two_le, inferInstance, Nat.card_eq_fintype_card.trans_le h.cmp⟩

theorem bits : CardLe (2 ^ u) F2 1 := h.A.const

theorem levels : CardLe (2 ^ u) {e // e ≤ T.L₀} 1 :=
  (CardLe.lt h.two_le (pow_one _).ge).of_imp fun _ he => he.trans_lt h.level

theorem passes : CardLe (2 ^ u) {i // i ≤ T.R} 1 :=
  (CardLe.lt h.two_le (h.A.passes_le.trans_eq (pow_one _).symm)).of_imp fun _ hi =>
    Nat.lt_succ_of_le (Nat.le_succ_of_le hi)

theorem paths : CardLe (2 ^ u) {β : T.Path // β.length ≤ T.depth} (unit c) :=
  (((h.productTypes.prod (h.A.const (α := Fin 2))).option.prod h.generatorComponents).lists' _).mono
    (Nat.mul_le_mul (by omega) (by have := h.depth_lt; omega))

theorem terms : CardLe (2 ^ u) {t : T.LitSet // #t ≤ c} (unit c) :=
  (h.A.litSets c).mono (Nat.mul_le_mul_right _ (h.lits.trans (by omega)))

/-- The terms that are short enough to be cores. -/
theorem cores : CardLe (2 ^ u) {t : T.LitSet // #t ≤ T.p.nC} c :=
  (h.A.short.of_imp fun _ ht => ht.trans (le_trans (by omega) T.p.le_nS)).mono h.Q

theorem roughCarriers : CardLe (2 ^ u) {Y : T.Carriers // RoughCarrier Y} (6 * c) :=
  (h.A.carriers _).mono (by have := h.Q; omega)

/-- The wires of the decryption circuit. -/
theorem slotWires : CardLe (2 ^ u) T.DecWire 5 :=
  have t : CardLe (2 ^ u) (Fin T.t) 1 := h.of_card ((Fintype.card_fin _).trans_le (h.t.trans h.le_pow))
  (((h.of_card h.W₀).sum ((t.prod (h.of_card h.W₁)).sum (t.sum h.A.bool))).of_surjective SlotW.equiv.surjective).mono

/-- The truth table of a junta has at most `u` entries. -/
theorem card_cube_le {S : Finset T.V} (hS : #S ≤ T.t) : #(BiasedNoise.Shift.cube S) ≤ u :=
  BiasedNoise.Shift.card_cube.trans_le ((Nat.pow_le_pow_right two_pos (hS.trans h.t)).trans h.consts)

/-- The assignments to the support of a junta. -/
theorem vecs : CardLe (2 ^ u) (Fin T.t → F2) 1 :=
  h.of_card <| by simpa using Nat.pow_le_pow_right two_pos (h.t.trans (Nat.lt_two_pow_self.le.trans h.consts))

/-- A junta is given by its support and its truth table. -/
theorem roughJuntas : CardLe (2 ^ u) {s : Sel T // RoughJunta s} (3 * c) := by
  have two : CardLe 2 F2 1 := .of_le le_rfl (by simp)
  refine (((((h.of_card h.V).subtype fun _ => True).subsets T.t).sigma fun S =>
    (two.fun (ι := {b // b ∈ BiasedNoise.Shift.cube S.1})).two_pow (b := 1) h.pos
      (by simpa using h.card_cube_le S.2.2)).of_range
    (fun x => ⟨x.1.1, fun v => x.2 ⟨_, BiasedNoise.Shift.restrictTo_mem_cube (c := v)⟩⟩) ?_).mono
    (by have := h.t; have := h.le; omega)
  rintro ⟨S, f⟩ hs
  exact ⟨⟨⟨S, fun _ _ => trivial, hs.1⟩, fun v => f v⟩, congrArg (Sel.mk S) (funext fun v => (hs.2 v).symm)⟩

theorem items : CardLe (2 ^ u) {i // RoughItem p₀ i} (11 * c) := by
  refine ((h.A.noiseProducts.prod (h.roughCarriers.prod (h.A.bool.prod (h.cores.prod h.roughJuntas)))).of_range
    (fun x => ⟨⟨x.1, x.2.1, p₀ x.2.2.2.2⟩, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩) ?_).mono (by have := h.le; omega)
  rintro ⟨⟨π, x, j⟩, a, K, s⟩ hi
  obtain rfl : j = p₀ s := hi.index
  exact ⟨(⟨_, hi.plane⟩, ⟨_, hi.car⟩, a, ⟨_, hi.core⟩, ⟨_, hi.sel⟩), rfl⟩

theorem leaves : CardLe (2 ^ u) {l // RoughLeaf p₀ l} (11 * c + unit c) := by
  refine ((h.items p₀).prod h.paths).of_range (fun x => .tree x.1 x.2) ?_
  rintro (⟨i, β⟩ | _ | _) hl
  exacts [⟨(⟨i, hl.1⟩, ⟨β, hl.2⟩), rfl⟩, hl.elim, hl.elim]

theorem wires : CardLe (2 ^ u) {g // RoughWire p₀ g} (2 * unit c) := by
  refine ((((h.items p₀).prod h.paths).sum ((h.leaves p₀).sum (((h.leaves p₀).prod h.vecs).prod
    (h.levels.prod h.slotWires)))).of_range (Sum.elim (fun x => .node x.1 x.2) (Sum.elim (fun l => .leaf l)
      fun x => .slot x.1.1 x.1.2 x.2.1 x.2.2)) ?_).mono (by have := h.le; have := h.le_unit; omega)
  rintro (⟨i, β⟩ | l | ⟨l, b, e, w⟩) hg
  exacts [⟨.inl (⟨i, hg.1⟩, ⟨β, hg.2⟩), rfl⟩, ⟨.inr (.inl ⟨l, hg⟩), rfl⟩,
    ⟨.inr (.inr ((⟨l, hg.1⟩, b), ⟨e, hg.2⟩, w)), rfl⟩]

theorem edges : CardLe (2 ^ u) (Edge T) (3 * c) := by
  refine ((h.generatorComponents.sum ((h.productTypes.prod (h.generatorComponents.prod h.generatorComponents)).sum
    (h.vecs.sum (h.slotWires.option.prod h.slotWires.option)))).of_surjective (f := Sum.elim .first
      (Sum.elim (fun x => .prod x.1 x.2.1 x.2.2) (Sum.elim .vec fun x => .pair x.1 x.2))) ?_).mono
    (by have := h.le; omega)
  rintro (w | ⟨ty, w, w'⟩ | b | ⟨w, w'⟩)
  exacts [⟨.inl w, rfl⟩, ⟨.inr (.inl (ty, w, w')), rfl⟩, ⟨.inr (.inr (.inl b)), rfl⟩, ⟨.inr (.inr (.inr (w, w'))), rfl⟩]

/-- The pairs of wires. -/
theorem pairs : CardLe (2 ^ u) {g // RoughPair p₀ g} (5 * unit c) := by
  refine (((h.wires p₀).option.fun (ι := Bool)).of_range (fun g a => (g a).map Subtype.val) fun g hg => ?_).mono
    (by have := h.le; have := h.le_unit; simp only [Fintype.card_bool]; omega)
  exact ⟨fun a => (g a).pmap Subtype.mk (hg a), funext fun a => by simp [Option.map_pmap]⟩

theorem roughUnknowns : CardLe (2 ^ u) {π // RoughUnknown p₀ π} (expUnknown c) := by
  refine (((h.pairs p₀).sum h.roughJuntas).of_range (Sum.elim (fun g => .pair g) fun s => .sel s) ?_).mono
    (by have := h.le; have := h.le_unit; unfold expUnknown; omega)
  rintro (g | s) hπ
  exacts [⟨.inl ⟨g, hπ⟩, rfl⟩, ⟨.inr ⟨s, hπ⟩, rfl⟩]

theorem formats : CardLe (2 ^ u) {x : BatchFormat T // RoughFormat c x} 1 :=
  h.toBounded.cardLe_formats.two_pow h.pos (h.kind.trans_eq (one_mul u).symm)

/-- The batches. -/
theorem uses : CardLe (2 ^ u) {x : Use T // RoughBatch c x} 6 :=
  (h.A.tracks.prod (h.levels.prod (h.passes.prod (h.A.slots.prod
    ((CardLe.lt h.two_le (h.ids.trans_eq (pow_one _).symm)).prod h.formats))))).of_range
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) fun x hx =>
      ⟨(x.chain, ⟨_, hx.level⟩, ⟨_, hx.pass⟩, x.slot, ⟨_, hx.id⟩, ⟨_, hx.kind⟩), rfl⟩

/-- The bins. -/
theorem targets : CardLe (2 ^ u) {y // RoughBin p₀ y} (7 * unit c) :=
  ((h.roughCarriers.prod (h.roughUnknowns p₀)).of_range (fun x => (x.1.1, x.2.1))
    fun _ hy => ⟨(⟨_, hy.1⟩, ⟨_, hy.2⟩), rfl⟩).mono (by have := h.le_unit; unfold expUnknown; omega)

/-- The headers of unknown terms. -/
theorem heads : CardLe (2 ^ u) {d // RoughHeader c p₀ d} (10 * unit c) :=
  (((h.uses.sigma fun x => ((T.L.cardLe_valid_of_le T.me h.A.passes_le h.A.card_lit_lt _).mono
      (h.wD x.1.chain _ x.2.pass))).prod ((h.targets p₀).prod (h.terms.prod h.terms))).of_range
    (fun x => ⟨x.1.1, x.2.1.1.2, x.2.1.1.1, x.1.2, x.2.2.1, x.2.2.2⟩) fun _ hd =>
      ⟨(⟨⟨_, hd.use⟩, ⟨_, hd.ka⟩⟩, ⟨_, hd.tg⟩, ⟨_, hd.be⟩, ⟨_, hd.mu⟩), rfl⟩).mono
    (by have := h.le; have := h.le_unit; omega)

end Small

end Setting

end Shift

end IndependentFactors

end Pke

import EKEM.Costs.Test.Keys
import EKEM.Costs.KeyGeneration
import EKEM.ChosenCiphertexts.Embedding.FirstCode

/-! # Step 6: the cost of making a key from four codes

The reduction first checks that the four codes are self-dual, as they are in every hybrid. -/

noncomputable section
namespace EKEM
open Complexity Matrix
set_option synthInstance.maxSize 2048

variable {α : Type} [Bits α] {s t : ℕ}

theorem Straight.ortho {C : α → Submodule F Word} (hC : Straight C s) :
    Straight (fun x => (C x).ortho) (s + 2 ^ 51) := by
  have products := (const (LinearMap.pi fun i => form (unit (V := Word) i))).applyMany hC.generators
  have checks : Straight (fun x => LinearMap.pi fun j => form.flip (EKEM.generators (C x) j)) _ :=
    .linearMap (products.then_free fun M i j => M j i)
  refine (((const ⊥).comap checks).congr fun x => Submodule.ext fun y => ?_).mono (by add_up)
  refine Iff.trans (b := C x ≤ LinearMap.ker (form y)) ?_ Submodule.mem_ortho'.symm
  conv_rhs => rw [← span_generators (C x), Submodule.span_le, Set.range_subset_iff]
  exact funext_iff

theorem isSelfDual_iff {X : Padded} : IsSelfDual X ↔ (X.map (.fst F Word F)).SelfDual ∧
    X.comap (.inr F Word F) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  constructor
  · rintro ⟨C, θ, self, rfl⟩
    refine ⟨?_, fun t h => (mem_withPad.1 h).2.trans (map_zero _)⟩
    rwa [withPad, ← Submodule.map_comp, LinearMap.fst_prod, Submodule.map_id]
  · rintro ⟨self, unique⟩
    obtain ⟨θ, pad⟩ := QuadraticSpace.exists_form_eq (asMap X)
    refine ⟨_, θ, self, Submodule.ext fun ⟨c, t⟩ => ?_⟩
    rw [mem_withPad, pad]
    exact ⟨fun h => ⟨⟨_, h, rfl⟩, (asMap_eq h unique).symm⟩,
      fun ⟨⟨⟨_, _⟩, h, (hc : _ = c)⟩, (ht : t = asMap X c)⟩ => ht ▸ hc ▸ asMap_mem h⟩

theorem Straight.isSelfDual {X : α → Padded} (hX : Straight X 0) :
    Straight (fun x => IsSelfDual (X x)) (2 ^ 51 + 2 ^ 40) :=
  (((hX.map_fst.ortho.eq hX.map_fst).and (hX.comap_inr.eq (const ⊥))).congr fun _ => propext isSelfDual_iff.symm).mono
    (by add_up)

theorem isSelfDual_of_mem_hybrid {l : Fin 3} {X : Square} (h : X ∈ (hybrid l).support) (i j : Bool) :
    IsSelfDual (X i j) := by
  simp only [hybrid, law, Law.mem_support_bind, Law.mem_support_map] at h
  obtain ⟨C, self, θ, -, s, -, rfl⟩ := h
  exact IsSelfDual.move ⟨C, _, mem_support_randomSelfDual.1 self, rfl⟩ ..

namespace Test

theorem span_basisRows_of_isSelfDual {X : Padded} (h : IsSelfDual X) : rowSpan (basisRows R X) = X :=
  let ⟨_, _, self, eq⟩ := h
  span_basisRows (eq ▸ (Submodule.finrank_map_le _ _).trans_eq (finrank_of_selfDual self))

/-- Words that span a code after `a` is applied to its second block. -/
def scrambled (a : Block →ₗ[F] Block) (X : Padded) : Rows := fun r => scrambleMap a (basisRows R X r)

theorem span_scrambled (a : Block →ₗ[F] Block) {X : Padded} (h : IsSelfDual X) :
    rowSpan (scrambled a X) = move 1 id a X := by
  conv_rhs => rw [move_eq_scramble, move_one, ← span_basisRows_of_isSelfDual h, Submodule.map_span, ← Set.range_comp]
  rfl

theorem straight_scrambled {a : α → Block →ₗ[F] Block} {X : α → Padded} (ha : Straight a s) (hX : Straight X 0) :
    Straight (fun x => scrambled (a x) (X x)) (s + 2 ^ 42) :=
  (((hX.basisRows R).pair (ha.applyMany ((hX.basisRows R).then_free fun g r => (g r).1.2.2))).then_free
    fun p r => (((p.1 r).1.1, (p.1 r).1.2.1, p.2 r), (p.1 r).2)).mono (by add_up)

def freeMap (Λ : Submodule F Block) : Block →ₗ[F] Fin w → F := (isLinear_freeCoordinates Λ).mk'

theorem straightener_apply {Λ : Submodule F Block} (self : Λ.SelfDual) (y : Block) : (straightener Λ).linear y =
    (freeMap Λ y, fun i => form y (asMap (Λ.map ((freeMap Λ).prod .id)) (Pi.single i 1))) := by
  have basis (v) : asMap (Λ.map ((freeMap Λ).prod .id)) v = Classical.epsilon fun b => b ∈ Λ ∧
      freeCoordinates Λ b = v := by
    obtain ⟨mem, eq⟩ := Classical.epsilon_spec (exists_freeCoordinates self v)
    refine asMap_eq ⟨_, mem, Prod.ext eq rfl⟩ fun v ⟨b, hb, eq⟩ => ?_
    exact (congrArg Prod.snd eq).symm.trans (eq_zero_of_freeCoordinates self hb (congrArg Prod.fst eq))
  simp only [basis]
  exact (congrFun (straightener_spec self).1 y).symm

theorem straight_freeMap : Straight freeMap (2 ^ 40) := by
  have entry (u) (j : Fin w) := (Straight.free fun P : Finset (Fin w) => j ∈ P).ite
    (.const ((unit (V := Block) u).1 j)) (.const ((unit (V := Block) u).2 j))
  have all := (Straight.vector fun u => Straight.vector (entry u)).comp
    (Straight.free fun Λ : Submodule F Block => Λ).map_fst.pivotSet
  exact .linearMap ((all.mono (t := 2 ^ 40) (by add_up)).congr fun _ => rfl)

theorem straight_straightener :
    Straight (fun Λ : {Λ : Submodule F Block // Λ.SelfDual} => (straightener Λ.1).linear) (2 ^ 47) := by
  have input := Straight.free fun Λ : {Λ : Submodule F Block // Λ.SelfDual} => Λ.1
  have free := straight_freeMap.comp input
  have basis := (input.mapSubspace (free.prodLinear (.const (LinearMap.id : Block →ₗ[F] Block)))).asMap.rows
  have products := (Straight.const (LinearMap.pi fun u => form (unit (V := Block) u))).applyMany basis
  have all := (free.rows.pair products).then_free fun p u => (p.1 u, fun i : Fin w => p.2 i u)
  replace all := all.mono (t := 2 ^ 47) (by add_up)
  refine Straight.linearMap (all.congr fun Λ => funext fun u => ?_)
  simp only [straightener_apply Λ.2, LinearMap.pi_apply, unit_vector]

/-- The matrix and the pad of a code, if it has the form of a first code. -/
theorem straight_asFirstCode :
    Straight (fun X : Padded => solution fun M : FirstCode => Admissible M.1 ∧ graph M.1 M.2 = X) (2 ^ 52) := by
  let read (X : Padded) : FirstCode := (.of fun i => (asMap (byX X) (Pi.single i 1)).1, fun i =>
    (asMap (byX X) (Pi.single i 1)).2)
  have input := Straight.free fun X : Padded => X
  have code : Straight byX _ := input.mapSubspace (.const _)
  have hread : Straight read _ := code.asMap.rows.then_free fun M =>
      (fun i : Fin R => (M i).1, fun i : Fin R => (M i).2)
  have T := Straight.free fun M : (Fin R → Fin R → F) × (Fin R → F) => M.1
  have admissible : Straight (fun M : FirstCode => Admissible M.1) _ :=
    (((T.then_free fun T (p : Fin R × Fin R) =>
      T p.2 p.1).eq ((T.then_free fun T (p : Fin R × Fin R) => T p.1 p.2).map (-·))).and
      ((T.then_free fun T (i j : Fin w) => T (i.natAdd _) (j.natAdd _)).eq (.const 0))).congr fun M => propext <|
      and_congr ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p =>
        congrFun₂ h p.1 p.2⟩ ⟨congrFun₂, funext₂⟩
  obtain ⟨rows, cost, spans⟩ := straight_graph
  exact (hread.solution ((admissible.comp hread).and (((cost.comp hread).span.congr fun _ => spans _).eq input))
    fun X M h => by simp only [read, ← h.2, asMap_byX]; rfl).mono (by add_up)

open Classical in
/-- The embedding, with a check of its input. -/
def checkedEmbed (seed : List Bool) (X : Square) : Option Embedded :=
  if ∀ i j, IsSelfDual (X i j) then embed seed X else none

open Classical in
/-- The same, with the two lower codes as rows. -/
def embedRows (seed : List Bool) (X : Square) : Option (FirstCode × PublicKey × Rows × Rows) :=
  let b := (straightener (corner (X false false))).linear
  if ∀ i j, IsSelfDual (X i j) then
    (solution fun M : FirstCode => Admissible M.1 ∧ graph M.1 M.2 = move 1 id b (X false false)).bind fun M =>
      (makeKey seed (X false true) 1).map fun sk => (M, sk.pk, scrambled b (X true false), scrambled sk.a (X true true))
  else none

theorem selfDual_corner {X : Padded} (h : IsSelfDual X) : (corner X).SelfDual :=
  Embedding.isFrame_cornerFrame.selfDual_red (isSelfDual_iff.1 h).1

abbrev Checked : Type := {X : Square // ∀ i j, IsSelfDual (X i j)}

theorem straight_embedRows {seed : List Bool} (length : seed.length = 512) : Straight (embedRows seed) (2 ^ 55) := by
  have check (i j) := (Straight.free fun X : Square => X i j).isSelfDual
  have all : Straight (fun X : Square => ∀ i j, IsSelfDual (X i j)) _ :=
    (((check false false).and (check false true)).and ((check true false).and (check true true))).congr
      fun _ => by simp only [Bool.forall_bool]
  have code (i j) := (Straight.free (fun X : Checked => X.1) (isProj_val .id)).then_free (· i j)
  have Λ : Straight (fun X : Checked => corner (X.1 false false)) (2 ^ 51) :=
    (((code false false).map_fst.comap (.const cornerFrame)).map_fst.mono (t := 2 ^ 51) (by add_up) :)
  have b : Straight (fun X : Checked => (straightener (corner (X.1 false false))).linear) _ :=
    (straight_straightener.comp (Λ.subtype fun X => selfDual_corner (X.2 false false)) :)
  have first := straight_asFirstCode.comp ((straight_scrambled b (code false false)).span.congr
    fun X => span_scrambled _ (X.2 false false))
  have key := (Straight.makeKey ((StraightString.const seed).cast length le_rfl) ((code false true).basisRows R)
    fun X => (span_basisRows_of_isSelfDual (X.2 _ _)).symm ▸ X.2 false true).congr
    fun X => congrArg (makeKey seed · 1) (span_basisRows_of_isSelfDual (X.2 false true))
  have parts := Straight.free fun p : (Padded × Rows) × FirstCode × SecretKey => p
  have last := (parts.then_free (·.2.1)).pair <| (parts.then_free (·.2.2.pk)).pair <| (parts.then_free (·.1.2)).pair <|
    straight_scrambled (parts.then_free (·.2.2.a)) (parts.then_free (·.1.1))
  have lower := (code true true).pair (straight_scrambled b (code true false))
  have := (first.pair key).optionPair.optionMap
    (f := fun X p => (p.1, p.2.pk, scrambled (straightener (corner (X.1 false false))).linear (X.1 true false),
      scrambled p.2.a (X.1 true true))) (last.comp ((lower.comp straight_argument).pair straight_result))
  refine (all.guard (fun X bad => ite_eq_right bad) (this.congr fun X => Eq.trans ?_ (ite_eq_left X.2).symm)).mono
    (by add_up [len_secretKey, len_publicKey])
  simp only [Option.map_bind, Function.comp_def, Option.map_map]

theorem straight_embed {seed : List Bool} (length : seed.length = 512) :
    ∃ g : Square → Option (FirstCode × Key), Straight g (2 ^ 55) ∧
      ∀ X, (g X).map (fun e => ⟨e.1, e.2.1.1, rowSpan e.2.2.1.1, rowSpan e.2.2.2.1⟩) = checkedEmbed seed X := by
  have good (X v) (h : embedRows seed X = some v) :
      v.2.1.Valid ∧ IsSelfDual (rowSpan v.2.2.1) ∧ IsSelfDual (rowSpan v.2.2.2) := by
    simp only [embedRows, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨self, M, -, sk, made, rfl⟩ := h
    simp only [span_scrambled _ (self _ _)]
    have valid := (makeKey_spec made).1
    exact ⟨valid.pk, (self _ _).move 1 1 (straightener _), (self _ _).move 1 1 valid.toIsometry⟩
  let pack (v : FirstCode × PublicKey × Rows × Rows)
    (h : v.2.1.Valid ∧ IsSelfDual (rowSpan v.2.2.1) ∧ IsSelfDual (rowSpan v.2.2.2)) : FirstCode × Key :=
    (v.1, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩)
  have same (o : Option _) (h) (j) : bit j (o.pmap pack h) =
      bit (α := Option (FirstCode × PublicKey × Rows × Rows)) j o := by
    obtain _ | _ | _ | _ | _ := j <;> cases o <;> rfl
  refine ⟨fun X => (embedRows seed X).pmap pack (good X), ?_, fun X => ?_⟩
  · obtain ⟨s, le, S, hS, out⟩ := straight_embedRows length
    exact ⟨s, le, S, hS, fun j => by simp only [same]; exact out j⟩
  · simp only [Option.map_pmap, pack, Option.pmap_eq_map]
    simp only [embedRows, checkedEmbed]
    split_ifs with self
    · simp only [Option.map_bind, Function.comp_def, Option.map_map, span_scrambled _ (self _ _), embed,
        (straightener_spec (selfDual_corner (self _ _))).1]
      rfl
    · rfl

end Test
end EKEM

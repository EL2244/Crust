import EitherKEM.Definitions.LWEComponent
import ShannonKEM.Hashing.Dependence
import Shared.Probability.Part
import Shared.Probability.Basic
/-!
# Regions of the hash function

The scheme reads parts of the hash function as functions of their own, such as the one that maps a salt and a message to
a pre-key. We call such a part a *region*. In a random oracle, a region holds a random function that is independent of
the rest, and each hash query sees its value at one input at most.
-/
noncomputable section
namespace EitherKEM
open Function ShannonKEM.KEM
open ShannonKEM (Bits)
open Params (useOf Agree)

/-- A part of the hash function that is read as a function from `α` to strings with the positions `κ`.
Bit `k` of the value at `a` is the bit `position k` of the answer to `query a k`. -/
structure Region (P : Params) (α κ : Type) where
  query : α → κ → Bits P.HashInput
  position : κ → Fin 1088
  /-- The first byte of all these queries. -/
  domain : ℕ
  useOf_query : ∀ a k, useOf (query a k) = domain
  same_input : ∀ {a a' k k'}, query a k = query a' k' → a = a'
  same_bit : ∀ {a k k'}, query a k = query a k' → position k = position k' → k = k'

namespace Region
variable {P : Params} {α β κ μ : Type} (R : Region P α κ) (H : P.Hash) (F G : α → Bits κ)

/-- The function that the region holds. -/
def read (a : α) : Bits κ := fun k => H (R.query a k) (R.position k)

/-- Where a bit of the region lies. -/
def cell (p : α × κ) : Bits P.HashInput × Fin 1088 := (R.query p.1 p.2, R.position p.2)

theorem cell_injective : Injective R.cell := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ same
  obtain ⟨query, position⟩ := Prod.mk.inj same
  obtain rfl : a = a' := R.same_input query
  rw [show k = k' from R.same_bit query position]

/-- The hash function `H`, changed so that the region holds `F`. -/
def write : P.Hash := fun q o => extend R.cell (uncurry F) (uncurry H) (q, o)

/-- The hash query `q` sees some of the value at `a`. -/
def Sees (q : Bits P.HashInput) (a : α) : Prop := ∃ k, R.query a k = q

variable {R} in
theorem Sees.unique {q a a'} (h : R.Sees q a) (h' : R.Sees q a') : a = a' :=
  R.same_input (h.choose_spec.trans h'.choose_spec.symm)

theorem write_inside (a k) : R.write H F (R.query a k) (R.position k) = F a k :=
  R.cell_injective.extend_apply (uncurry F) (uncurry H) (a, k)

theorem write_outside {q o} (outside : ∀ a k, R.query a k = q → R.position k ≠ o) : R.write H F q o = H q o :=
  extend_apply' (uncurry F) (uncurry H) (q, o) fun ⟨p, same⟩ =>
    outside p.1 p.2 (Prod.mk.inj same).1 (Prod.mk.inj same).2

/-- A bit of the hash function lies inside the region or outside it. -/
theorem inside_or_outside (q o) :
    (∃ a k, R.query a k = q ∧ R.position k = o) ∨ ∀ a k, R.query a k = q → R.position k ≠ o :=
  (Classical.em _).imp_right fun none a k query position => none ⟨a, k, query, position⟩

@[simp] theorem read_write : R.read (R.write H F) = F := funext fun a => funext (R.write_inside H F a)

@[simp] theorem write_read : R.write H (R.read H) = H := by
  funext q o
  obtain ⟨a, k, rfl, rfl⟩ | outside := R.inside_or_outside q o
  exacts [R.write_inside .., R.write_outside _ _ outside]

@[simp] theorem write_write : R.write (R.write H F) G = R.write H G := by
  funext q o
  obtain ⟨a, k, rfl, rfl⟩ | outside := R.inside_or_outside q o
  · simp only [write_inside]
  · simp only [R.write_outside _ _ outside]

variable {F G} in
/-- A hash query depends only on the value that it sees. -/
theorem write_congr {q} (same : ∀ a, R.Sees q a → F a = G a) : R.write H F q = R.write H G q := by
  funext o
  obtain ⟨a, k, rfl, rfl⟩ | outside := R.inside_or_outside q o
  · simp only [write_inside, same a ⟨k, rfl⟩]
  · simp only [R.write_outside _ _ outside]

/-- The other domains do not change. -/
theorem agree_write {use : ℕ} (other : use ≠ R.domain) : Agree use (R.write H F) H := fun q hq =>
  funext fun _ => R.write_outside H F fun a k query _ => other (by rw [← hq, ← query, R.useOf_query])

variable {H} in
theorem read_congr {H' : P.Hash} (agree : Agree R.domain H H') : R.read H = R.read H' :=
  funext fun a => funext fun k => congrFun (agree _ (R.useOf_query a k)) _

/-- Regions in different domains may be written in either order. -/
theorem write_comm (R' : Region P β μ) (apart : R.domain ≠ R'.domain) (H F G) :
    R'.write (R.write H F) G = R.write (R'.write H G) F := by
  funext q o
  obtain ⟨a, k, rfl, rfl⟩ | outside := R.inside_or_outside q o
  · rw [R'.agree_write _ G apart _ (R.useOf_query a k), R.write_inside, R.write_inside]
  rw [R.write_outside _ _ outside]
  obtain ⟨b, k, rfl, rfl⟩ | outside' := R'.inside_or_outside q o
  · rw [R'.write_inside, R'.write_inside]
  · rw [R'.write_outside _ _ outside', R'.write_outside _ _ outside', R.write_outside _ _ outside]

theorem isPart : IsPart R.read R.write :=
  ⟨fun _ _ => by simp, fun _ => by simp, fun _ _ _ => by simp⟩

/-- **In a random oracle, a region may be drawn last.** -/
theorem ex_write [Finite α] [Finite κ] (φ : P.Hash → ℝ) :
    (unif P.Hash).ex φ = (unif P.Hash).ex fun H => (unif (α → Bits κ)).ex fun F => φ (R.write H F) :=
  congrArg (·.ex φ) (R.isPart.law_eq id)

/-- The part of a region at some of its inputs. -/
def comap (e : β → α) (distinct : Injective e) : Region P β κ where
  query b := R.query (e b)
  position := R.position
  domain := R.domain
  useOf_query _ := R.useOf_query _
  same_input same := distinct (R.same_input same)
  same_bit := R.same_bit

@[simp] theorem read_comap (e : β → α) (distinct : Injective e) (b : β) :
    (R.comap e distinct).read H b = R.read H (e b) := rfl

/-- The part of a region that holds some of the bits of each value. -/
def restrict (e : μ → κ) (distinct : Injective e) : Region P α μ where
  query a m := R.query a (e m)
  position m := R.position (e m)
  domain := R.domain
  useOf_query _ _ := R.useOf_query _ _
  same_input := R.same_input
  same_bit query position := distinct (R.same_bit query position)

@[simp] theorem read_restrict (e : μ → κ) (distinct : Injective e) (a : α) :
    (R.restrict e distinct).read H a = R.read H a ∘ e := rfl

/-- Writing at some inputs keeps the values at the others. -/
theorem write_comap (e : β → α) (distinct : Injective e) (F : β → Bits κ) :
    (R.comap e distinct).write H F = R.write H (extend e F (R.read H)) := by
  funext q o
  obtain ⟨b, k, rfl, rfl⟩ | outside := (R.comap e distinct).inside_or_outside q o
  · exact (write_inside ..).trans ((R.write_inside H _ (e b) k).trans (by rw [distinct.extend_apply])).symm
  rw [write_outside _ _ _ outside]
  obtain ⟨a, k, rfl, rfl⟩ | beyond := R.inside_or_outside q o
  · rw [write_inside, extend_apply' _ _ _ fun ⟨b, same⟩ => outside b k (congrArg (R.query · k) same) rfl]
    rfl
  · rw [R.write_outside _ _ beyond]

/-- Writing some bits keeps the others. -/
theorem write_restrict (e : μ → κ) (distinct : Injective e) (F : α → Bits μ) :
    (R.restrict e distinct).write H F = R.write H fun a => extend e (F a) (R.read H a) := by
  funext q o
  obtain ⟨a, m, rfl, rfl⟩ | outside := (R.restrict e distinct).inside_or_outside q o
  · exact (write_inside ..).trans ((R.write_inside H _ a (e m)).trans (distinct.extend_apply ..)).symm
  rw [write_outside _ _ _ outside]
  obtain ⟨a, k, rfl, rfl⟩ | beyond := R.inside_or_outside q o
  · rw [write_inside, extend_apply' _ _ _ fun ⟨m, same⟩ =>
      outside a m (congrArg (R.query a) same) (congrArg R.position same)]
    rfl
  · rw [R.write_outside _ _ beyond]

end Region
end EitherKEM

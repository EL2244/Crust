import KeysThatCompose.Derivations.Rules
import Shared.Algebra.Groups.Subgroups

/-!
# Triples of points, and the rule of conjugation (Lemma 7.2)

The rules that take several rounds pass through literals about `G²` acting on pairs of points, or `G³` on triples. So
that all literals can stand in one line, we work with triples throughout, and repeat a point where fewer are needed.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity
open Subgroup (normalizer)
open scoped commutatorElement

abbrev Triple (X : Type) : Type := Fin 3 → X

variable {G X S : Type}

/-- One point as a triple. -/
def thrice (x : X) : Triple X := fun _ => x

/-- Two points as a triple. -/
def couple (x y : X) : Triple X := fun i => if i = 0 then x else y

/-- A literal about single points, as a literal about triples. -/
def Literal.lift (P : Literal G) : Literal (Triple G) := ⟨P.mask.map thrice, fun b => thrice (P.side b)⟩

/-- An inference about single points, as an inference about triples. -/
def Inference.lift (I : Inference G X S) : Inference (Triple G) (Triple X) S where
  either := I.either
  slots := I.slots
  mask := I.mask.map thrice
  pair p q τ j := thrice (I.pair (p · 0) (q · 0) τ j)
  slot h := I.slot (h 0)
  undo h := thrice (I.undo (h 0))

variable [Group G] [MulAction G X] {x : X}

theorem thrice_smul_thrice (g : G) (x : X) : thrice g • thrice x = thrice (g • x) := rfl

theorem couple_smul_couple (g h : G) (x y : X) : couple g h • couple x y = couple (g • x) (h • y) :=
  funext fun i => by by_cases h : i = 0 <;> simp [couple, h]

theorem couple_smul_thrice (g h : G) (x : X) : couple g h • thrice x = couple (g • x) (h • x) :=
  funext fun i => by by_cases h : i = 0 <;> simp [couple, thrice, h]

/-! ## Lifting to triples -/

theorem IsMask.lift {mask : Law G} (h : IsMask mask) : IsMask (mask.map thrice) := by
  intro g hg
  obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hg
  exact congrArg (·.map thrice) (h g mem)

theorem Masked.lift {mask : Law G} {y : X} (h : Masked mask x y) : Masked (mask.map thrice) (thrice x) (thrice y) :=
  let ⟨g, hg, eq⟩ := h
  ⟨thrice g, Law.mem_support_map.2 ⟨g, hg, rfl⟩, congrArg thrice eq⟩

theorem Literal.HeldBy.of_lift {P : Literal G} {p : F2 → Triple X} {v : F2} (h : P.lift.HeldBy (thrice x) p v) :
    P.HeldBy x (p · 0) v := fun j => by
  obtain ⟨g, hg, eq⟩ := h j
  obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hg
  exact ⟨g, mem, congrFun eq 0⟩

theorem Inference.Valid.lift {I : Inference G X S} {P Q : Literal G} {R : S → Literal G} (h : I.Valid x P Q R) :
    I.lift.Valid (thrice x) P.lift Q.lift fun τ => (R τ).lift where
  mask := h.mask.lift
  nonempty := h.nonempty
  permutes g hg := by
    obtain ⟨g, mem, rfl⟩ := Law.mem_support_map.1 hg
    exact h.permutes g mem
  dummy u hu _ _ hp hq := (h.dummy u hu _ _ hp.of_lift hq.of_lift).imp fun _ hτ => ⟨hτ.1, hτ.2.lift⟩
  real u hu p q hp hq g hg eq τ hτ k hk j := by
    obtain ⟨g, own, rfl⟩ := Law.mem_support_map.1 hg
    obtain ⟨k, fresh, rfl⟩ := Law.mem_support_map.1 hk
    exact Masked.lift (h.real u hu _ _ hp.of_lift hq.of_lift g own (congrFun eq 0) τ hτ k fresh j)

/-!
## Conjugate

From "a symmetry lies in `N c`" and "a symmetry lies in `H w`" infer "a symmetry lies in `H c⁻¹ w c`". The first round
reads both premises as literals about pairs and chains them. The second takes the pair apart.
-/

/-- The masks `(n, k * n)`, for `n` from `N` and `k` from `H`. -/
def pairedMask (N H : Law G) : Law (Triple G) := N.bind fun n => H.map fun k => couple n (k * n)

/-- The literal between the two rounds: `(x, x)` and `(c • x, d • x)` look alike under paired masks. -/
def Literal.paired (N H : Law G) (c d : G) : Literal (Triple G) :=
  ⟨pairedMask N H, fun b => if b = 0 then couple 1 1 else couple c d⟩

def Inference.pairUp (x : X) (N H : Law G) (w : G) : Inference (Triple G) (Triple X) (Option S) :=
  .single 0 (pairedMask N H) (fun _ q => couple x (q 1 0)) (fun p _ => couple (p 0 0) (w • p 0 0)) fun _ => 1

def Inference.unpair (H : Law G) (c : G) : Inference (Triple G) (Triple X) (Option S) :=
  .single 0 (H.map thrice) (fun _ q => thrice (q 0 0)) (fun _ q => thrice (q 0 1)) fun h => thrice (h 0 * c)⁻¹

variable [Finite G] {N H : Subgroup G} {c d w : G}

theorem mem_support_pairedMask {g : Triple G} :
    g ∈ (pairedMask (uniformIn N) (uniformIn H)).support ↔ ∃ n ∈ N, ∃ k ∈ H, couple n (k * n) = g := by
  simp [pairedMask]

theorem isMask_pairedMask (normal : N ≤ normalizer H) : IsMask (pairedMask (uniformIn N) (uniformIn H)) := by
  intro g hg
  obtain ⟨n₀, hn₀, k₀, hk₀, rfl⟩ := mem_support_pairedMask.1 hg
  conv_rhs => rw [pairedMask, ← isMask_uniformIn N n₀ (by simpa), Law.map_bind]
  rw [pairedMask, Law.bind_map]
  refine Law.bind_congr_support _ fun n hn => ?_
  have conj := (Subgroup.mem_normalizer_iff.1 (normal (mem_support_uniformIn.1 hn)) k₀).1 hk₀
  conv_rhs => rw [← isMask_uniformIn H _ (mem_support_uniformIn.2 conj), Law.map_map]
  exact (uniformIn H).map_congr fun k => (couple_smul_couple n (k * n) n₀ (k₀ * n₀)).trans (by simp [mul_assoc])

theorem Inference.valid_pairUp (normal : N ≤ normalizer H) (commute : ∀ g ∈ N, ⁅g, w⁆ ∈ H) (c : G) :
    (pairUp (S := S) x (uniformIn N) (uniformIn H) w).Valid (thrice x) (Literal.of N 1 c).lift (Literal.of H 1 w).lift
      fun _ => .paired (uniformIn N) (uniformIn H) c (w * c) := by
  have first {y z : X} (h : Masked (uniformIn H) y z) :
      Masked (pairedMask (uniformIn N) (uniformIn H)) (couple x y) (couple x z) := by
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨_, mem_support_pairedMask.2 ⟨1, N.one_mem, k, by simpa using hk, rfl⟩, by simp [couple_smul_couple]⟩
  have second {y z : X} (h : Masked (uniformIn N) y z) :
      Masked (pairedMask (uniformIn N) (uniformIn H)) (couple y (w • y)) (couple z (w • z)) := by
    obtain ⟨n, hn, rfl⟩ := h
    replace hn := mem_support_uniformIn.1 hn
    exact ⟨_, mem_support_pairedMask.2 ⟨n, hn, _, H.inv_mem (commute n hn), rfl⟩,
      by simp [couple_smul_couple, commutatorElement_def, mul_smul]⟩
  refine valid_through (R := .paired (uniformIn N) (uniformIn H) c (w * c)) (isMask_pairedMask normal)
    (couple x (w • x)) (fun p q hp hq => ⟨first (hq.of_lift 1), ?_⟩) fun p q hp hq => ⟨?_, ?_⟩
  · simpa [Literal.paired] using second (y := (1 : G) • x) (hp.of_lift 0)
  · simpa [Literal.HasType, Literal.paired, couple_smul_thrice] using first (y := (1 : G) • x) (hq.of_lift 1)
  · simpa [Literal.HasType, Literal.paired, couple_smul_thrice, mul_smul] using second (y := c • x) (hp.of_lift 0)

theorem Inference.valid_unpair (normal : N ≤ normalizer H) (hc : c ∈ normalizer H) (d : G) {P : Literal (Triple G)} :
    (unpair (S := S) (uniformIn H) c).Valid (thrice x) P (.paired (uniformIn N) (uniformIn H) c d)
      fun _ => (Literal.of H 1 (c⁻¹ * d)).lift := by
  refine valid_single (isMask_uniformIn H).lift (fun _ q _ hq => ?_) fun _ q _ _ h hh eq k' hk' => ?_
  · obtain ⟨h, hh, eq⟩ := hq 0
    obtain ⟨n, -, k, hk, rfl⟩ := mem_support_pairedMask.1 hh
    exact Masked.lift ⟨k, mem_support_uniformIn.2 hk, by simp [eq, Literal.paired, couple, thrice, mul_smul]⟩
  · obtain ⟨n, hn, k, hk, rfl⟩ := mem_support_pairedMask.1 hh
    obtain ⟨k', fresh, rfl⟩ := Law.mem_support_map.1 hk'
    rw [mem_support_uniformIn] at fresh
    have conj {g : G} (hg : g ∈ H) : (n * c)⁻¹ * g * (n * c)⁻¹⁻¹ ∈ (uniformIn H).support :=
      mem_support_uniformIn.2 ((Subgroup.mem_normalizer_iff.1 (inv_mem (mul_mem (normal hn) hc)) g).1 hg)
    simp only [Literal.HasType, Literal.lift, thrice_smul_thrice]
    exact ⟨.lift ⟨_, conj fresh, by simp [eq, Literal.of, Literal.paired, couple, thrice, mul_smul]⟩,
      .lift ⟨_, conj (H.mul_mem fresh hk), by simp [eq, Literal.of, Literal.paired, couple, thrice, mul_smul]⟩⟩

end KeysThatCompose.Derivations

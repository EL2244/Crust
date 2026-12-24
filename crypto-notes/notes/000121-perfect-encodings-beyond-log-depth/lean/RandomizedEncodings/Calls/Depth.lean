import RandomizedEncodings.Labels.Definitions
import Shared.Complexity.Math.F2

/-! # Rules for depth

A sum of `2 ^ k` terms adds `k` to the depth, and a choice by `p` address bits adds `2 p`. Every bound on the depth of
an encoder or a decoder comes from these two rules. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

variable {X X' ι κ μ : Type} {S S' : Set (X → F2)} {d e k : ℕ} {f g : X → F2}

namespace HasDepth

theorem mono (h : HasDepth S d f) (hde : d ≤ e) : HasDepth S e f := by
  induction h generalizing e with
  | input hf => exact .input hf
  | const c => exact .const c
  | gate op _ _ ihf ihg =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact .gate op (ihf (by omega)) (ihg (by omega))

theorem congr (h : HasDepth S d f) (e : ∀ x, g x = f x) : HasDepth S d g := (funext e : g = f) ▸ h

/-- Depths add when circuits are substituted for the inputs of a circuit. -/
theorem subst {T : Set (X' → F2)} (h : HasDepth S d f) (π : X' → X) (hS : ∀ w ∈ S, HasDepth T e fun x => w (π x)) :
    HasDepth T (e + d) fun x => f (π x) := by
  induction h with
  | input hf => exact (hS _ hf).mono (by omega)
  | const c => exact .const c
  | gate op _ _ ihf ihg => exact .gate op ihf ihg

theorem trans (h : HasDepth S d f) (hS : ∀ w ∈ S, HasDepth S' e w) : HasDepth S' (e + d) f := h.subst id hS

theorem of_subset (h : HasDepth S d f) (hS : S ⊆ S') : HasDepth S' d f :=
  (h.trans (e := 0) fun _ hw => .input (hS hw)).mono (by omega)

theorem add (hf : HasDepth S d f) (hg : HasDepth S d g) : HasDepth S (d + 1) fun x => f x + g x := .gate _ hf hg

theorem mul (hf : HasDepth S d f) (hg : HasDepth S d g) : HasDepth S (d + 1) fun x => f x * g x := .gate _ hf hg

theorem const_mul (c : F2) (hf : HasDepth S d f) : HasDepth S d fun x => c * f x := by
  rcases F2.eq_zero_or_one c with rfl | rfl
  · exact (const 0).congr fun _ => zero_mul _
  · exact hf.congr fun _ => one_mul _

end HasDepth

/-- A set of at most `2 ^ (k + 1)` elements splits into two sets of at most `2 ^ k`. -/
theorem exists_half [DecidableEq ι] {s : Finset ι} (hs : #s ≤ 2 ^ (k + 1)) :
    ∃ t ⊆ s, #t ≤ 2 ^ k ∧ #(s \ t) ≤ 2 ^ k := by
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (min_le_left #s (2 ^ k))
  have := card_sdiff_add_card_eq_card hts
  exact ⟨t, hts, by omega, by omega⟩

namespace HasDepth

theorem sum {s : Finset ι} {f : ι → X → F2} (hs : #s ≤ 2 ^ k) (h : ∀ i ∈ s, HasDepth S d (f i)) :
    HasDepth S (d + k) fun x => ∑ i ∈ s, f i x := by
  classical
  induction k generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact const 0
    · obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm hs hne.card_pos)
      simpa using h i (by simp)
  | succ k ih =>
    obtain ⟨t, hts, ht, ht'⟩ := exists_half hs
    exact ((ih ht' fun i hi => h i (sdiff_subset hi)).add (ih ht fun i hi => h i (hts hi))).congr
      fun x => (sum_sdiff hts).symm

theorem sum_univ [Fintype ι] {f : ι → X → F2} (hι : Fintype.card ι ≤ 2 ^ k) (h : ∀ i, HasDepth S d (f i)) :
    HasDepth S (d + k) fun x => ∑ i, f i x := sum hι fun i _ => h i

theorem of_mem_span [Fintype ι] {v : ι → X → F2} (hf : f ∈ Submodule.span F2 (Set.range v))
    (hι : Fintype.card ι ≤ 2 ^ k) (h : ∀ i, HasDepth S d (v i)) : HasDepth S (d + k) f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hf
  exact (sum_univ hι fun i => (h i).const_mul (c i)).congr fun x => by simp [Finset.sum_apply]

/-- Choosing between two quantities by one bit. -/
theorem select_bit {b : X → F2} {f : F2 → X → F2} (hb : HasDepth S d b) (hf : ∀ c, HasDepth S d (f c)) :
    HasDepth S (d + 2) fun x => f (b x) x :=
  ((hb.mul (hf 1)).add (gate (fun u v => (u + 1) * v) hb (hf 0))).congr fun x =>
    (by decide : ∀ (g : F2 → F2) c, g c = c * g 1 + (c + 1) * g 0) (f · x) (b x)

/-- Choosing among many quantities by an address of at most `p` bits. -/
theorem select {P : Type} [Finite P] {p : ℕ} (hP : Nat.card P ≤ p) {address : X → P → F2} {f : (P → F2) → X → F2}
    (ha : ∀ l, HasDepth S d fun x => address x l) (hf : ∀ t, HasDepth S d (f t)) :
    HasDepth S (d + 2 * p) fun x => f (address x) x := by
  classical
  have := Fintype.ofFinite P
  have partly (s : Finset P) : ∀ t : P → F2, HasDepth S (d + 2 * #s) fun x => f (s.piecewise (address x) t) x := by
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | insert l s hl ih =>
      intro t
      rw [card_insert_of_notMem hl]
      refine (select_bit ((ha l).mono (Nat.le_add_right _ _)) fun c => ih (Function.update t l c)).congr fun x => ?_
      rw [piecewise_insert, update_piecewise_of_notMem _ _ _ hl]
  rw [Nat.card_eq_fintype_card] at hP
  exact ((partly univ 0).congr fun x => by simp).mono (by rw [card_univ]; omega)

/-- The top `e` layers of a formula read at most `2 ^ e` quantities from the layers below. -/
theorem exists_cut (h : HasDepth S (d + e) f) :
    ∃ V : Finset (X → F2), #V ≤ 2 ^ e ∧ (∀ v ∈ V, HasDepth S d v) ∧ HasDepth ↑V e f := by
  classical
  induction e generalizing f with
  | zero => exact ⟨{f}, by simp, by simpa using h, .input (by simp)⟩
  | succ e ih =>
    cases h with
    | input hf => exact ⟨{f}, by simpa using Nat.one_le_two_pow, by simpa using input hf, .input (by simp)⟩
    | const c => exact ⟨∅, by simp, by simp, .const c⟩
    | gate op hf hg =>
      obtain ⟨U, hU, hUS, hfU⟩ := ih hf
      obtain ⟨V, hV, hVS, hgV⟩ := ih hg
      exact ⟨U ∪ V, (card_union_le _ _).trans (by omega), fun v hv => (mem_union.1 hv).elim (hUS v) (hVS v),
        .gate op (hfU.of_subset (by simp)) (hgV.of_subset (by simp))⟩

/-- The same for a set of formulas. -/
theorem exists_layer {O : Finset (X → F2)} (h : ∀ f ∈ O, HasDepth S (d + e) f) :
    ∃ V : Finset (X → F2), #V ≤ #O * 2 ^ e ∧ (∀ v ∈ V, HasDepth S d v) ∧ ∀ f ∈ O, HasDepth ↑V e f := by
  classical
  choose! V hcard hS hV using fun f hf => (h f hf).exists_cut
  refine ⟨O.biUnion V, card_biUnion_le_card_mul O V _ hcard, fun v hv => ?_, fun f hf =>
    (hV f hf).of_subset (coe_subset.2 (subset_biUnion_of_mem V hf))⟩
  obtain ⟨f, hf, hv⟩ := mem_biUnion.1 hv
  exact hS f hf v hv

end HasDepth

/-- Each output of `F` has depth at most `d` in the inputs. -/
def HasMapDepth (F : (ι → F2) → κ → F2) (d : ℕ) : Prop :=
  ∀ j, HasDepth (Set.range fun i (x : ι → F2) => x i) d fun x => F x j

theorem HasDepth.coord (i : ι) : HasDepth (Set.range fun i (x : ι → F2) => x i) d fun x => x i := .input ⟨i, rfl⟩

namespace HasMapDepth

variable {F : (ι → F2) → κ → F2}

theorem mono (h : HasMapDepth F d) (hde : d ≤ e) : HasMapDepth F e := fun j => (h j).mono hde

theorem apply (h : HasMapDepth F d) {a : X → ι → F2} (ha : ∀ i, HasDepth S e fun x => a x i) (j : κ) :
    HasDepth S (e + d) fun x => F (a x) j := (h j).subst a (Set.forall_mem_range.2 ha)

theorem comp {G : (μ → F2) → ι → F2} (hF : HasMapDepth F d) (hG : HasMapDepth G e) :
    HasMapDepth (fun x => F (G x)) (e + d) := hF.apply hG

/-- A linear map in at most `2 ^ k` bits has depth `k`. -/
theorem of_linear [Finite ι] (L : (ι → F2) →ₗ[F2] κ → F2) (hι : Nat.card ι ≤ 2 ^ k) : HasMapDepth L k := fun j => by
  classical
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at hι
  refine ((HasDepth.sum_univ (d := 0) hι fun i => (HasDepth.coord i).const_mul (L (Pi.single i 1) j)).congr
    fun x => ?_).mono (by omega)
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

end HasMapDepth

end RandomizedEncodings

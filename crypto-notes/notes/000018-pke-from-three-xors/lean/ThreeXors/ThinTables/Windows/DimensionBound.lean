import ThreeXors.Pads.Tree.SplittingCondition
import Foundations.Math.Span

/-! # Thin codes have small dimension

Lemma 18.4(d). For tables of length Z, the space `Bl W` has dimension Z/2^|W|. A system with N literals has at most 3(N
+ 1)^κ sets that are κ-basic. So if each of them has w coordinates, then U_κ has dimension at most 3(N + 1)^κ Z/2^w
(`Meets.finrank_space_le`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

variable {Nd : Type} {C : Codes}

/-- A literal corresponds to its kind together with its arguments. -/
def Lit.equivSum : Lit Nd C ≃
    Nd ⊕ Bool × C.Region × C.Area × C.Chunk ⊕ Bool × C.Plain ⊕ Bool × C.Part × C.Cell where
  toFun
    | .node ν => .inl ν
    | .reg s c j a => .inr (.inl (s, c, j, a))
    | .plain s y => .inr (.inr (.inl (s, y)))
    | .part s p i => .inr (.inr (.inr (s, p, i)))
  invFun
    | .inl ν => .node ν
    | .inr (.inl (s, c, j, a)) => .reg s c j a
    | .inr (.inr (.inl (s, y))) => .plain s y
    | .inr (.inr (.inr (s, p, i))) => .part s p i
  left_inv l := by cases l <;> rfl
  right_inv l := by rcases l with _ | _ | _ | _ <;> rfl

instance [Finite Nd] : Finite (Lit Nd C) := .of_equiv _ Lit.equivSum.symm

noncomputable instance [Finite Nd] : Fintype (Lit Nd C) := .ofFinite _

/-- The number of literals is 2^O(u) for a small signature and at most 2^u nodes. A form of the second claim of Lemma
18.4(d), which allows 2^(Nu) bipartitions. -/
theorem card_lit_lt [Fintype Nd] {m N u : ℕ} (h : C.Small m N u) (hNd : Fintype.card Nd ≤ 2 ^ u) (hm : m ≤ 2 ^ u)
    (hu : 3 ≤ u) : Fintype.card (Lit Nd C) + 1 ≤ 2 ^ ((N + 4) * u) := by
  -- Apart from the sign, each of the four kinds has at most 2^((N + 3)u) literals.
  have le (e : ℕ) (he : e ≤ N + 3) : 2 ^ (e * u) ≤ 2 ^ ((N + 3) * u) := by gcongr
  have reg : Fintype.card C.Region * (Fintype.card C.Area * Fintype.card C.Chunk) ≤ 2 ^ (3 * u) :=
    (Nat.mul_le_mul h.region (Nat.mul_le_mul (h.area.trans hm) h.chunk)).trans_eq (by ring)
  have part : Fintype.card C.Part * Fintype.card C.Cell ≤ 2 ^ (2 * u) :=
    (Nat.mul_le_mul h.part (h.cell.le.trans hm)).trans_eq (by ring)
  have node : Fintype.card Nd ≤ 2 ^ (1 * u) := by rwa [one_mul]
  calc Fintype.card (Lit Nd C) + 1
    _ ≤ 2 ^ 3 * 2 ^ ((N + 3) * u) := by
      have := node.trans (le 1 (by omega))
      have := reg.trans (le 3 (by omega))
      have := h.plain.trans (le N (by omega))
      have := part.trans (le 2 (by omega))
      have := Nat.two_pow_pos ((N + 3) * u)
      simp only [Fintype.card_congr Lit.equivSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      omega
    _ ≤ 2 ^ u * 2 ^ ((N + 3) * u) := by gcongr
    _ = 2 ^ ((N + 4) * u) := by ring

/-- A set with N elements has at most (N + 1)^k subsets of size at most k (Lemma 12.15(c)). This counts the short
terms. -/
theorem card_filter_card_le {α : Type} [Fintype α] (k : ℕ) :
    #{L : Finset α | #L ≤ k} ≤ (Fintype.card α + 1) ^ k :=
  card_le_pow_of_injOn id Function.injective_id.injOn (fun _ _ => subset_univ _) fun _ hL => (mem_filter.1 hL).2

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- A table is blind to W exactly if it is a function of the coordinates outside W. -/
theorem Bl_eq_range (W : Finset X) :
    Bl W = LinearMap.range (LinearMap.funLeft F2 F2 fun (x : X → F2) (c : {c // c ∉ W}) => x c) := by
  refine le_antisymm (fun f hf => ?_) ?_
  · exact ⟨fun y => f fun c => if h : c ∈ W then 0 else y ⟨c, h⟩, funext fun x => hf _ _ fun c hc => dite_eq_right hc⟩
  · rintro _ ⟨g, rfl⟩ x x' e
    exact congrArg g (funext fun c => e c c.2)

/-- The space Bl(W) has dimension 2^(n − |W|), where n is the number of coordinates (Lemma 12.45(a)). -/
theorem finrank_Bl (W : Finset X) : Module.finrank F2 (Bl W) * 2 ^ #W = 2 ^ Fintype.card X := by
  have onto : Function.Surjective fun (x : X → F2) (c : {c // c ∉ W}) => x c :=
    Subtype.val_injective.surjective_comp_right
  rw [Bl_eq_range, LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective _ _ _ onto),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, ← pow_add, Fintype.card_subtype_compl,
    Fintype.card_coe, Nat.sub_add_cancel W.card_le_univ]

/-- Lemma 18.4(d): in a κ-wise w-intersecting system with N literals, U_κ has dimension at most 3(N + 1)^κ 2^(n − w).
The proof adds up the dimensions over the three zones and all short terms. -/
theorem System.Meets.finrank_space_le [Finite Nd] {σ : System Nd C X} {ka w : ℕ} (h : σ.Meets ka w) :
    Module.finrank F2 (σ.space ka) * 2 ^ w ≤ 3 * (Fintype.card (Lit Nd C) + 1) ^ ka * 2 ^ Fintype.card X := by
  classical
  -- There are at most (N + 1)^κ short consistent terms.
  let Terms : Finset (Finset (Lit Nd C)) := {L | #L ≤ ka ∧ NoClash L}
  have card : #Terms ≤ (Fintype.card (Lit Nd C) + 1) ^ ka :=
    (card_le_card (monotone_filter_right _ fun _ _ => And.left)).trans (card_filter_card_le ka)
  -- Each of them, in each zone, contributes a space of dimension at most 2^(n − w).
  have term (z : Zone) (L : Terms) : SpanLE (2 ^ Fintype.card X / 2 ^ w) (Bl (σ.basicSet z L)) := by
    have ⟨hL, hc⟩ := (mem_filter.1 L.2).2
    exact .of_finrank_le <| (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).2 <|
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (h z L hL hc))).trans_eq (finrank_Bl _)
  -- The dimension of a sum is at most the sum of the dimensions.
  have space := ((SpanLE.iSup fun z => .iSup (term z)).mono le_rfl (V' := σ.space ka) <| iSup_mono fun z =>
    iSup₂_le fun L hL => le_iSup (fun L : Terms => Bl (σ.basicSet z L)) ⟨L, (mem_filter_univ L).2 hL⟩).finrank_le
  calc Module.finrank F2 (σ.space ka) * 2 ^ w
    _ ≤ 3 * (#Terms * (2 ^ Fintype.card X / 2 ^ w)) * 2 ^ w := Nat.mul_le_mul_right _ (by
      rwa [Fintype.card_coe, show Fintype.card Zone = 3 by decide] at space)
    _ = 3 * #Terms * (2 ^ Fintype.card X / 2 ^ w * 2 ^ w) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 3 card) (Nat.div_mul_le_self ..)

end Pke.Keys

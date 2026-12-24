import LossyFunctions.Hybrids.Observers
import Shared.Cryptography.Pseudorandom.AnyTests
import Shared.Cryptography.Sampling

/-!
# Generators and pseudorandom functions inside a table

The two standard tools of Sahai and Waters, as facts about observers: a table can be changed at a secret place, and one
value of a pseudorandom function can be drawn afresh.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] [Attackers] {s t : Scale} {K X Y : Index → Type} [∀ i, Bits (K i)] [∀ i, Bits (X i)] [∀ i, Bits (Y i)]

/-- A subexponentially secure generator exists. -/
class HasGenerator : Prop where
  generator {s t : Scale} (k : Index → ℕ) : s ≪ t → (∀* i, t i ≤ k i) → Poly t k →
    ∃ G : ∀ i, Str (k i) → Str (k i) × Str (k i), Small t G ∧ Hidden s (fun i => law (G i)) fun i => unif _

/-- **A secret place.** An observer does not notice if a test that never succeeds is made to succeed at a random point
`a`, and at the other points that `G` maps to the same value. -/
theorem exists_trigger [HasGenerator] (st : s ≪ t) : ∃ G : ∀ i, Str (t i) → Str (t i) × Str (t i), Small t G ∧
    ∀ F : ∀ i, (Str (t i) → Prop) → ℝ, Observer t F →
      (fun i => F i fun _ => False) ~[s] fun i => (unif (Str (t i))).ex fun a => F i fun z => G i z = G i a := by
  obtain ⟨G, hG, hidden⟩ := HasGenerator.generator (fun i => t i) st (.of_forall fun _ => le_rfl) (by small)
  refine ⟨G, hG, fun F hF => ?_⟩
  have test := hF (fun i (y : Str (t i) × Str (t i)) z => G i z = y) (by small)
  refine .trans ?_ ((hidden.ex (test.mono st.le)).symm.congr (fun _ => rfl) (by simp))
  -- A uniform string is almost never a value of the generator.
  obtain ⟨B, hB, bound⟩ := test.bounded
  obtain ⟨B', hB', bound'⟩ := (hF (K := fun _ => Unit) (fun _ _ _ => False) (by small)).bounded
  refine (Near.ex_unless (fun i => unif (Str (t i) × Str (t i))) (φ := fun i _ => F i fun _ => False)
    (ψ := fun i y => F i fun z => G i z = y) (fun i y => y ∈ Finset.univ.image (G i)) ?_ (.of_poly (hB'.add hB)) ?_
    fun y _ hy => .of_eventuallyEq ?_).congr (by simp) fun _ => rfl
  · refine .of_le_inv_two_pow st (.const 1) (.of_forall fun i => ?_)
    have few : ((Finset.univ.image (G i)).card : ℝ) ≤ 2 ^ t i := by
      exact_mod_cast Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Str (t i))).card ≤ 2 ^ t i)
    rw [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _), pr_unif_mem, div_le_div_iff₀ (by simp) (by positivity)]
    simpa using few
  · filter_upwards [bound, bound'] with i bound bound' y
    push_cast
    exact (abs_sub _ _).trans (add_le_add (bound' ()) (bound y))
  · exact hy.mono fun i h => congrArg _ (funext fun z => (eq_false fun e => h (Finset.mem_image.2 ⟨z, Finset.mem_univ _, e⟩)).symm)

/-- What puncturing is for: no observer notices if one value of the function is replaced by a uniform one. The function
is small in the scale `t`, and the error is measured in the scale `s`. -/
structure IsPRF (s t : Scale) [∀ i, Data (K i)] [∀ i, Data (Y i)] [∀ i, DecidableEq (X i)] (f : ∀ i, K i → X i → Y i) : Prop where
  isSmall : Small₂ t f
  resample (F : ∀ i, (X i → Y i) → ℝ) (hF : Observer t F) (x : ∀ i, X i) :
    (fun i => (unif (K i)).ex fun k => F i (f i k)) ~[s]
      fun i => (unif (K i)).ex fun k => (unif (Y i)).ex fun y => F i (update (f i k) (x i) y)

variable [∀ i, Data (K i)] [∀ i, Data (X i)] [∀ i, DecidableEq (X i)]

/-- The table is computed from the punctured key and the missing value, so that value can be replaced. -/
theorem Observer.resample [∀ i, Data (Y i)] {K' : Index → Type} [∀ i, Bits (K' i)] [∀ i, Data (K' i)]
    {F : ∀ i, (X i → Y i) → ℝ} (hF : Observer t F) (le : s ≤ t) (f : ∀ i, K i → X i → Y i) (x : ∀ i, X i)
    (puncture : ∀ i, K i → K' i) {rest : ∀ i, K' i → X i → Y i} (hrest : Small₂ t rest)
    (correct : ∀* i, ∀ k x', x' ≠ x i → rest i (puncture i k) x' = f i k x')
    (secure : ∀ φ : ∀ i, K' i × Y i → ℝ, Estimable s φ → (fun i => (unif (K i)).ex fun k => φ i (puncture i k, f i k (x i))) ~[s]
      fun i => (unif (K i)).ex fun k => (unif (Y i)).ex fun y => φ i (puncture i k, y)) :
    (fun i => (unif (K i)).ex fun k => F i (f i k)) ~[s]
      fun i => (unif (K i)).ex fun k => (unif (Y i)).ex fun y => F i (update (f i k) (x i) y) := by
  refine (secure _ ((hF (fun i (p : K' i × Y i) x' => if x' = x i then p.2 else rest i p.1 x') (by small)).mono le)).of_sub_eq ?_
  filter_upwards [correct] with i correct
  have patch (k y) : (fun x' => if x' = x i then y else rest i (puncture i k) x') = update (f i k) (x i) y :=
    funext fun x' => by by_cases h : x' = x i <;> simp [h, correct]
  simp only [patch, update_eq_self]

omit [Attackers] in
/-- The seeds beside the path to `x` give all the other leaves: walk down from the point at which the two paths part. -/
theorem exists_small_rest {k l : Index → ℕ} {G : ∀ i, Str (k i) → Str (k i) × Str (k i)} (hG : Small t G) (hl : Poly t l)
    (x : ∀ i, Str (l i)) : ∃ rest : ∀ i, (Fin (l i) → Str (k i)) → Str (l i) → Str (k i), Small₂ t rest ∧
      ∀ i seed x', x' ≠ x i → rest i (copath (G i) (x i) seed).1 x' = ggm (G i) seed (List.ofFn x') := by
  obtain ⟨c, pc, hc⟩ := hG.circuit
  obtain ⟨walks, hwalks, walks_eq⟩ : ∃ w : ∀ i, (Fin (l i) → Str (k i)) → Str (l i) → Fin (l i) → Str (k i), Small₂ t w ∧
      ∀ i v x' j, w i v x' j = ggm (G i) (v j) ((List.ofFn x').drop (j + 1)) :=
    ⟨fun i v x' j => ggm (G i) (v j) ((List.ofFn x').drop (j + 1)), ⟨by small, by small, _,
      hl.mul (hl.mul (pc.add ((Poly.const 3).mul hG.dom.poly))), hc.mono fun i hc => (HasCirc.pi_const fun j : Fin (l i) =>
        (hasCirc_ggm_drop (l := l i) hc (j + 1)).comp_proj (f := fun p : (Fin (l i) → Str (k i)) × Str (l i) => (p.1 j, p.2))
          (by fun_prop)).mono (by rw [Fintype.card_fin])⟩, fun _ _ _ _ => rfl⟩
  refine ⟨fun i v x' => ∑ j, if x' j ≠ x i j ∧ ∀ j' : Fin (l i), j'.val < j.val → x' j' = x i j' then walks i v x' j else 0,
    by small, fun i seed x' ne => ?_⟩
  obtain ⟨j, differ, first⟩ := (Finset.univ.filter fun j => x' j ≠ x i j).exists_min_image Fin.val
    ((ne_iff.1 ne).imp fun j h => by simpa using h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at differ first
  have before (j' : Fin (l i)) (lt : j'.val < j.val) : x' j' = x i j' := by_contra fun h => absurd (first j' h) (by omega)
  have path : (List.ofFn x').take (j + 1) = sibling (x i) j := by
    rw [List.take_succ_eq_append_getElem (by simp), sibling]
    congr 1
    · exact List.ext_getElem (by simp) fun m h _ => by
        have : m < j.val := by simpa using h
        simpa using before ⟨m, by omega⟩ this
    · simpa using (by decide : ∀ a b : F2, a ≠ b → a = b + 1) _ _ differ
  have later (j' : Fin (l i)) (ne : j' ≠ j) (h : x' j' ≠ x i j') : j.val < j'.val := (first j' h).lt_of_ne fun e => ne (Fin.ext e.symm)
  dsimp only
  rw [Finset.sum_eq_single j (fun j' _ ne => ite_eq_right fun h => differ (h.2 j (later j' ne h.1))) (by simp),
    ite_eq_left ⟨differ, before⟩, walks_eq]
  exact (ggm_append _ _ _).symm.trans (by rw [← path, List.take_append_drop])

/-- These seeds and the leaf at `x` look uniform. -/
theorem copath_near {k l : Index → ℕ} {G : ∀ i, Str (k i) → Str (k i) × Str (k i)} (hG : Small ⊤ G)
    (hidden : Hidden s (fun i => law (G i)) fun _ => unif _) (hl : Poly ⊤ l) (x : ∀ i, Str (l i))
    {φ : ∀ i, (Fin (l i) → Str (k i)) × Str (k i) → ℝ} (hφ : Estimable s φ) :
    (fun i => (law (copath (G i) (x i))).ex (φ i)) ~[s] fun i => (unif _).ex (φ i) := by
  obtain ⟨c, pc, hc⟩ := hG.circuit
  intro f hf
  have step := uniformly (P := fun i (r : Str (k i) × Str (k i) → (Fin (l i) → Str (k i)) × Str (k i)) => HasCirc r (l i * c i))
    (Q := fun i r => |((law (G i)).map r).ex (φ i) - (law r).ex (φ i)| ≤ 1 / (f i * l i + 1 : ℕ)) fun r hr =>
      (hidden.ex (hφ.comp r ⟨hG.cod, hφ.dom, _, hl.mul pc, hr⟩)).le_inv (f := fun i => f i * l i + 1) (by small) (by simp)
  filter_upwards [step, hc] with i step hc
  refine (mul_le_mul_of_nonneg_left (copath_any_test hc (x i) (φ i) step) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc, mul_one_div, div_le_one (by positivity)]
  simp

/-- The tree of Goldreich, Goldwasser and Micali. -/
theorem isPRF_ggm [∀ i, Coins (Y i)] {k l : Index → ℕ} {G : ∀ i, Str (k i) → Str (k i) × Str (k i)} (le : s ≤ t) (hG : Small t G)
    (hidden : Hidden s (fun i => law (G i)) fun _ => unif _) {name : ∀ i, X i → Str (l i)} (hname : Small t name)
    (inj : ∀ i, Injective (name i)) {out : ∀ i, Str (k i) → Y i} (hout : Small t out) (uniform : ∀* i, law (out i) = unif _) :
    IsPRF s t fun i seed x => out i (ggm (G i) seed (List.ofFn (name i x))) := by
  have hl := hname.cod.length
  obtain ⟨tree, htree, tree_eq⟩ : ∃ tree : ∀ i, Str (k i) → Str (l i) → Str (k i), Small₂ t tree ∧
      ∀ i seed x, ggm (G i) seed (List.ofFn x) = tree i seed x :=
    let ⟨_, pc, hc⟩ := hG.circuit
    ⟨fun i seed x => ggm (G i) seed (List.ofFn x),
      ⟨by small, by small, _, hl.mul (pc.add ((Poly.const 3).mul hG.dom.poly)), hc.mono fun _ => hasCirc_ggm⟩, fun _ _ _ => rfl⟩
  refine ⟨by simp only [tree_eq]; small, fun F hF x => ?_⟩
  obtain ⟨rest, hrest, correct⟩ := exists_small_rest hG hl fun i => name i (x i)
  refine Observer.resample hF le (fun i seed x => out i (ggm (G i) seed (List.ofFn (name i x)))) x
    (fun i seed => (copath (G i) (name i (x i)) seed).1) (rest := fun i v x' => out i (rest i v (name i x'))) (by small)
    (.of_forall fun i seed x' ne => congrArg _ (correct i seed _ ((inj i).ne ne))) fun φ hφ => ?_
  have random {ψ} := copath_near (φ := ψ) (hG.mono le_top) hidden (hl.mono le_top) fun i => name i (x i)
  refine (random (hφ.comp (fun i (p : (Fin (l i) → Str (k i)) × Str (k i)) => (p.1, out i p.2)) (by small))).trans
    (.trans (.of_eventuallyEq (uniform.mono fun i uniform => ?_))
    (random (.average (φ := fun i p y => φ i (p.1, y))
      (hφ.comp (fun i (p : ((Fin (l i) → Str (k i)) × Str (k i)) × Y i) => (p.1.1, p.2)) (by small)))).symm)
  simp only [ex_unif_pair, Law.ex_const]
  exact Law.ex_congr _ fun v => ex_unif_comp uniform fun y => φ i (v, y)

theorem exists_prf [HasGenerator] [∀ i, Coins (Y i)] (st : s ≪ t) (hX : Short t X) (hY : Short t Y) :
    ∃ (k : Index → ℕ) (f : ∀ i, Str (k i) → X i → Y i), IsPRF s t f := by
  obtain ⟨G, hG, hidden⟩ := HasGenerator.generator (fun i => t i + len (Y i)) st (by simp) (by small)
  exact ⟨_, _, isPRF_ggm st.le hG hidden (name := fun i => toStr (α := X i)) (.of_isProj (fun _ => isProj_toStr) hX (by small))
    (fun _ => toStr_injective) (out := fun i z => ofStr (α := Y i) (right z))
    (.of_isProj (fun _ => isProj_ofStr.comp isProj_right) (by small) hY) (.of_forall fun i =>
      (law_comp (law_coordinates (Fin.natAdd_injective _ (t i))) _).trans law_ofStr)⟩

end LossyFunctions

import ThreeXors.IndependentFactors.Share.HidingInOneStep

/-! # One step from rows and pads

Theorem 20.18 is put together from `IdentityOfOneStep`, `HidingInOneStep` and the composition of a layer with a
sharing. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {X : Type} [Fintype X] [DecidableEq X] {P : Pairs X} {Name Col Mask Cl : Type} [Fintype Name] [Fintype Col]
  [Fintype Mask] [Fintype Cl] {a : Arrays P Name Col Mask}

/-- **Theorem 20.18.** Given pads and secure row schemes with nested windows, a sharing of the products that a step
leaves over extends to a sharing of the given products. If the inner shares read only the right components, then so do
all the shares. -/
theorem Share.Holds.step {σ : Share a.next} (cls : P.O → Cl) {idx idx' size s : ℕ} {ε η δ : ℝ} (good : a.Good)
    (rows : ∀ g e, (a.G g e).Holds idx s η) (few : Fintype.card Name + Fintype.card Col + 1 ≤ 2 ^ idx)
    (pad : a.T.Holds idx' size s ε) (h : σ.Holds (fun d d' => d.2 = d'.2) s δ) :
    (σ.step cls).Holds (fun d d' => d.2 = d'.2) s (δ + 2 * Fintype.card P.A * (η + Fintype.card Col * ε)) := by
  -- Choose the common factors of every branch.
  choose F hF using good.factors rows few pad
  -- The step is a layer, so Proposition 20.6 applies once the layer is realized.
  have same : σ.step cls = σ.layer a.layer cls := by
    unfold Share.step Share.layer
    congr 1
    funext j
    rcases j with (j | j) | j <;> rfl
  exact same ▸ h.layer
    { Ω := Arrays.Coins F
      post := Arrays.post
      inner := Arrays.inner
      prod := Arrays.prod
      rest := Arrays.rest
      post_affine ω := Arrays.isAffine_post ω
      inner_affine ω := Arrays.isAffine_inner ω
      rest_deg ω := .mono (degLE_pi.2 fun o => ((IsAffine.apply o).comp (Arrays.isAffine_rest ω)).degLE_pi) one_le_two
      prod_congr ω d d' e := by
        unfold Arrays.prod Pairs.right
        rw [e]
      inner_congr ω d d' e := by simp only [Arrays.inner, e]
      post_mem ω d hd := Arrays.post_mem ω good hd
      inner_valid ω d hd := Arrays.inner_valid ω hd
      prod_mem ω d hd := Arrays.prod_mem ω good hd
      rest_mem ω d hd := Arrays.rest_mem ω good hd
      identity ω d _ := Arrays.identity ω d
      hides β := ⟨_, inferInstance, inferInstance, Arrays.idealProd β, Arrays.idealProd_mem β,
        fun _ => Arrays.hides good hF cls β⟩ }

end Pke.IndependentFactors

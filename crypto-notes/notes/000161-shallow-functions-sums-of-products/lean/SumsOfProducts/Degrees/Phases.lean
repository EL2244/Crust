import SumsOfProducts.Degrees.Spaces

/-!
# Why a chain halves the degree (Steps 2 and 3 of Lemma 13.3)

A *mask* is here an entry of a vector `d_τ` in (13.1), and the *stride* of a link is its exponent `ρ`.

Follow one term along a chain of links. It has degree `e` in `α`, it has `i` factors from the current vector of the
chain, and its coefficient is a product of masks. A mask can be read in two ways: as an element of `𝔄`, or as a
polynomial in `α` and the vectors of the chain. In the second reading the coefficient adds `p` to the degree in `α`.

A link of stride `ρ` lowers `e` by `ρ i`. Each of the `i` factors then becomes either a factor from the next vector, or
a mask, which adds `ρ` to `p`. So after enough links either `e` is used up or `i` is halved. In the second case a new
phase starts, with twice the stride.
-/

noncomputable section

namespace SumsOfProducts.Degrees

/-- The number of links in a phase. -/
def phaseLength (L : ℕ) : ℕ := 4 * (L + 2)

/-- The number of links in a chain of `L` phases. -/
def links (L : ℕ) : ℕ := L * phaseLength L

/-- The stride `ρ_τ` of the link `τ`, when that of the first is `x`. -/
def stride (L x τ : ℕ) : ℕ := 2 ^ (τ / phaseLength L) * x

/-- The chain lowers the degree in `α` to this number from twice this number. -/
def halfDegree (L x : ℕ) : ℕ := (L + 2) * (2 ^ L * x)

/-- The count. `Done τ e i p` stands for "a term with these degrees can be disposed of by the links from `τ` on". -/
theorem run_phases {L x κ : ℕ} (hx : 0 < x) (hκ : κ ≤ 2 ^ L) (Done : (τ e i p : ℕ) → Prop)
    (few : ∀ τ e i p, i ≤ 1 → Done τ e i p) (halved : ∀ τ e i p, e + p ≤ halfDegree L x → Done τ e i p)
    (link : ∀ τ < links L, ∀ e i p, stride L x τ * i ≤ e →
      (∀ i' j, i' + j = i → Done (τ + 1) e i' (p + stride L x τ * j)) → Done τ (e + stride L x τ * i) i p) :
    Done 0 (2 * halfDegree L x) κ 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, 2 ^ L * x = δ := ⟨_, rfl⟩
  have half : halfDegree L x = L * δ + 2 * δ := by rw [halfDegree, hδ, add_mul]
  have long : phaseLength L * δ = 4 * halfDegree L x := by rw [halfDegree, hδ, phaseLength, mul_assoc]
  -- At the start of the phase `s`, with `t` phases to go.
  suffices phases : ∀ t s, s + t = L → ∀ e i p, e ≤ 2 * halfDegree L x → 2 ^ s * x * i ≤ δ → p ≤ s * δ →
      Done (s * phaseLength L) e i p by
    have start : 2 ^ 0 * x * κ ≤ δ := by rw [← hδ, pow_zero, one_mul, mul_comm]; exact Nat.mul_le_mul_right x hκ
    simpa only [Nat.zero_mul] using phases L 0 (Nat.zero_add L) _ κ 0 le_rfl start (Nat.zero_le _)
  intro t
  induction t with
  | zero =>
    intro s (hs : s = L) e i p _ hi _
    rw [hs, ← hδ] at hi
    exact few _ _ _ _ (Nat.le_of_mul_le_mul_left (hi.trans (mul_one _).ge) (by positivity))
  | succ t next =>
    intro s hs
    obtain ⟨ρ, hρ⟩ : ∃ ρ, 2 ^ s * x = ρ := ⟨_, rfl⟩
    have early : s * δ + δ ≤ L * δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right δ (by omega)
    -- After `u` links of this phase, with `r` to go.
    suffices within : ∀ r u, u + r = phaseLength L → ∀ e i p, e ≤ 2 * halfDegree L x → ρ * i ≤ δ →
        p + ρ * i ≤ s * δ + δ → 2 * (ρ * i) ≤ δ ∨ 2 * e ≤ r * δ → Done (s * phaseLength L + u) e i p by
      rw [hρ]
      exact fun e i p he hi hp => within (phaseLength L) 0 (Nat.zero_add _) e i p he hi (by omega) (by omega)
    intro r
    induction r with
    | zero =>
      intro u (hu : u = phaseLength L) e i p he hi hp progress
      obtain fewer | used_up := progress
      · rw [hu, ← Nat.succ_mul]
        exact next (s + 1) (by omega) e i p he (le_of_eq_of_le (by rw [← hρ]; ring) fewer)
          (by rw [Nat.succ_mul]; omega)
      · exact halved _ _ _ _ (by omega)
    | succ r ih =>
      intro u hu e i p he hi hp progress
      by_cases low : e ≤ 2 * δ
      · exact halved _ _ _ _ (by omega)
      have current : stride L x (s * phaseLength L + u) = ρ := by
        rw [stride, Nat.div_eq_of_lt_le (k := s) (by omega) (by rw [Nat.succ_mul]; omega), hρ]
      have exists_link : s * phaseLength L + u < links L := by
        rw [links, ← hs, Nat.add_mul, Nat.succ_mul, hs]
        omega
      have step := link _ exists_link
      rw [current] at step
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + ρ * i := ⟨e - ρ * i, by omega⟩
      refine step e i p (by omega) fun i' j split => ?_
      have : ρ * i' + ρ * j = ρ * i := by rw [← split, mul_add]
      have : (r + 1) * δ = r * δ + δ := Nat.succ_mul r δ
      exact ih (u + 1) (by omega) e i' (p + ρ * j) (by omega) (by omega) (by omega) (by omega)

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- The conclusion of Lemma 13.3. A term with two factors from `𝔞` and up to `K` from `𝔟` is the sum of two. The first
has lost one of its factors from `𝔞`. The second has not, but over `𝔄` it has only `n` factors from `𝔟`. -/
def Halves (K n : ℕ) (𝔄 : Subalgebra k R) (W 𝔞 𝔟 : Submodule k R) : Prop :=
  ∀ κ ≤ K, 𝔞 ^ 2 * 𝔟 ^ κ ≤ W ^ K * 𝔞 + ((W ^ K * 𝔞 ^ 2) ⊓ (𝔄.toSubmodule * 𝔟 ^ n))

/-- Lemma 13.3 in terms of the spaces `𝔶 τ` that the vectors of the chain span. -/
theorem halves_of_links {𝔄 : Subalgebra k R} {W 𝔞 𝔟 : Submodule k R} (𝔶 : ℕ → Submodule k R) {L x n : ℕ} (hx : 0 < x)
    (hn : 0 < n) (one_𝔞 : 1 ≤ 𝔞) (one_𝔟 : 1 ≤ 𝔟) (known : 𝔞 ≤ 𝔄.toSubmodule) (start : 𝔟 ≤ 𝔶 0)
    (visible : ∀ τ ≤ links L, 𝔶 τ ≤ W) (linear : ∀ τ, 𝔶 τ ≤ 𝔄.toSubmodule * 𝔟)
    (link : ∀ τ < links L, ∀ e i, n < i → stride L x τ * i ≤ e → 𝔞 ^ (e + stride L x τ * i) * 𝔶 τ ^ i ≤
      𝔞 ^ e * (𝔶 (τ + 1) + (𝔄.toSubmodule ⊓ (𝔞 ^ stride L x τ * W))) ^ i) :
    Halves (2 ^ L) n 𝔄 W (𝔞 ^ halfDegree L x) 𝔟 := by
  intro κ hκ
  rw [← pow_mul']
  have one_W : 1 ≤ W := one_𝔟.trans (start.trans (visible 0 (Nat.zero_le _)))
  -- The products of `c` masks.
  let masks (p c : ℕ) : Submodule k R := 𝔄.toSubmodule ⊓ (𝔞 ^ p * W ^ c)
  have masks_mul (p c ρ j : ℕ) : masks p c * (𝔄.toSubmodule ⊓ (𝔞 ^ ρ * W)) ^ j ≤ masks (p + ρ * j) (c + j) :=
    le_inf (mul_le_subalgebra inf_le_left (pow_le_subalgebra inf_le_left)) <|
      calc _ ≤ 𝔞 ^ p * W ^ c * (𝔞 ^ ρ * W) ^ j := mul_le_mul' inf_le_right (pow_le_pow_left' inf_le_right j)
        _ = 𝔞 ^ (p + ρ * j) * W ^ (c + j) := by ring
  have over_W {τ e i p c D : ℕ} (hτ : τ ≤ links L) (hD : e + p ≤ D) (hc : c + i ≤ 2 ^ L) :
      masks p c * (𝔞 ^ e * 𝔶 τ ^ i) ≤ W ^ 2 ^ L * 𝔞 ^ D :=
    calc _ ≤ 𝔞 ^ p * W ^ c * (𝔞 ^ e * W ^ i) :=
          mul_le_mul' inf_le_right (mul_le_mul_right (pow_le_pow_left' (visible τ hτ) i) _)
      _ = W ^ (c + i) * 𝔞 ^ (e + p) := by ring
      _ ≤ _ := mul_le_mul' (pow_le_pow_right' one_W hc) (pow_le_pow_right' one_𝔞 hD)
  let Done (τ e i p : ℕ) : Prop := τ ≤ links L → e + p ≤ 2 * halfDegree L x → ∀ c, c + i ≤ 2 ^ L →
    masks p c * (𝔞 ^ e * 𝔶 τ ^ i) ≤
      W ^ 2 ^ L * 𝔞 ^ halfDegree L x + ((W ^ 2 ^ L * 𝔞 ^ (2 * halfDegree L x)) ⊓ (𝔄.toSubmodule * 𝔟 ^ n))
  have few (τ e i p : ℕ) (hi : i ≤ n) : Done τ e i p := fun hτ hD c hc => le_add_left <| le_inf (over_W hτ hD hc) <| by
    rw [← mul_assoc]
    exact (mul_pow_le_subalgebra_mul (mul_le_subalgebra inf_le_left (pow_le_subalgebra known)) (linear τ)).trans
      (mul_le_mul_right (pow_le_pow_right' one_𝔟 hi) _)
  have done : Done 0 (2 * halfDegree L x) κ 0 := by
    refine run_phases hx hκ Done (fun τ e i p hi => few τ e i p (by omega))
      (fun τ e i p low hτ _ c hc => le_add_right (over_W hτ low hc)) fun τ hτ e i p room next => ?_
    by_cases hi : i ≤ n
    · exact few _ _ _ _ hi
    intro _ hD c hc
    refine (mul_le_mul_right (link τ hτ e i (by omega) room) _).trans ?_
    rw [← mul_assoc]
    refine mul_add_pow_le fun i' j split => ?_
    have := Nat.mul_le_mul_left (stride L x τ) (show j ≤ i by omega)
    refine le_trans ?_ (next i' j split hτ (by omega) (c + j) (by omega))
    rw [mul_assoc (masks p c), mul_right_comm]
    exact mul_le_mul_left (masks_mul ..) _
  have unmasked : 1 ≤ masks 0 0 := le_inf one_le_subalgebra (by rw [pow_zero, pow_zero, mul_one])
  exact (mul_le_mul_right (pow_le_pow_left' start κ) _).trans
    ((le_mul_of_one_le_left' unmasked).trans (done (Nat.zero_le _) le_rfl 0 (by omega)))

end SumsOfProducts.Degrees

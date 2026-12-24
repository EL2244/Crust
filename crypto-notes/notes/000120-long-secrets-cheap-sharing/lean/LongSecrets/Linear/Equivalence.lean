import Shared.Probability.Basic
import LongSecrets.Definitions
import LongSecrets.Linear.Protocols
/-!
# The conditions on kernels agree with the definitions of Section 5

For a multilinear scheme or protocol, a reconstruction function exists if and only if zero shares force a zero secret. The
distribution of the shares is the same for all secrets if and only if every secret is consistent with zero shares. The information
ratio is a ratio of dimensions.
-/
noncomputable section
namespace LongSecrets
open Finset Module
variable {F : Type} [Field F] {n L : ℕ} {c : ℝ}

/-! ## What a linear function of the secret and the coins says about the secret -/

theorem exists_eq_of_law_eq {G H : Type} [Finite G] [Nonempty G] {X Y : G → H} (h : law X = law Y) (r₀ : G) : ∃ r, Y r = X r₀ := by
  have : 0 < (law Y).pr (· = X r₀) := h ▸ pr_unif_pos (E := (X · = X r₀)) ⟨r₀, rfl⟩
  exact ((Law.pr_pos_iff (μ := unif G) (E := (Y · = X r₀))).1 this).imp fun _ => And.right

section View
variable {S G H : Type} [AddCommGroup S] [Module F S] [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
  (view : S × G →ₗ[F] H)

theorem exists_recover_iff : (∃ recover : H → S, ∀ s r, recover (view (s, r)) = s) ↔ ∀ s r, view (s, r) = 0 → s = 0 := by
  constructor
  · rintro ⟨recover, h⟩ s r zero
    rw [← h s r, zero, ← map_zero view]
    exact h 0 0
  · intro h
    have determined : Function.FactorsThrough Prod.fst view := fun x y same =>
      sub_eq_zero.1 (h _ (x - y).2 ((map_sub view x y).trans (sub_eq_zero.2 same)))
    exact ⟨Function.extend view Prod.fst 0, fun s r => determined.extend_apply 0 (s, r)⟩

theorem law_eq_iff [Finite G] :
    (∀ s s', (law fun r => view (s, r)) = law fun r => view (s', r)) ↔ ∀ s, ∃ r, view (s, r) = 0 := by
  constructor
  · exact fun h s => (exists_eq_of_law_eq (h 0 s) 0).imp fun r same => same.trans (map_zero view)
  · -- A change of secret can be undone by a shift of the coins.
    intro h s s'
    obtain ⟨ρ, hρ⟩ := h (s - s')
    rw [← law_comp (law_add_left ρ) fun r => view (s, r)]
    refine law_congr fun r => ?_
    rw [show (s, ρ + r) = (s - s', ρ) + (s', r) by simp, map_add, hρ, zero_add]

end View

/-! ## Lengths -/

theorem Scheme.bits_pos {S : Type} (σ : Scheme n S) : 0 < bits S := Real.logb_pos one_lt_two (Nat.one_lt_cast.2 σ.two_secrets)

theorem Scheme.bits_le {S : Type} (σ : Scheme n S) (h : σ.ratio ≤ c) (i : Fin n) : bits (σ.Share i) ≤ c * bits S :=
  (div_le_iff₀ σ.bits_pos).1 ((Finite.le_ciSup _ i).trans h)

variable [Finite F]

theorem bits_field_pos : 0 < bits F := Real.logb_pos one_lt_two (Nat.one_lt_cast.2 Finite.one_lt_card)

theorem bits_eq_finrank_mul (V : Type) [AddCommGroup V] [Module F V] [Finite V] : bits V = finrank F V * bits F := by
  rw [bits, natCard_eq_pow_finrank (K := F), Nat.cast_pow, Real.logb_pow, bits]

theorem two_le_card_iff : 2 ≤ Nat.card (Fin L → F) ↔ L ≠ 0 := by
  rw [natCard_eq_pow_finrank (K := F), finrank_fin_fun]
  exact ⟨by rintro h rfl; simp at h, fun h => Nat.one_lt_pow h Finite.one_lt_card⟩

theorem iSup_bits_le_iff {ι : Type} [Finite ι] (H : ι → Type) [∀ i, AddCommGroup (H i)] [∀ i, Module F (H i)] [∀ i, Finite (H i)]
    (hL : L ≠ 0) : ⨆ i, bits (H i) / bits (Fin L → F) ≤ c ↔ 0 ≤ c ∧ ∀ i, finrank F (H i) ≤ c * L := by
  have pos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
  have ratio (i) : bits (H i) / bits (Fin L → F) = finrank F (H i) / L := by
    rw [bits_eq_finrank_mul (F := F) (H i), bits_eq_finrank_mul (F := F) (Fin L → F), mul_div_mul_right _ _ bits_field_pos.ne',
      finrank_fin_fun]
  simp only [ratio, ← div_le_iff₀ pos]
  exact ⟨fun h => ⟨(Real.iSup_nonneg fun i => by positivity).trans h, fun i => (Finite.le_ciSup _ i).trans h⟩,
    fun h => Real.iSup_le h.2 h.1⟩

/-! ## Schemes -/

namespace LinearScheme
variable (σ : LinearScheme F L (Fin n)) (hL : L ≠ 0)

/-- Forget the linear structure. -/
def toScheme : Scheme n (Fin L → F) where
  two_secrets := two_le_card_iff.2 hL
  Coins := σ.Coins
  Share := σ.Share
  share s r i := σ.share i (s, r)

theorem isMultilinear : (σ.toScheme hL).IsMultilinear :=
  ⟨σ.groupCoins, σ.moduleCoins, σ.groupShare, σ.moduleShare, fun i => (σ.share i).isLinear⟩

theorem reconstructs_iff (A : Finset (Fin n)) : (σ.toScheme hL).Reconstructs A ↔ σ.Reveals A :=
  (exists_recover_iff (LinearMap.pi fun i : A => σ.share i)).trans (by simp [Reveals, funext_iff (g := (0 : ∀ i : A, σ.Share i))])

theorem privateFor_iff (B : Finset (Fin n)) : (σ.toScheme hL).PrivateFor B ↔ σ.Hides B :=
  (law_eq_iff (LinearMap.pi fun i : B => σ.share i)).trans (by simp [Hides, funext_iff])

theorem ratio_le_iff : (σ.toScheme hL).ratio ≤ c ↔ 0 ≤ c ∧ ∀ i, σ.size i ≤ c * L := iSup_bits_le_iff σ.Share hL

/-- The scheme reveals the secret to the authorized sets and hides it from the others. -/
def Realizes (Γ : AccessStructure n) : Prop := (∀ A ∈ Γ, σ.Reveals A) ∧ ∀ B ∉ Γ, σ.Hides B

theorem realizes_iff (Γ : AccessStructure n) : (σ.toScheme hL).Realizes Γ ↔ σ.Realizes Γ := by
  simp only [Scheme.Realizes, Realizes, reconstructs_iff, privateFor_iff]

end LinearScheme

theorem Scheme.IsMultilinear.exists_eq {σ : Scheme n (Fin L → F)} (h : σ.IsMultilinear) :
    ∃ (τ : LinearScheme F L (Fin n)) (hL : L ≠ 0), σ = τ.toScheme hL := by
  obtain ⟨_, _, _, _, linear⟩ := h
  exact ⟨{ Coins := σ.Coins, Share := σ.Share, share := fun i => (linear i).mk' }, two_le_card_iff.1 σ.two_secrets, rfl⟩

/-- A multilinear scheme with ratio at most `c` is the same as a `LinearScheme` whose shares have at most `c L` field elements. -/
theorem exists_multilinear_iff {P : Scheme n (Fin L → F) → Prop} {Q : LinearScheme F L (Fin n) → Prop}
    (h : ∀ (σ : LinearScheme F L (Fin n)) hL, P (σ.toScheme hL) ↔ Q σ) :
    (∃ σ : Scheme n (Fin L → F), σ.IsMultilinear ∧ P σ ∧ σ.ratio ≤ c) ↔ L ≠ 0 ∧ 0 ≤ c ∧ ∃ σ, Q σ ∧ ∀ i, σ.size i ≤ c * L := by
  constructor
  · rintro ⟨σ, linear, hP, ratio⟩
    obtain ⟨σ, hL, rfl⟩ := linear.exists_eq
    rw [σ.ratio_le_iff] at ratio
    exact ⟨hL, ratio.1, σ, (h σ hL).1 hP, ratio.2⟩
  · rintro ⟨hL, hc, σ, hQ, size⟩
    exact ⟨σ.toScheme hL, σ.isMultilinear hL, (h σ hL).2 hQ, (σ.ratio_le_iff hL).2 ⟨hc, size⟩⟩

theorem hasScheme_iff {Γ : AccessStructure n} :
    HasScheme F Γ L c ↔ L ≠ 0 ∧ 0 ≤ c ∧ ∃ σ : LinearScheme F L (Fin n), σ.Realizes Γ ∧ ∀ i, σ.size i ≤ c * L :=
  exists_multilinear_iff fun σ hL => σ.realizes_iff hL Γ

omit [Finite F] in
theorem HasScheme.mono {Γ : AccessStructure n} {c' : ℝ} (h : HasScheme F Γ L c) (le : c ≤ c') : HasScheme F Γ L c' :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans le⟩

/-! ## Protocols -/

variable {ι : Type} {X : ι → Type} {f : (∀ i, X i) → Bool}

namespace LinearProtocol
variable (π : LinearProtocol F L X) (hL : L ≠ 0)

/-- Forget the linear structure. -/
def toProtocol : Protocol X (Fin L → F) where
  two_secrets := two_le_card_iff.2 hL
  Coins := π.Coins
  Message := π.Message
  encode i a s r := π.encode i a (s, r)

theorem isFor_iff : (π.toProtocol hL).IsFor f ↔ π.IsFor f := by
  have recover (x : ∀ i, X i) := exists_recover_iff (LinearMap.pi fun i => π.encode i (x i))
  have same (x : ∀ i, X i) := law_eq_iff (LinearMap.pi fun i => π.encode i (x i))
  exact ⟨fun h => ⟨fun x hx s r zero => (recover x).1 (h.1 x hx) s r (funext zero),
      fun x hx s => ((same x).1 (h.2 x hx) s).imp fun _ => congrFun⟩,
    fun h => ⟨fun x hx => (recover x).2 fun s r zero => h.reveals x hx s r (congrFun zero),
      fun x hx => (same x).2 fun s => (h.hides x hx s).imp fun _ => funext⟩⟩

end LinearProtocol

theorem hasProtocol_iff [Finite ι] :
    HasProtocol F f L c ↔ L ≠ 0 ∧ 0 ≤ c ∧ ∃ π : LinearProtocol F L X, π.IsFor f ∧ ∀ i, π.size i ≤ c * L := by
  constructor
  · rintro ⟨π, ⟨_, _, _, _, linear⟩, isFor, ratio⟩
    have hL := two_le_card_iff.1 π.two_secrets
    let τ : LinearProtocol F L X := { Coins := π.Coins, Message := π.Message, encode := fun i a => (linear i a).mk' }
    have ratio := (iSup_bits_le_iff π.Message hL).1 ratio
    exact ⟨hL, ratio.1, τ, (τ.isFor_iff hL).1 isFor, ratio.2⟩
  · rintro ⟨hL, hc, π, isFor, size⟩
    exact ⟨π.toProtocol hL, ⟨π.groupCoins, π.moduleCoins, π.groupMessage, π.moduleMessage,
      fun i a => (π.encode i a).isLinear⟩, (π.isFor_iff hL).2 isFor, (iSup_bits_le_iff π.Message hL).2 ⟨hc, size⟩⟩

omit [Finite F] in
theorem HasProtocol.mono [Finite ι] {c' : ℝ} (h : HasProtocol F f L c) (le : c ≤ c') : HasProtocol F f L c' :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans le⟩

end LongSecrets

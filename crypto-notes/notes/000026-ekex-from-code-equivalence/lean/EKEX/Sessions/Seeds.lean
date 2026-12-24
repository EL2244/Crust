import EKEX.Sessions.HashInputs

/-! # Seeds give uniform coins

A party's coins are the values of the hash function at the inputs that contain its seed. One may as well draw the coins
first and plant them in the hash function. The key derivation never looks there. -/

noncomputable section
namespace EKEX
open Function
variable {K : Type} (role : K → Bool) (seed : K → Seed)

/-- The hash function `H`, changed so that party `k` gets the coins `coins k`. -/
def plant (H : Hash) (coins : K → Coins) : Hash :=
  extend (fun a : K × (Fin 574 → Bool) => coinInput (role a.1) (seed a.1) a.2) (uncurry coins) H

theorem plant_keyInput (H : Hash) (coins : K → Coins) {W : ℕ} (l : Fin 8) (s : Salt) (x : Fin W → Bool) :
    plant role seed H coins (keyInput l s x) = H (keyInput l s x) :=
  extend_apply' _ _ _ fun ⟨_, e⟩ => coinInput_ne_keyInput _ _ _ _ _ _ e

theorem ex_coins [Finite K] (distinct : ∀ k k', role k = role k' → seed k = seed k' → k = k')
    (φ : Hash → (K → Coins) → ℝ) :
    ((unif Hash).ex fun H => φ H fun k c => H (coinInput (role k) (seed k) c)) =
      (unif Hash).ex fun H => (unif (K → Coins)).ex fun coins => φ (plant role seed H coins) coins := by
  have inj : Injective fun a : K × (Fin 574 → Bool) => coinInput (role a.1) (seed a.1) a.2 := fun a b e =>
    have h := coinInput_inj e
    Prod.ext (distinct _ _ h.1 h.2.1) h.2.2
  rw [← ex_unif_comp (law_extend (Ω := Block) inj), ex_unif_pair]
  refine Law.ex_congr _ fun H => ?_
  rw [← ex_unif_equiv (Equiv.curry K (Fin 574 → Bool) Block).symm]
  refine Law.ex_congr _ fun coins => congrArg (φ _) ?_
  funext k c
  exact inj.extend_apply _ _ (k, c)

/-- Uniform seeds are unlikely to occur in any given input. -/
theorem pr_plant_ne [Fintype K] (H : Hash) (coins : K → Coins) (p : Block) :
    ((unif (K → Seed)).pr fun seed => plant role seed H coins p ≠ H p) ≤ Fintype.card K * (1 / 2 ^ 512) := by
  refine le_trans (Law.pr_mono _ (E' := fun seed => ∃ k c, coinInput (role k) (seed k) c = p) fun seed ne => ?_)
    (Law.pr_exists_le_card_mul_const _ fun k => ?_)
  · exact by_contra fun none => ne (extend_apply' _ _ _ fun ⟨a, e⟩ => none ⟨a.1, a.2, e⟩)
  · refine (pr_unif_apply k fun s => ∃ c, coinInput (role k) s c = p).trans_le (pr_string_le ?_)
    rintro s s' ⟨c, e⟩ ⟨c', e'⟩
    exact (coinInput_inj (e.trans e'.symm)).2.1

theorem Implementation.derive_plant {P : Protocol} (I : Implementation P) (H : Hash) (coins : K → Coins) :
    I.derive (plant role seed H coins) = I.derive H := by
  classical
  funext outcome salt ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [Implementation.derive, Implementation.derive]
    cases outcome l with
    | stopped _ => rfl
    | completed B => simp only [plant_keyInput, ih]

end EKEX

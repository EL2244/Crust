import EitherKEM.Background.RandomStrings
import EitherKEM.Hashing.Hiding
import EitherKEM.LWE.Domains
/-!
# The message in the tag (Step 3 of Theorem 11.5)

A test decapsulates without the secret key because it chooses the hash function. Near its end, every tag holds its own
message, under a pad that is a secret random function of the salt and the beginning of the tag. That beginning is so
long that it never repeats for one salt. So each pad is used once, and the tags are as random as before.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bit Bits)
open OneInstance (ℓB)
variable {L : Level}

/-- The paper's Γ. -/
abbrev Pads (L : Level) : Type := Bits (Fin 320 ⊕ Fin 1456) → L.Message

abbrev Tag : Type := Bits (Fin 1856)

/-- The first 1456 bits of a tag. -/
def beginning (tag : Tag) : Bits (Fin 1456) := fun i => tag (i.castLE (by decide))

variable [L.Listed]

/-- The bits that follow them, one for each bit of a message. -/
def messagePlace (p : Fin ℓB × Fin L.ℓA) : Fin 1856 :=
  ⟨1456 + finProdFinEquiv p, by have : _ < 16 * L.ℓA := (finProdFinEquiv p).2; have := L.sizes; omega⟩

theorem messagePlace_injective : Injective (messagePlace (L := L)) := fun _ _ same =>
  finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel (Fin.mk.inj same)))

theorem beginning_extend (w : L.Message) (tag : Tag) : beginning (extend messagePlace w tag) = beginning tag :=
  funext fun i => extend_apply' _ _ _ fun ⟨_, same⟩ => by have := Fin.mk.inj same; omega

/-- The sender's randomness `r`, with `w` at those places of the tag. -/
def withEnd (r : Bits L.CoinPosition) (w : L.Message) : Bits L.CoinPosition :=
  r ∘ inl ⧺ extend messagePlace w (r ∘ inr ∘ inl) ⧺ r ∘ inr ∘ inr

/-- Put the message of `x` into the tag of `r`. -/
def retag (Γ : Pads L) (x : L.Point) (r : Bits L.CoinPosition) : Bits L.CoinPosition :=
  withEnd r (x ∘ inr + Γ (x ∘ inl ⧺ beginning (r ∘ inr ∘ inl)))

/-- The salt of a core ciphertext, and the message in its tag. -/
def fromTag (Γ : Pads L) (core : Bits L.CiphertextPosition₂) : L.Point :=
  core ∘ inl ⧺ (core ∘ inr ∘ inl ∘ messagePlace + Γ (core ∘ inl ⧺ beginning (core ∘ inr ∘ inl)))

/-- **The message can be read from the tag.** -/
theorem fromTag_retag (Γ : Pads L) (A pk) (x : L.Point) (r) : fromTag Γ (L.coreOf A pk x (retag Γ x r)) = x := by
  refine Eq.trans (congrArg (x ∘ inl ⧺ ·) (funext fun p => ?_)) (elim_comp_inl_inr x)
  show extend messagePlace _ _ (messagePlace p) + Γ (x ∘ inl ⧺ beginning (extend messagePlace _ _)) p = _
  rw [messagePlace_injective.extend_apply, beginning_extend]
  exact CharTwo.add_cancel_right _ _

set_option exponentiation.threshold 1500 in
/-- For no salt do two messages have tags with the same beginning. -/
theorem beginnings_differ : (unif (L.Point → Bits L.CoinPosition)).pr
    (fun F => ¬ Injective fun x : L.Point => x ∘ inl ⧺ beginning (F x ∘ inr ∘ inl)) ≤ 1 / 2 ^ 336 := by
  have pair (p : L.Point × L.Message) : (unif (L.Point → Bits L.CoinPosition)).pr (fun F => p.1 ≠ p.1 ∘ inl ⧺ p.2 ∧
      beginning (F (p.1 ∘ inl ⧺ p.2) ∘ inr ∘ inl) = beginning (F p.1 ∘ inr ∘ inl)) ≤ 1 / 2 ^ 1456 := by
    refine (isPart_update (K := fun _ => Bits L.CoinPosition) (p.1 ∘ inl ⧺ p.2)).pr_le fun F => ?_
    have uniform := pr_unif_comp (law_restrict (Ω := Bit)
      (e := fun i : Fin 1456 => (inr (inl (i.castLE (by decide))) : L.CoinPosition))
      fun _ _ same => Fin.castLE_injective _ (inl.inj (inr.inj same))) (· = beginning (F p.1 ∘ inr ∘ inl))
    rw [pr_bits_eq, Fintype.card_fin] at uniform
    exact (Law.pr_mono _ fun r ⟨other, same⟩ => by rwa [update_self, update_of_ne other] at same).trans uniform.le
  refine (Law.pr_mono _ fun F repeats => ?_).trans ((Law.pr_exists_le_card_mul_const _ pair).trans ?_)
  · obtain ⟨x, x', same, other⟩ := not_injective_iff.1 repeats
    have salt : x ∘ inl ⧺ x' ∘ inr = x' :=
      (congrArg (· ⧺ x' ∘ inr) (congrArg (· ∘ inl) same)).trans (elim_comp_inl_inr x')
    exact ⟨(x, x' ∘ inr), by simp only [salt]; exact ⟨other, (congrArg (· ∘ inr) same).symm⟩⟩
  · have few : Fintype.card (L.Point × L.Message) ≤ 2 ^ 1120 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have := L.sizes
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ℓB]
      omega
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (by positivity)).trans (by norm_num)

/-- **The new tags look like the old ones**, even to someone who sees them all. -/
theorem tags_look_random (φ : (L.Point → Bits L.CoinPosition) → ℝ) (prob : ∀ F, φ F ∈ Set.Icc 0 1) :
    |(unif _).ex φ - (unif (Pads L)).ex fun Γ =>
      (unif (L.Point → Bits L.CoinPosition)).ex fun F => φ fun x => retag Γ x (F x)| ≤ 1 / 2 ^ 336 := by
  have one := isPart_extend (B := Bit) (messagePlace_injective (L := L))
  have ends : IsPart (fun (F : L.Point → Bits L.CoinPosition) x => F x ∘ inr ∘ inl ∘ messagePlace)
      fun F (w : L.Point → L.Message) x => withEnd (F x) (w x) :=
    ⟨fun F w => funext fun x => one.get_set _ _,
      fun F => funext fun x => (congrArg (F x ∘ inl ⧺ · ⧺ F x ∘ inr ∘ inr) (one.set_get (F x ∘ inr ∘ inl))).trans
        (funext (by rintro (_ | _ | _) <;> rfl)),
      fun F _ _ => funext fun x => congrArg (F x ∘ inl ⧺ · ⧺ F x ∘ inr ∘ inr) (one.set_set ..)⟩
  have redrawn : (unif _).ex φ = (unif (L.Point → Bits L.CoinPosition)).ex fun F =>
      (unif (L.Point → L.Message)).ex fun w => φ fun x => withEnd (F x) (w x) := congrArg (·.ex φ) (ends.law_eq id)
  rw [redrawn, Law.ex_comm (unif (Pads L))]
  refine (abs_ex_sub_le_pr _ _ (fun _ => ex_mem_Icc fun _ => prob _) (fun _ => ex_mem_Icc fun _ => prob _)
    fun F distinct => ?_).trans (beginnings_differ (L := L))
  exact (ex_unif_comp ((law_comp (law_restrict (Ω := L.Message) (not_not.1 distinct)) _).trans
    (law_add_left fun x : L.Point => x ∘ inr)) fun w => φ fun x => withEnd (F x) (w x)).symm

end EitherKEM.LWE

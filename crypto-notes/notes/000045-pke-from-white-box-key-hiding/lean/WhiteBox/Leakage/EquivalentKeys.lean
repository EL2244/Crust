import WhiteBox.Background.Spelling
import WhiteBox.Cipher.Time
import WhiteBox.Statements.Leakage
import WhiteBox.Universal

/-!
# Losing the key among equivalent keys (Theorem 6.3(b))

With linear round permutations, one can add a constant `d ℓ` to every entry of table `ℓ` and make up for it later. This
gives `2^(bL)` keys for the same cipher. A compiler that publishes a random one of them gives no clue as to which was the
original.
-/

set_option synthInstance.maxSize 1000

noncomputable section
namespace WhiteBox
open Complexity Cryptography Function Generator

/-! ## Equivalent keys -/

section
variable {p : Params} (P : Rounds p) (d : Entries p)

/-- The difference that the constants make to each state. -/
def drift : Fin (p.L + 1) → Block p := state P (constTables d) 0

/-- The key `d · k`. -/
def shiftKey (k : Key p) : Key p :=
  (fun ℓ c => k.1 ℓ (c + addr (drift P d ℓ.castSucc)) + d ℓ, fun j => k.2 j + drift P d (Fin.last p.L) (j.castLE p.fits.2))

theorem shiftKey_involutive : Involutive (shiftKey P d) := fun k => by simp only [shiftKey, add_add_cancel_right]

/-- Different constants give different keys: the first difference shows in its own table. -/
theorem shiftKey_injective (k : Key p) : Injective (shiftKey P · k) := fun d d' same => funext fun ℓ => by
  induction ℓ using WellFoundedLT.induction with
  | _ ℓ ih =>
    have drifts : drift P d ℓ.castSucc = drift P d' ℓ.castSucc := state_congr ih
    simpa only [shiftKey, drifts, add_right_inj] using congrArg (·.1 ℓ 0) same

variable {P}

theorem encrypt_shiftKey (xor : p.UsesXor) (full : p.n' = p.n) (linear : ∀ ℓ x y, P ℓ (x + y) = P ℓ x + P ℓ y) (k : Key p)
    (v : Block p) : encrypt P (shiftKey P d k) v = encrypt P k v := by
  have pad (y z : Str p.b) : withWord (p := p) 0 (y + z) = withWord 0 y + withWord 0 z :=
    funext fun i => by simp only [withWord, Pi.add_apply]; split_ifs <;> rfl
  have states (ℓ) : state P (shiftKey P d k).1 v ℓ = state P k.1 v ℓ + drift P d ℓ := by
    induction ℓ using Fin.induction with
    | zero => exact (congrArg _ (add_zero v).symm).trans (linear 0 v 0)
    | succ ℓ ih =>
      have entry (x : Block p) : (shiftKey P d k).1 ℓ (addr (x + drift P d ℓ.castSucc)) = k.1 ℓ (addr x) + d ℓ :=
        congrArg (k.1 ℓ · + d ℓ) (add_add_cancel_right (addr x) _)
      rw [drift, state_succ, state_succ, state_succ, ih, ← linear, lookup_xor xor, lookup_xor xor,
        lookup_xor xor, entry, pad, add_add_add_comm]
      rfl
  funext i
  simp only [encrypt, whiten, states]
  split_ifs with whitened
  · exact (by decide : ∀ x z K : F2, x + z + (K + z) = x + K) _ _ _
  · exact absurd i.2 (by omega)

end

/-! ## The compiler -/

variable {p : ℕ → Params} (B : Spelling fun t => Fin ((p t).L + 1) → Fin (p t).a → Fin ((p t).n - (p t).a) → F2)
  (D : Spelling fun t => Entries (p t)) (K : Spelling fun t => Key (p t))

/-- The round permutations are random shears. -/
def shears (t : ℕ) (ρ₀ : Str (B.length t)) : Rounds (p t) := fun ℓ => shear (B.read t ρ₀ ℓ)

/-- The public string consists of the coins for the shears, and of the key `d · k` for a random `d`. -/
def equivalentKey (t : ℕ) : Generator (p t) where
  r₀ := B.length t
  r₁ := D.length t
  length := B.length t + K.length t
  key ρ := ρ.2.1
  pub ρ := Fin.append ρ.1 (K.write t (shiftKey (shears B t ρ.1) (D.read t ρ.2.2) ρ.2.1))
  round W := shears B t (left W)
  inverse W := shears B t (left W)
  program W := encrypt (shears B t (left W)) (K.read t (right W))
  inverse_round _ _ := shear_involutive _

theorem equivalentKey_isCompiler (t : ℕ) : (equivalentKey B D K t).IsCompiler :=
  ⟨fun _ _ _ => rfl, fun (_ : Str (B.length t)) _ _ => by simp only [equivalentKey, left_append],
    fun _ _ _ => (List.ofFn_fin_append ..).symm ▸ List.prefix_append ..⟩

theorem equivalentKey_error {t : ℕ} (xor : (p t).UsesXor) (whitened : (p t).n' = (p t).n) :
    (equivalentKey B D K t).error = 0 :=
  Law.pr_eq_zero _ fun (ρ, v) => not_not.2 <| by
    simp only [equivalentKey, left_append, right_append, K.read_write]
    exact encrypt_shiftKey _ xor whitened (fun _ => shear_add _) ..

theorem equivalentKey_hasUniformAccess (long : ∀ t, ((p t).a + (p t).b) * (p t).L + 2 * t ≤ (p t).n) :
    HasUniformAccess (equivalentKey B D K) := by
  refine universal_rounds_give_uniform_access p _ _ (fun t => (examples_of_universal_rounds (p t) 1).2.2)
    (Negligible.zero.of_le (.of_forall fun t => abs_nonpos_iff.2 (statDist_eq_zero_iff.2 ?_))) long
  simp only [equivalentKey, left_append]
  refine (law_fst (shears B t)).trans ?_
  unfold shears
  simp only [← law_comp (B.law_write t), B.read_write]
  rfl

theorem equivalentKey_unbreakable (t : ℕ) (A) :
    success A (equivalentKey B D K t).withoutLeakage ≤ 1 / 2 ^ ((p t).b * (p t).L) := by
  rw [success, withoutLeakage, ex_law, ex_unif_pair]
  refine Law.ex_le_const _ fun ρ₀ => ?_
  let P := shears B t ρ₀
  let guess (k : Key (p t)) : Law (Key (p t)) := A (Fin.append ρ₀ (K.write t k))
  calc _ = (unif (Entries (p t))).ex fun d => (unif (Key (p t))).ex fun k => (guess (shiftKey P d k)).pr (· = k) := by
        rw [ex_unif_pair, Law.ex_comm]
        exact (ex_unif_comp (D.law_write t) _).symm.trans (by simp only [equivalentKey, D.read_write]; rfl)
    _ = (unif (Entries (p t))).ex fun d =>
          ((unif (Key (p t))).bind fun k => (guess k).map (k, ·)).pr fun z => z.2 = shiftKey P d z.1 :=
        Law.ex_congr _ fun d => by
          rw [← ex_unif_comp (law_bijective (shiftKey_involutive P d).bijective)]
          simp only [shiftKey_involutive P d _, Law.pr_bind, Law.pr_map]
    _ ≤ _ := (Law.ex_comm ..).trans_le <| Law.ex_le_const _ fun z =>
        ((unif _).pr_mono (E' := (· = invFun (shiftKey P · z.1) z.2)) fun d (same : z.2 = shiftKey P d z.1) =>
          same ▸ (leftInverse_invFun (shiftKey_injective P z.1) d).symm).trans_eq (by simp [pr_unif_eq, pow_mul])

section
variable {α : Type} {e : α → Tree} {t : α → ℕ} {ρ₀ : ∀ a, Str (B.length (t a))} {ℓ : ∀ a, Fin ((p (t a)).L + 1)}
  {x : ∀ a, Block (p (t a))} (hp : PParams e fun a => p (t a)) (ht : PTime e t) (hρ₀ : PTime e ρ₀)
include hp ht hρ₀

@[ptime] theorem ptime_shears (hℓ : PTime e ℓ) (hx : PTime e x) : PTime e fun a => shears B (t a) (ρ₀ a) (ℓ a) (x a) := by
  unfold shears shear; ptime

@[ptime] theorem ptime_state_shears {T : ∀ a, Tables (p (t a))} (hT : PTime e T) (hx : PTime e x) (hℓ : PTime e ℓ) :
    PTime e fun a => state (shears B (t a) (ρ₀ a)) (T a) (x a) (ℓ a) :=
  Time.plain_iff.1 (hp.state (.of_ptime (by ptime)) hT hx hℓ)

end

theorem equivalentKey_isEfficient (hp : PParams enc p) (s : Setting) : IsEfficient s (equivalentKey B D K) := by
  refine isEfficient_iff.2 ⟨hp, ?_, ?_, ?_, .of_ptime ?_, .of_ptime ?_, .of_ptime ?_, .of_ptime ?_, .of_ptime ?_⟩ <;>
    dsimp only [equivalentKey, Coins, shiftKey, drift, encrypt] <;> ptime

end WhiteBox

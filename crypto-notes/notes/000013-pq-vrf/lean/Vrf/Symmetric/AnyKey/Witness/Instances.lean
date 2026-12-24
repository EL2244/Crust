import Vrf.Symmetric.AnyKey.Main
import Vrf.Vole.Sound.Witness.Real
/-! # The premises hold together, honest proofs pass, and each premise of uniqueness is needed -/
noncomputable section
namespace Vrf.Symmetric.AnyKey.Witness
open Classical Vrf.Core Vole AsconVrf Fintype
open Common hiding beside right
open Vrf.Math (Gf)

/-! ## The crate on bytes, for inputs that are strings -/
theorem nv_le (s : Coded.Size) : Cipher.nv (Coded.P s Bytes) ≤ 2 ^ 25 := by
  obtain ⟨-, τ, -, -, -, -, -, h⟩ := s.bounds Bytes
  have a : ∑ i, 2 ^ (s.G.n i + 1) * (2 * Cipher.blocks (Coded.P s Bytes) i + 4) ≤ 14 * (2 ^ 16 * 22) :=
    (Finset.sum_le_card_nsmul _ _ (2 ^ 16 * 22) fun i _ => Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by have := h i; omega))
      (by have := h i; omega)).trans (by rw [Finset.card_univ, card_fin]; exact Nat.mul_le_mul_right _ τ)
  have b : card s.G.E = 312 := by simpa using Coded.sum_index s fun _ => (1 : ℕ)
  have c (x y : ℕ) (h : x ≤ 14 * (2 ^ 16 * 22)) (e : y = 312) : x + 4 * y + 4 * (128 + 712 + 8 + 4 + 904) + 1280 + 16 ≤ 2 ^ 25 := by omega
  unfold Cipher.nv
  rw [show (Coded.P s Bytes).tl = 712 from rfl, show (Coded.P s Bytes).dm = 8 from rfl, show (Coded.P s Bytes).nq = 904 from rfl,
    show (Coded.P s Bytes).nh = 1280 from rfl]
  with_reducible exact c _ _ a b
/-- After 2^64 classical calls, or 2^32 quantum queries in sequence, a fork has chance below 2^-61. -/
theorem forks_small (s : Coded.Size) (e : Effort) (he : e = .classical (2 ^ 64) ∨ e = .quantum (2 ^ 32) (2 ^ 32) 0) (A)
    (f : e.Fits Qrom.all (A ())) : (Coded.scheme s id).forks (Coded.world s) A ≤ 1 / 2 ^ 61 := by
  have n : ((2 + 1) * (640 + Cipher.nv (Coded.P s Bytes)) + 653 : ℕ) ≤ 2 ^ 28 := by have := nv_le s; omega
  have w : e.work ((2 + 1) * (640 + Cipher.nv (Coded.P s Bytes)) + 653) ≤ 5 * 2 ^ 64 := (work_mono e n).trans <| by
    rcases he with rfl | rfl
    · norm_num [Effort.work]
    · have a : √((0 + 2 ^ 28 : ℕ) : ℝ) = 2 ^ 14 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
      have b : √(((2 ^ 32 : ℕ) : ℝ) * (2 ^ 32 : ℕ)) = 2 ^ 32 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
      rw [Effort.work, Core.work, a, b]; norm_num
  refine ((onBytes s _ id Function.injective_id).2.2.1.forks e A f).trans ((figures _ e 2 (w.trans ?_)).trans ?_)
  · rcases he with rfl | rfl <;> norm_num
  · calc _ ≤ 1.01 * (5 * 2 ^ 64) / 2 ^ 128 := by gcongr
      _ ≤ (1 / 2 ^ 61 : ℝ) := by norm_num
/-- An honest proof is missing or refused with chance at most 2^-1044. -/
theorem honest (s : Coded.Size) (x : Bytes) : let U := (Coded.scheme s id).lasting 1 false
    ((Coded.scheme s id).system U).chance (Coded.world s) (Scheme.gaps U fun _ _ => True) (fun _ => pure (0, x, ())) ≤ 1 / 2 ^ 1044 :=
  (onBytes s _ id Function.injective_id).2.2.2.gaps ..
/-- Two inputs with one string share the points of their outputs, and a statement shares its salt with its name. -/
theorem shared_points (s : Coded.Size) (pk y) (t : St Bool) : Coded.address s (fun _ : Bool => []) (.inr ((pk, true), y)) =
    Coded.address s (fun _ : Bool => []) (.inr ((pk, false), y)) ∧ Coded.address s (fun _ : Bool => []) (.inl (.inr (.inl (.salt t)))) =
    Coded.address s (fun _ : Bool => []) (.inl (.inr (.inl (.salt t.name)))) := ⟨rfl, rfl⟩

/-! ## Hashed trees at 9 trees and 112 bits -/
abbrev F (z : Sizes) (co : Coins z.Key z.Sent) := lean Unit (Crt.even 9 112) 136 z co 0
theorem digests : let L := F (Real.sizes (2 ^ 48 / 9) 64) (.derived ())
    L.toForm.Page 112 ∧ L.toForm.Ground 112 ∧ (∃ y ∈ Count.sets, L.Shaped y) ∧ 2 ^ 256 ≤ card L.z.Salt :=
  ⟨Real.page (by decide) _ rfl rfl (Real.card_bits 256).ge, grinds _ _ (by norm_num) rfl rfl,
    ⟨(9, 112, 17), by decide +kernel, rfl, Real.card_bits _, by decide⟩, (Real.card_bits 256).ge⟩
abbrev S₀ := (F (Real.sizes 1 1) (.derived ())).S
abbrev Scripts := Script (S := S₀) (rel Unit (Gf 128)) Real.Long
instance : Finite (St Unit) := .of_injective (fun s : St Unit => (s.pk, s.y, s.d, s.h)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ e => by
  simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl
instance : Finite S₀.First := haveI : Fintype S₀.Fix := inferInstance; inferInstance
instance : Finite Scripts := inferInstanceAs (Finite ((St Unit × Real.Long × S₀.First × Unit) ×
  Option ((Fin 4 → Gf 128) × (Fin 4 → Gf 128) × Unit) × (Fin 1 → Option Unit) × Option ((Fin 8 → Gf 128) × Gf 128)))
def script (σ : Real.Long) : Scripts := ((⟨0, (), 0, 0, 0, ()⟩, σ, (0, 0, 0), ()), none, fun _ => none, none)
instance : Fintype Scripts := .ofFinite _
instance : Nonempty Scripts := ⟨script 0⟩
/-- For one input, a running transcript fits into a finite set of digests. -/
theorem running : let L := F ⟨Real.Long, Unit, Scripts, Unit, 2 ^ 32, 2 ^ 48 / 9, 2 ^ 64, false, false⟩ (.derived ())
    L.toForm.Page 112 ∧ L.toForm.Ground 112 ∧ (∃ y ∈ Count.sets, L.Shaped y) ∧ Nonempty (Script (S := L.S) L.R L.z.Salt ↪ L.z.D) :=
  ⟨Real.page (by decide) _ rfl rfl ((Real.card_bits 256).ge.trans (card_le_of_injective script fun _ _ e => congrArg (·.1.2.1) e)),
    grinds _ _ (by norm_num) rfl rfl, ⟨(9, 112, 17), by decide +kernel, rfl, Real.card_bits _, by decide⟩, ⟨.refl _⟩⟩

/-! ## A frame with one bit -/
/-- The keys that open the only public key are those in O, and a key is its own value. -/
@[reducible] def bit (O : Bool → Prop) : Frame (fun _ : Empty => Unit) (fun _ : Empty => Unit) Bool Unit :=
  ⟨Unit, Bool, Unit, Bool, Unit, Unit, Unit, pure ((), false), fun _ => (), fun _ => pure (), fun _ _ => pure (), fun _ _ _ => pure (),
    fun _ _ => O, fun k _ => k, fun _ k => pure k, fun _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩
/-- The proof is the witness. -/
def shown {S : Type} (rel : S → Bool → Prop) : Nizk.System rel (fun _ : Empty => Unit) Bool Unit :=
  { prove := fun _ w => pure (some w), verify := fun s w => pure (rel s w), once := False, σ := Unit, start := (), set := fun _ _ => none,
    simulate := fun _ u => pure (none, u), secret := fun _ => (), guess := fun _ _ => [], extract := fun _ _ w => some w }
abbrev none' : Env (Empty ⊕ Empty) (Two (fun _ => Unit) fun _ => Unit) := .fixed fun | .inl _ | .inr _ => ()
/-- The constraints say that the witness is the value. -/
abbrev Γ (O) := shown fun (s : (bit O).St) w => s.y = w
def both (O) (_ : Unit) : Nizk.World (fun _ : Empty => Unit) (fun _ : Empty => Unit) (List ((bit O).core (Γ O)).Claim) :=
  pure [((), (), false, false), ((), (), true, true)]
theorem wrong_both (O) : ((bit O).core (Γ O)).wrong none' (bit O).truth (both O) = 1 := by
  refine Nizk.pr_one _ ?_
  have (t u v : Option Bool) (a : u = some false) (b : v = some true) : (u ≠ none ∧ u ≠ t) ∨ (v ≠ none ∧ v ≠ t) ∨ False := by
    subst a b; rcases t with _ | _ | _ <;> simp
  exact this _ _ _ (if_pos (@decide_eq_true _ (propDecidable _) rfl)) (if_pos (@decide_eq_true _ (propDecidable _) rfl))
theorem sound_both (O c₀) : (Γ O).sound none' ((bit O).liar (Γ O) c₀ (both O)) = 0 :=
  Nizk.pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun _ _ h => h.2 ⟨_, rfl⟩)
/-- With two keys that open, a sound proof for constraints that force the value still admits two values. -/
theorem needs_binding (c₀) : let O := fun _ => True
    (bit O).Forces (fun s w => s.y = w) ∧ ((bit O).core (Γ O)).wrong none' (bit O).truth (both O) = 1 ∧
    (Γ O).sound none' ((bit O).liar (Γ O) c₀ (both O)) = 0 :=
  ⟨fun s _ _ => ⟨s.y, trivial, rfl⟩, wrong_both _, sound_both _ c₀⟩
/-- With one key that opens, constraints that do not force it admit two values. -/
theorem needs_forcing (c₀) : let O := (· = false)
    ((bit O).core (Γ O)).wrong none' (bit O).truth (both O) = 1 ∧ (Γ O).sound none' ((bit O).liar (Γ O) c₀ (both O)) = 0 ∧
    (bit O).ambiguous (Γ O) none' (both O) = 0 :=
  ⟨wrong_both _, sound_both _ c₀, Nizk.pr_zero _ (by
    rintro (⟨_, _, n, rfl, rfl⟩ | ⟨_, _, n, rfl, rfl⟩ | h); exacts [n rfl, n rfl, h])⟩
end Vrf.Symmetric.AnyKey.Witness

import Vrf.Symmetric.Rows.Proof.Games
import Vrf.Symmetric.Sharp.Main
/-! # Ascon's 128-bit form on an ideal permutation -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vrf.Core.Proof Vole Function Fintype Ascon128 Ascon
open Common hiding beside right put
variable {In : Type}

theorem key_inj : Injective (key : Blk → Ascon.Key F2) := fun k k' e => funext fun i => by
  by_cases c : i.val < 64
  · simpa [key, Ascon128.lane, wire, ZMod.val_natCast, Nat.mod_eq_of_lt c] using congrFun (congrArg Prod.fst e) i.val
  · have := congrFun (congrArg Prod.snd e) (i.val - 64 : ℕ)
    simp only [key, Ascon128.lane, ZMod.val_natCast, Nat.mod_eq_of_lt (show i.val - 64 < 64 by omega),
      show 64 + (i.val - 64) = i.val by omega, wire, i.2, dif_pos] at this
    exact this
def keyHom : Blk →+ Ascon.Key F2 := .mk' key fun a b =>
  have w (n) : wire (a + b) n = wire a n + wire b n := by unfold wire; split_ifs <;> simp
  Prod.ext (funext fun _ => w _) (funext fun _ => w _)
/-- The mode of Ideal/Statement.lean, with keys as strings. -/
@[reducible] def shortMode (In : Type) : Ideal.Mode (Z := Hash In) (fun _ => Block) (fun _ : Empty => Unit) Blk :=
  let out : Blk →+ Block := ((AddMonoidHom.mk' lin lin_add).comp (AsconVrf.putHom 3)).comp keyHom
  { X := Block, Key := Blk, S := Blk, R := Block, In := In, inn := (AsconVrf.putHom 1).comp keyHom, out := out, offset := id
    seedAt := .inl, inputAt := fun pk x => .inr (pk, x), block := fun _ v => v, counts := fun _ => true
    commit := fun s k => (AsconVrf.short In _).commit s (key k), target := fun pk => pure fun k => pk.2 - out k }
def beside₀ : (c : Hash In ⊕ Bool × Block) → Prog _ (shortMode In).Ans (OnP In c)
  | .inl z => Common.call (R := (shortMode In).Ans) (.inl (.inl z)) | .inr c => Common.call (R := (shortMode In).Ans) (.inr c)
set_option exponentiation.threshold 600 in
theorem shortListing : ShortListing := fun In B => by
  refine ⟨fun E => ?_, fun u h n g m hu b => ?_⟩
  · rw [listing_via _ (via_filled E (both Ascon.P)) (shortOn In) (kg := (Ascon128.short In).keygen) (v := ((Ascon128.short In).keyed id).value)
      rfl fun _ _ _ => rfl]
    simp only [computed_eq]
  intro W
  let M := shortMode In
  let E₀ : Env Empty fun _ => Unit := .fixed fun _ => ()
  obtain ⟨ok, -, -, -, -⟩ := Ideal.Main.short In Empty (fun _ => Unit) E₀
  have N : card M.Key = 2 ^ 128 := card_blk
  have out : Injective M.out := fun a b h => key_inj <| by
    have : put 3 (key a) = put 3 (key b) := by
      rw [← unlin_lin (put 3 (key a)), show lin (put 3 (key a)) = lin (put 3 (key b)) from h, unlin_lin]
    exact Prod.ext (congrFun this 3) (congrFun this 4)
  have c := cut _ _ _ (shortOn In) B m b.list
  rw [← c.1]
  generalize (fun k => List.take m <$> B k) = B' at c
  rw [listing_via beside₀ (((Via.left (E' := E₀)).onLeft _).congr fun | .inl _ => via_call .. | .inr _ => rfl) (shortOn In)
    (kg := M.keyed.keygen) (v := M.keyed.value) rfl fun _ _ _ => rfl]
  have cl {o o'} {k} (h₁ : ∀ z, (o' (.inl (.inl (.inl z)))).toNat ≤ (o (.inl (.inl z))).toNat) (h₂ : ∀ z, (o' (.inl (.inr z))).toNat ≤ (o (.inl (.inr z))).toNat)
      (h₃ : ∀ z, (o' (.inr z)).toNat ≤ (o (.inr z)).toNat) (pk) (c : Law.Calls o (B' pk) k) : Law.Calls o' ((B' pk).via (lifted beside₀)) k :=
    calls_lifted _ (fun | .inl z => Hop.calls_call _ (h₁ z) | .inr z => Hop.calls_call _ (h₂ z)) h₃ c
  have both (pk) : Law.Calls (fun x => onOracle Sum.isLeft x || onValue x) (B' pk) (h + n) := by
    have H := calls_two (h := fun x (_ : Unit) => (·, ()) <$> Common.call x) (k₁ := 1) (k₂ := 1) (c := fun x => onOracle Sum.isLeft x || onValue x)
      (fun x _ => Law.calls_map.2 (Hop.calls_call _ (by cases onOracle Sum.isLeft x <;> cases onValue x <;> simp)))
      (c.2.2 _ _ _ (b.calls pk)) (c.2.2 _ _ _ (b.ask pk)) ()
    rw [serve_still (fun x => Common.call x), via_self, one_mul, one_mul] at H
    exact Law.calls_map.1 H
  have := Sharp.listing _ _ _ _ _ M (fun _ => unif _) E₀ 2 1 (2 / 2 ^ 128) (1 / 2 ^ 128)
    ⟨ok.inn.comp key_inj, ok.inputs, ok.seeds, ok.hashes, fun _ => ⟨trivial, trivial⟩, fun g s k => ok.onto g s (key k),
      fun g P s k => ok.commits g P s (key k)⟩ (whole_fixed _)
    ⟨by norm_num, by rw [N]; norm_num, by rw [N, (AddMonoidHom.ker_eq_bot_iff _).2 out]; norm_num⟩
    (fun g => (Qrom.Modes.set_le _ (k := 1) (by simp [M])).trans (by rw [N]; norm_num)) (fun pk => (B' pk).via (lifted beside₀)) u (h + n) n g m
    ⟨fun pk => (cl (fun _ => le_rfl) (fun _ => le_rfl) (fun | .output _ | .act _ => le_rfl | .peek a => a.elim) pk
        (c.2.2 _ _ _ (hu pk))),
      fun pk => (cl (fun _ => le_rfl) (fun _ => le_rfl) (fun | .output _ | .act _ | .peek _ => le_rfl) pk
        (both pk)),
      fun pk => cl (fun _ => le_rfl) (fun _ => le_rfl) (fun | .output _ | .act _ | .peek _ => le_rfl) pk (c.2.2 _ _ _ (b.ask pk))⟩
    (fun pk => cl (fun _ => le_rfl) (fun _ => le_rfl) (fun | .output _ | .act (.inr _) | .peek _ => le_rfl | .act (.inl a) => a.elim) pk
      (c.2.2 _ _ _ (b.guess pk))) fun pk => Nizk.leaves_via (c.2.1 pk) _
  refine this.trans ?_
  have fat : M.fat (fun _ => unif _) E₀ 1 = 0 := by
    rw [Ideal.Mode.fat, Env.Pr, LawfulMonad.bind_assoc, Ideal.law_sample_true]
    refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_zero_iff.1 (mean_le _ fun pk _ => ?_)))
    show Env.law _ (pure _) True ≤ 0
    rw [Env.law_pure, ← mean_ind_true, mean_pure, ind_neg]
    rintro ⟨x, hx⟩
    exact absurd ((Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => out (sub_right_injective (ha.trans hb.symm))) (not_le.2 hx)
  have r : (Nat.card M.out.range : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 192 := by
    have := Nat.card_le_card_of_surjective _ M.out.rangeRestrict_surjective
    rw [Nat.card_eq_fintype_card (α := M.Key), N] at this
    exact (div_le_div_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 128 by exact_mod_cast this) (by positivity)).trans (by norm_num)
  have cx : card M.X = 2 ^ 320 := AsconVrf.card_block
  rw [fat, Ideal.Mode.meets, Ideal.Mode.rare, N, cx]
  have := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (n.choose 2))
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, W] at this ⊢
  generalize (Nat.card M.out.range : ℝ) = z at this ⊢
  ring_nf at this ⊢; linarith
end Vrf.Symmetric.Rows

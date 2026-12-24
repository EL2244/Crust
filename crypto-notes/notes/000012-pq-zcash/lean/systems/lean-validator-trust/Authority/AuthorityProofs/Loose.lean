import Validator.Aes
import Authority.AuthorityProofs.PlanSeats
import Validator.ValidatorProofs.Const
import Validator.ValidatorProofs.Unif
import Validator.ValidatorProofs.Sponge
import Join.ShortLink
/-! The slack bound on bytes: counting only; any maps would do. -/
open Finset LoggedLedger.ApprovalProof Classical
set_option linter.deprecated false
set_option exponentiation.threshold 1000
set_option maxRecDepth 8000
namespace ByteValidator
/-- A port on some Y_u opens on a key of Fz, or on another Y. -/
def Loose {U : Type} (Fz : Str → Str) (hm : Str) (Y : U → Str) : Prop := ∃ u k k', k.length = 32 ∧ k'.length = 32 ∧
  ((∃ z, z.length = 32 ∧ lk hm k (Y u) = lk hm k' (Fz z)) ∨ ∃ u' ≠ u, lk hm k (Y u) = lk hm k' (Y u'))
namespace ExecLedger
def ws (n : ℕ) (s : Str) : Fin n → F := fun i => phi (F.word s i)
theorem ws_inj {n} {s t : Str} (a : s.length = 16 * n) (b : t.length = 16 * n) (e : ws n s = ws n t) : s = t := lane_ext (a.trans b.symm) fun i l => by
  have := F.mk.inj (phi_bij.1 (congrFun e ⟨i / 2, by omega⟩))
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  exacts [(show 2 * (i / 2) = i by omega) ▸ this.1, (show 2 * (i / 2) + 1 = i by omega) ▸ this.2]
theorem ws_bij : Function.Bijective fun s : Wd 144 => ws (7 + 3 - 1) s.1 := (Fintype.bijective_iff_injective_and_card _).2
  ⟨fun s t e => Subtype.ext (ws_inj s.2 t.2 e), by rw [wd_card, Fintype.card_fun, F.card, Fintype.card_fin]; norm_num⟩
def Pk (k : Wd 32) : Fin 7 → F := fun j => phi (F.word (aes k.1 (blk j)) 0)
theorem lk_eq {hm Y Y' : Str} {k k' : Wd 32} (e : lk hm k.1 Y = lk hm k'.1 Y') : Pk k + hankel (.refl _) (.refl _) (ws (7 + 3 - 1) hm) (ws 3 Y) =
    Pk k' + hankel (.refl _) (.refl _) (ws (7 + 3 - 1) hm) (ws 3 Y') := funext fun j => by
  have e := List.map_inj_left.1 (peel (by simp [Function.comp_def]) (congrArg (· ++ []) e)).1 j (List.mem_range.2 j.2)
  have e := congrArg phiE (wordEquiv.symm.injective (Subtype.ext e))
  rw [map_add, map_add, ← phiE_symm, ← phiE_symm, phiE.apply_symm_apply, phiE.apply_symm_apply, phiE_apply, phiE_apply, sum_eq, sum_eq, Finset.sum_range, Finset.sum_range] at e
  simpa [Pk, hankel, full_apply, ws, add_comm] using e
end ExecLedger
open ExecLedger
/-- **The slack bound.** Y_u is 47 uniform bytes and a zero, hm is uniform. -/
theorem loose_le {U : Type} [Fintype U] (hU : Fintype.card U ≤ 2 ^ 250) (Fz : Str → Str) {i : Fintype ((U → Wd 47) × Wd 144)} :
    PolyMultLevels.Pr (fun x : (U → Wd 47) × Wd 144 => Loose Fz x.2.1 fun u => (x.1 u).1 ++ [0]) ≤ Fintype.card U / 2 ^ 119 := by
  have un : Univ fun g : Wd 144 => hankel (B := F) (.refl (Fin 7)) (.refl (Fin 3)) (ws (7 + 3 - 1) g.1) := fun v n c => by
    refine le_trans (le_of_eq ?_) (hankel_univ (.refl _) (.refl _) v n c)
    unfold ClaimLayer.Pr
    rw [Fintype.card_of_bijective ws_bij]
    exact congrArg (fun x : ℕ => (x : ℝ) / _) (card_bijective _ ws_bij (by simp))
  have := Link.short_indep (Acc := U) Pk (fun z : Wd 32 => ws 3 (Fz z.1)) un (fun y : Wd 47 => ws 3 (y.1 ++ [0])) (by positivity)
    (Link.atom_inj _ fun s t e => Subtype.ext (List.append_cancel_right (ws_inj (by simp [s.2]) (by simp [t.2]) e)))
  obtain rfl := Subsingleton.elim (instFintypeProd _ _) i
  refine (PolyMultLevels.Pr_mono ?_).trans (this.trans ?_)
  · rintro x ⟨u, k, k', a, b, ⟨z, d, e⟩ | ⟨u', n, e⟩⟩
    exacts [.inl ⟨u, ⟨z, d⟩, ⟨k, a⟩, ⟨k', b⟩, lk_eq e⟩, .inr ⟨u, u', n.symm, ⟨k, a⟩, ⟨k', b⟩, lk_eq e⟩]
  · have : (Fintype.card U : ℝ) ≤ 2 ^ 250 := by exact_mod_cast hU
    have : (0 : ℝ) ≤ Fintype.card U := Nat.cast_nonneg _
    rw [wd_card, wd_card, F.card, Fintype.card_fin]
    push_cast
    nlinarith
/-- The same on the statement's coins, for any number of keys. -/
theorem loose_all {U A B B' C : Type} [Fintype U] [Fintype A] [Fintype B] [Fintype B'] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty B'] [Nonempty C]
    (Fz : Str → Str) {i : Fintype (Wd 144 × A × (U → B × B' × Wd 47) × C)} :
    PolyMultLevels.Pr (fun x : Wd 144 × A × (U → B × B' × Wd 47) × C => Loose Fz x.1.1 fun u => (x.2.2.1 u).2.2.1 ++ [0]) ≤ Fintype.card U / 2 ^ 119 := by
  rcases le_total (Fintype.card U) (2 ^ 250) with h | h
  · let e : Wd 144 × A × (U → B × B' × Wd 47) × C ≃ ((U → Wd 47) × Wd 144) × A × (U → B × B') × C :=
      ⟨fun x => ((fun u => (x.2.2.1 u).2.2, x.1), x.2.1, fun u => ((x.2.2.1 u).1, (x.2.2.1 u).2.1), x.2.2.2),
        fun y => (y.1.2, y.2.1, fun u => ((y.2.2.1 u).1, (y.2.2.1 u).2, y.1.1 u), y.2.2.2), fun _ => rfl, fun _ => rfl⟩
    refine le_trans (le_of_eq ?_) ((Pr_fst (β := A × (U → B × B') × C) _).trans_le (loose_le h Fz))
    unfold PolyMultLevels.Pr
    rw [Fintype.card_congr e]
    exact congrArg (fun x : ℕ => (x : ℝ) / _) (card_equiv e fun x => by simp only [mem_filter, mem_univ]; rfl)
  · have : (2 : ℝ) ^ 250 ≤ Fintype.card U := by exact_mod_cast h
    exact le_trans (div_le_one_of_le₀ (Nat.cast_le.2 (card_le_univ _)) (Nat.cast_nonneg _)) ((one_le_div (by positivity)).2 (le_trans (by norm_num) this))
end ByteValidator
#print axioms ByteValidator.loose_all

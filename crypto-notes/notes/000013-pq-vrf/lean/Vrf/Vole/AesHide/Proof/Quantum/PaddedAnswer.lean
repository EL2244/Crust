import Vrf.Vole.AesHide.Statement.Padded
/-! # The cases of the answer with padded checks -/
noncomputable section
namespace Vrf.Vole.Cipher.Padded
open Classical Common Nizk
variable {P : Params} {G : Type} {RG : G → Type} (ν : ℕ) (l : Shelf P) (s : P.St) (σ : Dg) (y : Kept P)

def below (z : Z P) : Sim P RG (V P z) := (y.shown z).elim (answer ν l z) pure
theorem answer_nil (z) : answer (P := P) (RG := RG) ν [] z = plainly z := by rw [answer]
theorem answer_salt (s') : answer (RG := RG) ν ((s, σ, none) :: l) (.inl (.salt s')) =
    if s' = s then pure σ else answer ν l (.inl (.salt s')) := by rw [answer]
theorem answer_none (z) (h : ∀ s', z ≠ .inl (.salt s')) : answer (RG := RG) ν ((s, σ, none) :: l) z = answer ν l z := by
  rw [answer]; exact fun s' e => h s' e
theorem answer_coins (σ' δ) : answer (RG := RG) ν ((s, σ, some y) :: l) (.inl (.coins σ' δ)) =
    if σ' = y.D.1 then trying (.inl (y.m.s, δ)) (fun _ => pure (y.κ δ)) (below ν l y (.inl (.coins σ' δ)))
    else below ν l y (.inl (.coins σ' δ)) := by rw [answer]; rfl
theorem answer_hash (z : Pt P) (h : ∀ σ' δ, z ≠ .coins σ' δ) : answer (RG := RG) ν ((s, σ, some y) :: l) (.inl z) = below ν l y _ := by
  rw [answer]; exacts [rfl, fun σ' δ e => h σ' δ e]
theorem answer_hi (K x) (h : ¬ ∃ δ, K = y.κ δ) : answer (RG := RG) ν ((s, σ, some y) :: l) (.inr (.inr (K, x))) = below ν l y _ := by
  rw [answer]; exact dif_neg h
theorem answer_hi_zero (K x) (h : ∃ δ, K = y.κ δ) : answer (RG := RG) 0 ((s, σ, some y) :: l) (.inr (.inr (K, x))) = plainly _ := by
  rw [answer]; exact dif_pos h
theorem answer_hi_succ (K x) (h : ∃ δ, K = y.κ δ) : answer (RG := RG) (ν + 1) ((s, σ, some y) :: l) (.inr (.inr (K, x))) =
    trying (.inl (y.m.s, h.choose)) (fun w => pure (Core.both (y.coins w.1 K) x)) (below ν l y (.inr (.inr (K, x)))) := by
  rw [answer]; exact dif_pos h
theorem answer_lo (k f x) (h : ¬ ∃ j, y.m.key j = k) : answer (RG := RG) ν ((s, σ, some y) :: l) (.inr (.inl (k, f, x))) =
    answer ν l (.inr (.inl (k, f, x))) := by
  rw [answer]; exact dif_neg h
theorem answer_lo_zero (k f x) (h : ∃ j, y.m.key j = k) : answer (RG := RG) 0 ((s, σ, some y) :: l) (.inr (.inl (k, f, x))) = plainly _ := by
  rw [answer]; exact dif_pos h
/-- AES-128 as the older proofs leave it. -/
abbrev older (k : Blk) (f : Bool) (x : Blk) : Sim P RG Blk := answer ν l (.inr (.inl (k, f, x)))
theorem answer_fwd (k x) (h : ∃ j, y.m.key j = k) : answer (RG := RG) (ν + 1) ((s, σ, some y) :: l) (.inr (.inl (k, true, x))) =
    trying (isArg y h.choose x) (fun w => pure (ans y w h.choose)) (older ν l k true x >>= fun v =>
      trying (isAns y h.choose v) (fun w => older ν l k true ((y.told w.1).arg h.choose)) (pure v)) := by
  rw [answer]; exact dif_pos h
theorem answer_inv (k x) (h : ∃ j, y.m.key j = k) : answer (RG := RG) (ν + 1) ((s, σ, some y) :: l) (.inr (.inl (k, false, x))) =
    trying (isAns y h.choose x) (fun w => pure ((y.told w.1).arg h.choose)) (older ν l k false x >>= fun v =>
      trying (isArg y h.choose v) (fun w => older ν l k false (ans y w h.choose)) (pure v)) := by
  rw [answer]; exact dif_pos h
end Vrf.Vole.Cipher.Padded

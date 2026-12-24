import Counted.DepositSpent
import Counted.StrongerClauses
/-! # The recursive model loses without Ground, against a random oracle -/
namespace PrivacyGame.Recursive.Run
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
local notation "P" => ToySizeRuns.P
/-- no input and no id -/
def bare : Side G := side 0 [.sealed (.inr 0) 0]
theorem bare_fails (ω) : play (P).E (P).M sch (Xs P [0, 2]) ω true (probe bare) = true := by
  have last : ∀ C σ, unsent (if Pub.allows (P).E (P).M (Xs P [0, 2]) C (pay 2 spend bare 1 0 (bij [])) then
      answer (P).E sch ω true C σ (pay 2 spend bare 1 0 (bij [])) else (.refused, σ)).1 = true := fun C σ => by
    split; swap; rfl
    cases e : σ.adr.lookup 0 <;>
      simp [answer, pay, two, Priv.exec, Priv.alg, bare, side, Side.ins, Side.outs, Slot.in?, Slot.out?, Priv.res, e, Priv.show, unsent,
        Priv.run, Book.who, Book.owners, scheme, Ok', List.filterMap]
  simp only [play, probe, game]
  split; swap; rfl
  simp only [game]; split; swap; rfl
  rename_i l _; rcases l with _ | ⟨x, _ | _⟩ <;> simp only [landed]; rfl; swap; rfl
  split; exacts [last .., rfl]
instance : Nonempty Form := ⟨⟨⟨0, 0, 0, [], [], []⟩, 0, 0, [], 0, 0⟩⟩
/-- the books before the last query -/
def before (Y : Form) : Pub G := (((Pub.init : Pub G).after (P).E (.unseen true (.addr 0)) (.sent [] none 0 false)).after (P).E
  (pay 1 deposit deposit 0 1 (bij [])) (.sent [] none 0 false)).after (P).E (.block [Y]) (.joined [(1, 1)])
theorem admitted : ∀ Y, (before Y).allows (P).E (P).M (Xs P [0, 2]) (pay 2 spend bare 1 0 (bij [])) = true ∧
    (before Y).allows (P).E (P).M (X P R) (pay 2 spend spend 1 0 (bij [])) = true := all_of_worst (by decide +kernel)
theorem side_zero (ω) : play (P).E (P).M sch (Xs P [0, 2]) ω false (probe bare) = play (P).E (P).M sch (X P R) ω false (probe spend) := by
  have e : ∀ C σ, answer (P).E sch ω false C σ (.unseen true (.addr 0)) = (.sent [] none 0 false, σ) := fun _ _ => rfl
  have b : ∀ (C : Pub G) B, C.allows (P).E (P).M (Xs P [0, 2]) (.block B) = true ∧ C.allows (P).E (P).M (X P R) (.block B) = true :=
    fun _ _ => ⟨rfl, rfl⟩
  have a : ∀ Z ∈ [Xs P [0, 2], X P R], (Pub.init : Pub G).allows (P).E (P).M Z (.unseen true (.addr 0)) = true ∧
      (Pub.init.after (P).E (.unseen true (.addr 0)) (.sent [] none 0 false) : Pub G).allows (P).E (P).M Z
        (pay 1 deposit deposit 0 1 (bij [])) = true := by decide +kernel
  simp only [play, probe, game, a _ (.head _), a _ (.tail _ (.head _)), if_true, e]
  generalize answer _ _ _ _ _ _ _ = r
  split; swap; rfl
  rename_i Y _ _ h
  simp only [game, b, if_true, h]
  generalize answer _ _ _ _ _ _ _ = r
  split; swap; rfl
  rename_i l h; rcases l with _ | ⟨⟨u, f⟩, _ | _⟩ <;> simp only [landed]; rfl; swap; rfl
  split; swap; rfl
  obtain ⟨rfl, rfl⟩ : u = 1 ∧ f = 1 := ‹_›
  simp only [game, h]
  rw [if_pos (by exact (admitted Y).1), if_pos (by exact (admitted Y).2)]; rfl
/-- **Without Ground, an attacker with four queries and one call wins.** -/
theorem ground_needed : ∃ l₀, ∀ l, l₀ ⊆ l →
    1 - 1 / 2 ^ 218 ≤ advantage (P).E (P).M sch (Xs P [0, 2]) (2 ^ 256) l (probe bare) := by
  refine probe_served.imp fun _ g l hl => le_trans ?_ (le_abs_self _)
  have hN : 0 < 2 ^ 256 := by decide
  have s : Ex (2 ^ 256) l (fun ω => if play (P).E (P).M sch (Xs P [0, 2]) ω false (probe bare) = false then 1 else 0) +
      Ex (2 ^ 256) l (fun ω => if play (P).E (P).M sch (X P R) ω false (probe spend) then 1 else 0) = 1 := by
    rw [← Ex_add]; refine Eq.trans ?_ (Ex_const hN l 1); congr 1; funext ω
    rw [side_zero]; cases play (P).E (P).M sch (X P R) ω false (probe spend) <;> simp
  have := g l hl
  simp only [Ex_add, bare_fails, if_true, Ex_const hN]
  exact (fun a b c (e : a + b = 1) (h : b ≤ c) => by linarith : ∀ a b c : ℚ, _ → _ → 1 - c ≤ a + 1 - 1) _ _ _ s this
/-- **So the model loses the game with no added clause**, to the same play -/
theorem loses : ∃ l₀, ∀ l, l₀ ⊆ l → 1 - 1 / 2 ^ 218 ≤ advantage (P).E (P).M sch (fun _ _ => true) (2 ^ 256) l
    (narrow (P).E (P).M (Xs P [0, 2]) (probe bare) .init) := by
  have e : ∀ ω b, play (P).E (P).M sch (fun _ _ => true) ω b (narrow (P).E (P).M (Xs P [0, 2]) (probe bare) .init) =
      play (P).E (P).M sch (Xs P [0, 2]) ω b (probe bare) := fun ω b =>
    (narrow_run (wc := fun _ => True) (wq := fun _ => True) (fun C q h => by
      simp only [Pub.allows, Bool.and_eq_true] at h ⊢; exact ⟨⟨trivial, h.1.2⟩, h.2⟩) trivial ω b _ _ _).1
  simp only [advantage, e]; exact ground_needed
#print axioms ground_needed
#print axioms loses
end PrivacyGame.Recursive.Run

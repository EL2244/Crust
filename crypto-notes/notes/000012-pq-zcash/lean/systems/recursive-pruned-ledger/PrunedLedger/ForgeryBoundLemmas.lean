import PrunedLedger.TokenForgeryJoin
/-! The forgery bound. -/
namespace PrunedLedger.LedgerResults
open M M.ForgeryGame
open scoped BigOperators
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) {U n : Nat} [NeZero n] {X Y : Type} [DecidableEq X]
  [DecidableEq Y] [Fintype X] [Fintype Y] (enc : X ⊕ Y → List Nat) {ε1 ε1' ε2 : ℚ} {L q : Nat}
/-- U devices, L labels a device (chosen adaptively), q tags tried -/
theorem device_forgery (A : Adv U X Y) (lim : A.Lim L (fun _ => []) q) (h1 : ∀ a i, advEuf H S G n enc a A i false ≤ ε1)
    (h1' : ∀ a i, advEuf H S G n enc a A i true ≤ ε1') (h2 : ∀ a, (∀ γ, adv1 H S G n enc a A γ ≤ ε2 ∧
      adv2 H S G n enc a A γ ≤ ε2) ∧ ∀ i, adv3 H S G n enc a A i ≤ ε2) :
    𝔼 sd : Fin U → Fin n, ind (forges H S G enc sd A [] [] []) ≤ U * (L * (ε1 + ε1' + 5 * ε2) + (2 * ε2 + q / n)) :=
  bound lim h1 h1' h2
/-- devices that run Press, in all four modes; no clean list is needed -/
theorem device_forgery_ledger (tg : Press → X → Y) (B : LinkedTokens.AdvL U X Y) (hL : 1 ≤ L) (h0 : 0 ≤ ε2) : let A := B.raw T H tg
    A.Lim L (fun _ => []) q → (∀ a i, advEuf H S G n enc a A i false ≤ ε1) → (∀ a i, advEuf H S G n enc a A i true ≤ ε1') →
    (∀ a, (∀ γ, adv1 H S G n enc a A γ ≤ ε2 ∧ adv2 H S G n enc a A γ ≤ ε2) ∧ ∀ i, adv3 H S G n enc a A i ≤ ε2) →
    𝔼 sd : Fin U → Fin n, ind (LinkedTokens.forgesL T H S G enc tg sd B [] [] [] []) ≤ U * L * (ε1 + ε1' + 8 * ε2 + q / n) := by
  intro A lim h1 h1' h2
  refine le_trans (Finset.expect_le_expect fun sd _ => ?_) ((bound lim h1 h1' h2).trans ?_)
  · cases h : LinkedTokens.forgesL T H S G enc tg sd B [] [] [] []
    exacts [ind_nn _, (congrArg ind (LinkedTokens.raw_win B _ _ _ _ _ (fun _ a => a) (by simp) h)).ge]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_right (Nat.one_le_cast (α := ℚ).2 hL) (show 0 ≤ 3 * ε2 + q / n from add_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    linarith
/-- LinkedOwners.NoForg fails exactly by a Forged instance under a pair that is not lost -/
theorem noForg_iff (runs lost A y e) : ¬ LinkedOwners.NoForg T H S G runs lost A y e ↔
    ∃ k ∈ A.pairs, ¬ lost k ∧ ∃ j m i, LinkedTokens.Forged T H S G runs k y e j m i := by
  unfold LinkedOwners.NoForg LinkedTokens.Forged; split
  swap; · simp only [NoForg, Forged, not_forall, exists_prop]
  simp only [not_forall, exists_prop]
  refine ⟨fun ⟨j, hj, k, a, b, ⟨s, m, p, t, u, v⟩, n⟩ => ⟨k, a, b, j, ?_⟩, fun ⟨k, a, b, j, m, i, hj, ⟨s, u, p, v⟩, n⟩ =>
    ⟨j, hj, k, a, b, ⟨s, List.mem_of_getElem? u, p, _, by split <;> simp, v⟩, n⟩⟩
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  rcases List.mem_pair.1 u with rfl | rfl
  exacts [⟨0, i, hj, ⟨s, m, p, v⟩, n⟩, ⟨1, i, hj, ⟨s, m, p, v⟩, n⟩]
/-- the keys of the game are those of pairOf -/
theorem pair_real (seed x kind lab) (h : enc (.inl x) = [kind, lab]) :
    ((real H enc seed).key x).pair H S = pairOf H S seed kind lab := by
  simp only [real, kids, dev, under, h]; rfl
end PrunedLedger.LedgerResults

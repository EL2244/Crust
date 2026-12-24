import ShieldedLedger.PrunedValidator
/-! An update item at the default parameters (c = 5, items of 256 keys, depth 128). -/
namespace ShieldedLedgerModel
open Tm
def dg5 : Dig := fun x i => match x with
  | .a k => if i < 5 then 0 else Fin.ofNat 8 (k / 8 ^ (i - 5))
  | _ => 0
def P5 : Params := { dig := dg5 }
def ops5 : List Op := .fin [] :: (List.range 256).map (fun k => .file (.a k) ⟨0, Zr, .isZ⟩) ++ List.replicate 128 (.fin [])
def s5 : Shard := [0, 0, 0, 0, 0]
theorem run5 : (qtRun P5 QS.init ops5).any (fun q => decide ((q.sh s5).F = 0 ∧
    ∀ k ∈ ((q.sh s5).win.drop ((q.sh s5).F - (q.sh s5).base)).take 256, k.2 + 128 ≤ q.t)) = true := by decide +kernel
theorem log5 : slog P5 s5 (filedBy ops5) = (List.range 256).map Tm.a := by decide +kernel
theorem sep5 : Sep dg5 5 8 ((List.range 256).map Tm.a) := by
  have : ((List.range 256).map Tm.a).Pairwise fun x y => dg5 x 5 ≠ dg5 y 5 ∨ dg5 x 6 ≠ dg5 y 6 ∨ dg5 x 7 ≠ dg5 y 7 := by decide +kernel
  exact this.imp fun h => h.elim (fun h => ⟨5, by decide, by decide, h⟩) fun h =>
    h.elim (fun h => ⟨6, by decide, by decide, h⟩) fun h => ⟨7, by decide, by decide, h⟩
/-- the hypotheses of item_complete hold in a reachable state -/
theorem item5 : ∃ q it q', qtRun P5 QS.init ops5 = some q ∧ it.n = 256 ∧ qtItem P5 q it = some q' := by
  have ok : P5.ok := by simp [Params.ok, P5]
  obtain ⟨q, hq, h⟩ := (Option.any_eq_true _ _).1 run5
  have h := of_decide_eq_true h
  have I := (run_sound ok (Inv_init P5) .nil hq).1
  rw [List.nil_append] at I
  obtain ⟨it, q', _, a, b⟩ := item_complete (s := s5) (n := 256) (N := 8) ok I (.inl rfl) (Nat.le_refl _)
    (by rw [log5, h.1]; simp [P5]) h.2 (by rw [log5]; exact sep5)
  exact ⟨q, it, q', hq, a, b⟩
end ShieldedLedgerModel

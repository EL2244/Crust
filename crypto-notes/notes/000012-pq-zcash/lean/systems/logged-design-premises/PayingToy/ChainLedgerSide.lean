import PayingToy.ChainAccepted
import PayingToy.ToyFunctionGood
import PayingToy.LedgerJoin
/-! The ledger side of the join. -/
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
variable {L : Type} [Field L] {H : Str → Wd 64} {a : Lnk L} (g : Good H a) (δ : ℕ)
theorem nil_sub : claims H a ++ [] ⊆ claims H a := (List.append_nil _).symm ▸ List.Subset.refl _
noncomputable def led : Led (side H a) where
  δ := δ
  mint := mint H a
  f := f H a
  x := x H a
  w := w H a
  q := q H a
  k := a.k
  z := a.z
  lg := []
  claims := claims H a
  named := []
  two := rfl
  xf := rfl
  rel := rel
  rng := wrng
  tie := tie
  logok := nofun
  trail e0 e1 e h0 h1 := by
    have := trail_pay g δ (es := List.replicate 100 e1) h0 List.length_replicate (fun _ m => List.eq_of_mem_replicate m ▸ h1) e
    rw [start, List.map_replicate] at this
    generalize List.replicate 100 (Op.apply (P := par H a) [] [] e1) = l at this ⊢
    exact this
  wide0 := g.cw (all_sub _ (.inr rfl) rfl rfl nil_sub rfl _ nofun)
  short0 := g.cs (short_sub _ (.inr rfl) rfl rfl nil_sub nofun)
  wide1 := g.cw (all_sub _ (.inl rfl) rfl rfl nil_sub rfl _ (List.forall_mem_singleton.2 rfl))
  short1 := g.cs (short_sub _ (.inl rfl) rfl rfl nil_sub (List.forall_mem_singleton.2 (by simp [q, qq])))
theorem led_real : (led g δ).Real :=
  have c := counts (H := H) (a := a) ⟨102, [(m H a, fun _ => q H a)], ms H a, [], claims H a ++ [], []⟩ (.inl rfl) rfl nil_sub rfl
  ⟨c.1, c.2, ⟨0, two_pos, rfl, by show 0 < 100; omega, congrArg (· :: []) mint_cm, two_pos, 0, by show 0 < 2 ^ 10; omega, .inl rfl⟩,
    ⟨rfl, one_pos, one_pos⟩, ⟨rfl, (live g).1, fun o m => ⟨by
      rcases List.mem_pair.1 m with rfl | rfl
      exacts [by show 0 < 59; omega, by show 0 < 40; omega], (live g).2.1 o m⟩⟩, (live g).2.2⟩
/-- For any field, link maps and key. -/
theorem led_toy (a : Lnk L) : ∃ D : Led (side toyH a), D.Real ∧ D.k = a.k ∧ D.z = a.z ∧ D.f.sd.R = 1 ∧ D.lg = [] := ⟨_, led_real (good a) 0, rfl, rfl, rfl, rfl⟩
end PayingToy
#print axioms PayingToy.led_toy

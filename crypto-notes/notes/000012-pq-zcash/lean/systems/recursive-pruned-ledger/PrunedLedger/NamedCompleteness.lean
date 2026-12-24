import PrunedLedger.NamedRegroup
/-! Completeness with named derivations. -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (H : Hash Nat) {S : Scheme Nat} {G : Tokens} (dc : Nat)
theorem named_size (r ch b ℓ Y e) : (der T H dc r ch b ℓ Y e).length = Y.eff.c * (if b then 2 * ℓ + 2 else 1) + 1 := der_len ..
theorem named_stamp (hT : T.Ok) (r : Row) (ch : Chain) (b : Bool) (ℓ) (hl : ℓ ≤ ch.length) (Y : WForm) (e : LinkedOwners.Ev)
    (c0 : 0 < Y.eff.c) (p : Passing T H r S G Y.eff e) (ee : Y.e = ep T.P ℓ) (v : ∀ j < Y.eff.c, let x := Y.inst (T.par r) (an T H ch ℓ) j
      VRest H (T.par r) x (Y.v j) (span T H (ancs T H ch ℓ)) ∧ if b then Fits T ch ∧ (Y.v j).spends.length ≤ 2 ^ dc ∧
        ∀ s ∈ (Y.v j).spends, ∀ f < Y.e, s.2.birth T.P ≤ f → s.1.nf H f ∉ 0 :: F T.P ch f else V8 (T.par r) H x (Y.v j)) :
    Proves T H dc r S G (fun _ => e.2.ot) (der T H dc r ch b ℓ Y e) [Y.toForm] (an T H ch ℓ) := ⟨der_ok hT hl c0 p ee v, .head _⟩
theorem named_regroup (r ot ds src l a) (d : Der T H S G dc r ds)
    (h : ∀ s ∈ src, H .it [top H (words T H r ot s.1), s.2.1] ∈ ds.map (·.out H dc) ∧ Lifts T H s.2.1 s.2.2 a)
    (c : ∀ Y ∈ l, ∃ s ∈ src, Y ∈ s.1) : Proves T H dc r S G ot (regroup T H r ot src l a :: ds) l a := ⟨⟨regroup_ok h c, d⟩, .head _⟩
theorem spendability_lift_named (hT : T.Ok) (c : Chain) (g : 56 < T.P.E - T.P.L) (tip h) (t : 18 ≤ tip) :
    let ℓ := 8 * ((tip - 10) / 8); let m := 16 * (h / 16); tip ≤ h → h ≤ ℓ + 56 →
      Lifts T H (an T H c ℓ) (if ℓ = m then [] else [liftTo T H c ℓ m]) (an T H c m) := by
  intro ℓ m a b
  have hh : ℓ + (T.P.E - T.P.L) ≤ (ep T.P ℓ + 2) * T.P.E := heights (hT.at 0) ℓ
  split
  · exact congrArg _ ‹_›
  · exact lift_exists hT (by omega) ((ep_le (Nat.mul_div_le ..)).trans
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (show h < (ep T.P ℓ + 2) * T.P.E by omega))))
/-- a chain that the pruned validator accepts on the stamps pf is derived by these stamps -/
theorem supply_pruned_named (pf κ) (t : Test) (i : ∀ h b as p, t h b as p → givenTest T H S G dc pf κ h b as p) (ch : Chain)
    (v : M.Valid T H t ch) (n6 : N6 ch) : (given pf κ ch).Ok T H S G dc := by
  have key : ∀ x ∈ forms ch, (x.2.eff.n = 0 → IsMint H x.2 (κ x.1 x.2)) ∧ (x.2.eff.n ≠ 0 →
      Stamp.Ok T H S G dc ch ⟨x.1, x.2.ℓ, (pf x.1 x.2).1, (pf x.1 x.2).2.1, (pf x.1 x.2).2.2⟩ ∧ Pub T x.1 x.2 ∧ x.2 ∈ (pf x.1 x.2).1) := by
    intro x m
    obtain ⟨b, hb, hY⟩ := mem_forms.1 m
    obtain ⟨-, e, k⟩ := v.2.2 (b, x.1) (List.mem_zipIdx_iff_getElem?.2 hb)
    obtain ⟨k1, k2⟩ := i _ _ _ _ k
    refine ⟨k1 _ hY, fun z => ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := (e _ hY).resolve_left fun q => z q.1
    obtain ⟨c, d, f⟩ := k2 (x.2, an T H ch x.2.ℓ) (by
      rw [named, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hY, by simpa⟩, rfl⟩)
    exact ⟨⟨e2.1, (forms_lt m).le, d, f⟩, ⟨e1, e2.2.1, e3, e4⟩, c⟩
  refine ⟨v.2.1, n6, List.forall_mem_map.2 fun x m => have m := List.mem_filter.1 m
    ((key x m.1).2 (by simpa using m.2)).1, fun x m => ?_⟩
  by_cases z : x.2.eff.n = 0
  · exact .inl ⟨_, List.mem_map.2 ⟨x, m, rfl⟩, (key x m).1 z⟩
  · have k := (key x m).2 z
    exact .inr ⟨k.2.1, _, List.mem_map.2 ⟨x, List.mem_filter.2 ⟨m, by simpa⟩, rfl⟩, rfl, k.2.2⟩
end PrunedLedger.LedgerResults

import Plants.TakeAllValidators
/-! ANY V whose fold check takes a false item on one bit of one answer fails Step. -/
open Classical
namespace ReadStatement.Planted
theorem coin_fold {V : Validator} {u fl y i} (h : ∀ f κ, (f u).1.a &&& 1 = 0 → V.acc f κ fl y = some ⟨i, [], []⟩) (n : ¬ V.sat fl.tail ⟨y, i, []⟩) : ¬ Step V := fun s => by
  let G := fun x : Ω => (cmp (x.1 ·) u).1.a &&& 1 = 0
  have b : ∀ a c : U, ¬ (a ^^^ c) &&& 1 = 0 → (a ^^^ 1 ^^^ c) &&& 1 = 0 := fun a c => by
    rw [show a ^^^ 1 ^^^ c = a ^^^ c ^^^ 1 by ac_rfl]; generalize a ^^^ c = e
    simp only [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_one, UInt64.toNat_zero, Nat.and_one_is_mod, Nat.xor_mod_two_eq]; omega
  have half : (Nat.card {x // ¬ G x} : ℝ) ≤ Nat.card {x // G x} := Nat.cast_le.2 (Nat.card_le_card_of_injective
    (fun x => ⟨(fun m => (x.1.1 m).trans (xp (1, 0)), x.1.2), b _ _ x.2⟩) fun x y e => have e := congrArg (·.1) e
      Subtype.ext (Prod.ext (funext fun m => Equiv.ext fun s => (xp (1, 0)).injective (congrArg (· s) (congrFun (congrArg Prod.fst e) m))) (congrArg (·.2) e)))
  have bad := (card_mono (p := G) fun x g => ⟨_, rfl, fun a => by
    obtain ⟨_, rfl, t⟩ := a.2 y ⟨i, [], []⟩ ⟨fun f e => h f _ (by rw [e (.inl (.inl rfl))]; exact g), nofun⟩
    exact n t⟩).trans (s (.ask u fun _ => .done (fl, fun _ => .done ())) 1)
  have all := card_or (p := fun _ => True) fun x _ => Classical.em (G x)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at all
  have := pos
  generalize (Nat.card Ω : ℝ) = N, (Nat.card {x // G x} : ℝ) = A, (Nat.card {x // ¬ G x} : ℝ) = B at *
  norm_num at bad; linarith
/-- Why Step is needed: a validator that accepts any proof and has an unsatisfiable constraint satisfies End, with no hash and no literal. -/
theorem end_alone : End {V0 with run := take [] [], acc := fun _ _ _ _ => some ⟨0, [], []⟩, rows := fun _ _ => [fun _ => 1]} :=
  end_void rfl fun _ _ _ _ _ o => absurd (o _ (.head _) ⟨0, [], []⟩ ⟨fun _ _ => rfl, nofun⟩ _ (.head _)) (by decide)
#print axioms end_alone
#print axioms coin_fold
end ReadStatement.Planted

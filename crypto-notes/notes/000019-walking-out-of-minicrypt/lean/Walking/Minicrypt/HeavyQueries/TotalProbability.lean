import Walking.Minicrypt.HeavyQueries.TimedGame
/-! The joint distribution of both parties' coins and an oracle with independent answers has total mass one. -/
namespace QueryModel
open Classical
set_option linter.unusedSectionVars false
section
variable {Q A RA RB : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]

theorem nonempty_of_total {α : Type} [Enum α] {φ : α → Rat} (h : total φ = 1) : Nonempty α := by
  apply Classical.byContradiction
  intro hn
  have : φ = fun _ => 0 := funext (fun a => absurd ⟨a⟩ hn)
  rw [this, total_zero] at h
  grind

theorem total_ind_eq {α : Type} [Enum α] (c : α) : total (fun a => ind (a = c)) = 1 :=
  lsum_indicator Enum.nodup (Enum.complete c)

theorem lprod_congr {α : Type} (l : List α) {φ ψ : α → Rat} (h : ∀ a, a ∈ l → φ a = ψ a) :
    lprod l φ = lprod l ψ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lprod]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem oracle_total_aux (μ : Q → A → Rat) (hμ : ∀ q, total (μ q) = 1) (f0 : Q → A)
    (l : List Q) (hl : l.Nodup) :
    total (fun H : Q → A => ind (∀ x, x ∉ l → H x = f0 x) * lprod l (fun x => μ x (H x))) = 1 := by
  induction l with
  | nil =>
    rw [← total_ind_eq f0]
    refine total_congr (fun H => ?_)
    rw [ind_congr (q := H = f0) ⟨fun h => funext (fun x => h x (by simp)), fun h x _ => by rw [h]⟩]
    simp [lprod]
  | cons q l ih =>
    rw [List.nodup_cons] at hl
    have ih := ih hl.2
    let φ : (Q → A) × A → Rat := fun p =>
      ind (∀ x, x ∉ l → p.1 x = f0 x) * lprod l (fun x => μ x (p.1 x)) * μ q p.2
    have h1 : total φ = 1 := by
      rw [total_prod, ← ih]
      refine total_congr (fun H => ?_)
      show total (fun y => (ind (∀ x, x ∉ l → H x = f0 x) * lprod l (fun x => μ x (H x))) * μ q y) = _
      rw [total_mul, hμ q]; grind
    have h2 := total_invol (fun p : (Q → A) × A => (update p.1 q p.2, p.1 q)) (fun p => by simp) φ
    rw [← h1, ← h2, total_prod]
    refine total_congr (fun H => ?_)
    have e : ∀ y, φ (update H q y, H q)
        = (ind (∀ x, x ∉ q :: l → H x = f0 x) * lprod (q :: l) (fun x => μ x (H x))) * ind (y = f0 q) := by
      intro y
      show ind (∀ x, x ∉ l → update H q y x = f0 x) * lprod l (fun x => μ x (update H q y x)) * μ q (H q) = _
      have e1 : lprod l (fun x => μ x (update H q y x)) = lprod l (fun x => μ x (H x)) :=
        lprod_congr l (fun x hx => by
          have hne : x ≠ q := fun e => hl.1 (e ▸ hx)
          rw [update_ne _ _ hne])
      have e2 : (∀ x, x ∉ l → update H q y x = f0 x) ↔ ((∀ x, x ∉ q :: l → H x = f0 x) ∧ y = f0 q) := by
        constructor
        · intro h
          refine ⟨fun x hx => ?_, ?_⟩
          · have hq : x ≠ q := fun e => hx (by simp [e])
            have := h x (fun e => hx (by simp [e]))
            rwa [update_ne _ _ hq] at this
          · have := h q hl.1
            rwa [update_same] at this
        · intro ⟨h, hy⟩ x hx
          by_cases hq : x = q
          · subst hq; rw [update_same]; exact hy
          · rw [update_ne _ _ hq]; exact h x (by simp [hq, hx])
      rw [e1, ind_congr e2]
      simp only [lprod]
      unfold ind; grind
    show _ = total (fun y => φ (update H q y, H q))
    rw [total_congr e, total_mul, total_ind_eq]; grind

theorem Randomness.oracle_total (D : Randomness Q A RA RB) :
    total (fun H : Q → A => lprod Enum.elems (fun x => D.answer x (H x))) = 1 := by
  let f0 : Q → A := fun q => Classical.choice (nonempty_of_total (D.answer_total q))
  rw [← oracle_total_aux D.answer D.answer_total f0 Enum.elems Enum.nodup]
  refine total_congr (fun H => ?_)
  rw [ind_true (fun x hx => absurd (Enum.complete x) hx)]; grind

theorem Randomness.mass_true (D : Randomness Q A RA RB) : D.mass (fun _ => True) = 1 := by
  unfold Randomness.mass
  rw [total_prod, ← D.coinA_total]
  refine total_congr (fun a => ?_)
  rw [total_prod]
  have : ∀ b, total (fun H : Q → A => D.w (a, b, H) * ind True) = D.coinA a * D.coinB b := by
    intro b
    rw [total_congr (ψ := fun H => (D.coinA a * D.coinB b) *
      lprod Enum.elems (fun x => D.answer x (H x))) (fun H => by
        rw [ind_true trivial]; simp [Randomness.w]), total_mul, D.oracle_total]
    grind
  rw [total_congr this, total_mul, D.coinB_total]; grind

theorem Randomness.Pr_eq_mass (D : Randomness Q A RA RB) (p : RA → RB → (Q → A) → Prop) :
    D.Pr p = D.mass (fun ω => p ω.1 ω.2.1 ω.2.2) := by
  unfold Randomness.mass Randomness.Pr
  rw [total_prod]
  refine total_congr (fun a => ?_)
  rw [total_prod]
  rfl
end

theorem exists_nat_between (x : Rat) (hx : 0 ≤ x) : ∃ N : Nat, x ≤ N ∧ (N : Rat) ≤ x + 1 := by
  have h0 : 0 ≤ x.floor := Rat.le_floor_iff.2 (by simpa using hx)
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  refine ⟨(x.floor + 1).toNat, ?_⟩
  have e : (((x.floor + 1).toNat : Nat) : Rat) = ((x.floor + 1 : Int) : Rat) := by
    have : (((x.floor + 1).toNat : Nat) : Int) = x.floor + 1 := Int.toNat_of_nonneg (by omega)
    rw [← this]; rfl
  rw [e]
  have e2 : ((x.floor + 1 : Int) : Rat) = (x.floor : Rat) + 1 := by simp [Rat.intCast_add]
  rw [e2] at h2 ⊢
  constructor <;> grind

end QueryModel

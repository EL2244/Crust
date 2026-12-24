import Games.Layer.Coins
/-! Coins do not help a distinguisher that is bounded only in its queries. -/
open Sylvanite ENNReal
namespace Games
variable {Q ι V σ : Type} {R : Q → Type}

/-- The bit of `A` in a world drawn from `p`: it sees `v i` and asks the oracle `h i`. -/
noncomputable def guess (v : ι → V) (h : ι → ∀ q, σ → PMF (R q × σ)) (s : ι → σ) (A : V → Comp Q R Bool) (p : PMF ι) : PMF Bool :=
  p.bind fun i => ((A (v i)).run (h i) (s i)).map Prod.fst

theorem sub_le_sub {a a' d d' : PMF Bool} (h : a true + a' false ≤ d true + d' false) : a true - a' true ≤ d true - d' true := by
  have s (p : PMF Bool) : p true + p false = 1 := by simpa using p.tsum_coe
  rw [tsub_le_iff_right, ← ENNReal.add_le_add_iff_right (a'.apply_ne_top false), add_assoc, s]
  exact h.trans (by rw [← s d', ← add_assoc]; gcongr; exact le_tsub_add)

theorem exists_fix_sub (v : ι → V) (h : ι → ∀ q, σ → PMF (R q × σ)) (s : ι → σ) (A : V → Comp Q R Bool) (p p' : PMF ι) :
    ∃ d : V → Dice Q R Bool, (∀ x, Fix (A x) (d x)) ∧ guess v h s A p true - guess v h s A p' true ≤
      guess v h s (fun x => dice (d x)) p true - guess v h s (fun x => dice (d x)) p' true := by
  let w : PMF (Bool × ι) := (PMF.uniformOfFintype Bool).bind fun b => (if b then p else p').map (b, ·)
  obtain ⟨d, hd, le⟩ := exists_fix_seen w (fun i => v i.2) (fun i => h i.2) (fun i => s i.2)
    (g := fun i o => if o.1 = i.1 then 1 else 0) (fun _ _ => by split <;> simp) A
  have e (B : V → Comp Q R Bool) : Ex w (fun i => Ex ((B (v i.2)).run (h i.2) (s i.2)) fun o => if o.1 = i.1 then 1 else 0) =
      2⁻¹ * (guess v h s B p true + guess v h s B p' false) := by
    have at' (p : PMF Bool) (b) : p b = Ex p fun a => if a = b then 1 else 0 := by cases b <;> simp [Ex]
    rw [at' _ true, at' _ false]
    simp only [w, guess, Ex_bind, Ex_map]
    rw [Ex]; simp [mul_add]
  rw [e, e fun x => dice (d x), ENNReal.mul_le_mul_iff_right (by simp) (by simp)] at le
  exact ⟨d, hd, sub_le_sub le⟩

/-- Some choice of coins distinguishes at least as well. -/
theorem exists_fix_adv (v : ι → V) (h : ι → ∀ q, σ → PMF (R q × σ)) (s : ι → σ) (A : V → Comp Q R Bool) (p p' : PMF ι) :
    ∃ d : V → Dice Q R Bool, (∀ x, Fix (A x) (d x)) ∧ adv (guess v h s A p) (guess v h s A p') ≤
      adv (guess v h s (fun x => dice (d x)) p) (guess v h s (fun x => dice (d x)) p') := by
  rcases le_total (guess v h s A p true) (guess v h s A p' true) with o | o
  · obtain ⟨d, hd, le⟩ := exists_fix_sub v h s A p' p
    exact ⟨d, hd, sup_le ((tsub_eq_zero_of_le o).trans_le zero_le) (le.trans le_sup_right)⟩
  · obtain ⟨d, hd, le⟩ := exists_fix_sub v h s A p p'
    exact ⟨d, hd, sup_le (le.trans le_sup_left) ((tsub_eq_zero_of_le o).trans_le zero_le)⟩

/-- When all coins are drawn first, one value of them distinguishes at least as well. -/
theorem exists_coin_adv {Ω : Type} (coins : PMF Ω) (f f' : Ω → PMF Bool) : ∃ ω, adv (coins.bind f) (coins.bind f') ≤ adv (f ω) (f' ω) := by
  have one (f f' : Ω → PMF Bool) : ∃ ω, coins.bind f true - coins.bind f' true ≤ f ω true - f' ω true := by
    have e : Ex coins (fun ω => f ω true + f' ω false) = coins.bind f true + coins.bind f' false := by
      simp [Ex, mul_add, ENNReal.tsum_add]
    obtain ⟨ω, h⟩ := exists_ge_Ex coins (fun ω => f ω true + f' ω false)
      (e ▸ ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    exact ⟨ω, sub_le_sub (e ▸ h)⟩
  rcases le_total (coins.bind f true) (coins.bind f' true) with o | o
  · obtain ⟨ω, le⟩ := one f' f
    exact ⟨ω, sup_le ((tsub_eq_zero_of_le o).trans_le zero_le) (le.trans le_sup_right)⟩
  · obtain ⟨ω, le⟩ := one f f'
    exact ⟨ω, sup_le (le.trans le_sup_left) ((tsub_eq_zero_of_le o).trans_le zero_le)⟩

theorem adv_ne_top (p q : PMF Bool) : adv p q ≠ ⊤ :=
  (sup_lt_iff.2 ⟨tsub_le_self.trans_lt (p.apply_lt_top _), tsub_le_self.trans_lt (q.apply_lt_top _)⟩).ne

/-- The same when the oracle of each world is a function. -/
theorem exists_fix_eval (v : ι → V) (H : ι → ∀ q, R q) (A : V → Comp Q R Bool) (p p' : PMF ι) :
    ∃ d : V → Dice Q R Bool, (∀ x, Fix (A x) (d x)) ∧
      adv (p.bind fun i => (A (v i)).eval (H i)) (p'.bind fun i => (A (v i)).eval (H i)) ≤
      adv (p.bind fun i => (dice (d (v i))).eval (H i)) (p'.bind fun i => (dice (d (v i))).eval (H i)) := by
  simpa only [eval_eq_run, guess] using exists_fix_adv v (fun i q (_ : Unit) => PMF.pure (H i q, ())) (fun _ => ()) A p p'

end Games

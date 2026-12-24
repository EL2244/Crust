import Faest.Spec.QStatement
import Games.N000006.QOrth
/-! Note 000006: every quantum program has a unitary form, on a register double the size, that wins at least as often up to `ε`. -/
open Sylvanite Faest Finset
namespace Games.N000006
variable {m d : ℕ} {α β σ : Type} {S S' : Faest.Sig}

/-- The basis state that an index of the larger register stands for. -/
def fold : Fin (d + d) → Fin d := Fin.addCases id id

/-- The same move in both halves. -/
def halves (f : Fin d → Fin d) : Fin (d + d) → Fin (d + d) := Fin.addCases (fun i => .castAdd d (f i)) fun i => .natAdd d (f i)

theorem fold_halves (f) (j : Fin (d + d)) : fold (halves f j) = f (fold j) := by
  cases j using Fin.addCases <;> simp [fold, halves, -Fin.natAdd_eq_addNat]

theorem halves_halves {f : Fin d → Fin d} (j : Fin (d + d)) (h : f (f (fold j)) = fold j) : halves f (halves f j) = j := by
  cases j using Fin.addCases <;> simp_all [fold, halves, -Fin.natAdd_eq_addNat]

theorem halves_congr {f g : Fin d → Fin d} (j : Fin (d + d)) (h : f (fold j) = g (fold j)) : halves f j = halves g j := by
  cases j using Fin.addCases <;> simp_all [fold, halves, -Fin.natAdd_eq_addNat]

open Classical in
/-- A rational orthogonal matrix whose corner is within `δ` of `U`. -/
noncomputable def orth (U : Fin d → Fin d → ℚ) (h : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) (δ : ℝ) :
    {G : Fin (d + d) → Fin (d + d) → ℚ // ∀ ψ, qnorm (applyGate G ψ) = qnorm ψ} :=
  let δ' := if 0 < δ then δ else 1
  have : 0 < δ' := by unfold δ'; split; exacts [‹_›, one_pos]
  ⟨_, (exists_orthogonal _ (short_real h) this).choose_spec.1⟩

/-- Each gate is replaced by an orthogonal one. The weight that the gate would lose moves to the second half, a measurement splits
it off, and the program goes on in both halves. -/
noncomputable def unitary : QProg S m d α → ℝ → QProg S m (d + d) α
  | .pure a, _ => .pure a
  | .unif n k, ε => .unif n fun i => unitary (k i) ε
  | .query q k, ε => .query q fun r => unitary (k r) ε
  | .gate U h k, ε => .gate (orth U h (ε / 6)).1 (fun ψ => ((orth U h (ε / 6)).2 ψ).le) (.measure (·.val < d) fun _ => unitary k (ε / 2))
  | .measure b k, ε => .measure (fun j => b (fold j)) fun r => unitary (k r) ε
  | .qquery x put h k, ε => .qquery (fun j => x (fold j)) (fun y => halves (put y))
      (fun y j => ⟨by rw [fold_halves, (h y _).1], halves_halves j (h y _).2⟩) (unitary k ε)

/-- Its gates keep the norm. -/
theorem unitary_unitary (p : QProg S m d α) (ε) : (unitary p ε).Unitary := by
  induction p generalizing ε with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i ε
  | query q k ih => exact fun i => ih i ε
  | gate U h k ih => exact ⟨(orth U h _).2, fun _ => ih _⟩
  | measure b k ih => exact fun i => ih i ε
  | qquery x put h k ih => exact ih ε

/-- It makes the same queries. -/
theorem unitary_atMost (w : S.Q → Bool) (w' : Query → Bool) (p : QProg S m d α) (ε n) : (unitary p ε).AtMost w w' n ↔ p.AtMost w w' n := by
  induction p generalizing ε n with
  | qquery x put h k ih =>
    have : ((List.finRange (d + d)).any fun j => w' (x (fold j))) = (List.finRange d).any fun j => w' (x j) := by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and]
      exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨.castAdd d j, by simpa [fold] using h⟩⟩
    simp only [unitary, QProg.AtMost, this, ih]
  | _ => simp_all [unitary, QProg.AtMost]

theorem unitary_ofProg_bind (p : Prog S α) (f : α → QProg S m d β) (ε) :
    unitary ((QProg.ofProg p).bind f) ε = (QProg.ofProg p).bind fun a => unitary (f a) ε := by
  induction p <;> simp_all only [QProg.ofProg, QProg.bind, unitary]

theorem unitary_ofProg (p : Prog S α) (ε) : unitary (d := d) (m := m) (.ofProg p) ε = .ofProg p := by
  induction p <;> simp_all only [QProg.ofProg, unitary]

theorem unitary_bind (p : QProg S m d α) {f : α → QProg S m d β} {g} (h : ∀ a ε, unitary (f a) ε = g a) (ε) :
    unitary (p.bind f) ε = (unitary p ε).bind g := by
  induction p generalizing ε <;> simp_all only [QProg.bind, unitary]

theorem unitary_lift (g : ∀ q : S.Q, Prog S' (S.R q)) (p : QProg S m d α) (ε) : unitary (p.lift g) ε = (unitary p ε).lift g := by
  induction p generalizing ε <;> simp_all only [QProg.lift, unitary, unitary_ofProg_bind]

/-- The form commutes with every wrapper, also with those that override the oracle. -/
theorem unitary_simulate (h : ∀ q : S.Q, σ → Prog S' (S.R q × σ)) (ov) (p : QProg S m d α) (s ε) :
    unitary (p.simulate h ov s) ε = (unitary p ε).simulate h ov s := by
  induction p generalizing ε s with
  | qquery x put hk k ih =>
    simp only [QProg.simulate, unitary, ih]
    congr; funext y j; exact halves_congr j rfl
  | _ => simp_all only [QProg.simulate, unitary, unitary_ofProg_bind]

theorem form_near' (H) (p : QProg (RO m) m d Bool) {u v : Vec d} {δ r : ℝ} (hδ : 0 < δ) (hu : nrm u ≤ r) (hv : nrm v ≤ r)
    (h : nrm (fun w => u w - v w) ≤ δ ^ 2 * r) : form H p v v ≤ form H p u u + 3 * δ * r := by
  rcases ((nrm_nonneg v).trans hv).eq_or_lt with rfl | pos
  · linarith [(form_bounds H p v).2, (form_bounds H p u).1]
  have t : (√r)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow, Real.sq_sqrt pos.le]
  have scale (x : Vec d) : nrm (fun w => (√r)⁻¹ * x w) = r⁻¹ * nrm x := by
    rw [← t, nrm, nrm, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have := form_near H p (u := fun w => (√r)⁻¹ * u w) (v := fun w => (√r)⁻¹ * v w) hδ (by rwa [scale, inv_mul_le_one₀ pos])
    (by rwa [scale, inv_mul_le_one₀ pos]) (by simp only [← mul_sub]; rwa [scale, inv_mul_le_iff₀ pos, mul_comm])
  rw [form_smul, form_smul, t, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 pos), inv_mul_le_iff₀ pos] at this
  linarith [(abs_le.1 this).1]

theorem form_unitary (H) (p : QProg (RO m) m d Bool) {ε : ℝ} (hε : 0 < ε) (v) :
    form H p v v ≤ form H (unitary p ε) (up v) (up v) + ε * nrm v := by
  induction p generalizing ε v with
  | pure b =>
    have := mul_nonneg hε.le (nrm_nonneg v)
    have e := nrm_up v
    cases b <;> simp_all [unitary, form, nrm]
  | unif n k ih =>
    simp only [unitary, form]
    rw [div_add' _ _ _ (by positivity)]; gcongr
    exact (sum_le_sum fun i _ => ih i hε v).trans_eq (by simp [sum_add_distrib, mul_comm])
  | query q k ih => exact ih _ hε v
  | gate U h k ih =>
    have hδ : 0 < ε / 6 := by positivity
    let G := (orth U h (ε / 6)).1
    have near : ∀ v, nrm (fun i => app (fun i w => G i w) (up v) (Fin.castAdd d i) - app (fun i w => U i w) v i) ≤ (ε / 6) ^ 2 * nrm v := by
      simp only [G, orth, hδ, if_true]; exact (exists_orthogonal _ (short_real h) hδ).choose_spec.2
    let w : Vec d := fun i => app (fun i w => G i w) (up v) (Fin.castAdd d i)
    have low : (fun j : Fin (d + d) => if decide (j.val < d) then app (fun i w => G i w) (up v) j else 0) = up w := by
      funext j; cases j using Fin.addCases <;> simp [up, w, -Fin.natAdd_eq_addNat]
    have short : nrm w ≤ nrm v := by
      refine le_trans ?_ ((short_real (fun ψ => ((orth U h (ε / 6)).2 ψ).le) (up v)).trans_eq (nrm_up v))
      rw [nrm, nrm, Fin.sum_univ_add]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_self_nonneg _)
    have a := form_near' H k hδ short (short_real h v) (near v)
    have b := ih (half_pos hε) w
    have c := (form_bounds H (unitary k (ε / 2)) fun j => if decide (j.val < d) then 0 else app (fun i w => G i w) (up v) j).1
    have e := mul_le_mul_of_nonneg_left short (half_pos hε).le
    rw [unitary, form, form, form]; erw [low]
    linarith
  | measure b k ih =>
    have yes : (fun j => if b (fold j) then up v j else 0) = up fun w => if b w then v w else 0 := by
      funext j; cases j using Fin.addCases <;> simp [up, fold, -Fin.natAdd_eq_addNat]
    have no : (fun j => if b (fold j) then 0 else up v j) = up fun w => if b w then 0 else v w := by
      funext j; cases j using Fin.addCases <;> simp [up, fold, -Fin.natAdd_eq_addNat]
    have split : nrm (fun w => if b w then v w else 0) + nrm (fun w => if b w then 0 else v w) = nrm v := by
      simp only [nrm, ← sum_add_distrib]; exact sum_congr rfl fun w _ => by split <;> simp
    rw [unitary, form, form, yes, no, ← split]
    linarith [ih true hε fun w => if b w then v w else 0, ih false hε fun w => if b w then 0 else v w]
  | qquery x put h k ih =>
    have inv : Function.Involutive fun w => put (H (x w)) w := fun w => by simp only [(h _ w).1, (h _ w).2]
    have e : (fun j => up v (halves (put (H (x (fold j)))) j)) = up fun w => v (put (H (x w)) w) := by
      funext j; cases j using Fin.addCases <;> simp [up, fold, halves, -Fin.natAdd_eq_addNat]
    have n : nrm (fun w => v (put (H (x w)) w)) = nrm v := Equiv.sum_comp inv.toPerm fun w => v w * v w
    rw [unitary, form, form, e, ← n]; exact ih hε _

/-- The unitary form outputs `true` at least as often, up to `ε`. -/
theorem probQROM_unitary (p : QProg (RO m) m d Bool) {ε : ℝ} (hε : 0 < ε) : (probQROM p : ℝ) ≤ probQROM (unitary p ε) + ε := by
  classical
  have within {e} (p : QProg (RO m) m e Bool) := within_dice (I := Unit) (p.weight (qinit _)) (f := fun b _ => .pure b) fun _ => ⟨∅, fun _ => trivial⟩
  obtain ⟨S, hS⟩ := within p
  obtain ⟨T, hT⟩ := within (unitary p ε)
  simp only [bind_pure] at hS hT
  have init : cast (qinit (d + d)) = up (cast (qinit d)) := by
    funext j; cases j using Fin.addCases <;> rename_i i
    · simp [up, cast, qinit]
    · have := i.2; simp [up, cast, qinit, -Fin.natAdd_eq_addNat]; omega
  have one : nrm (cast (qinit d)) ≤ 1 := by
    rcases d with _ | d
    · simp [nrm]
    · simp [nrm, cast, qinit, Fin.sum_univ_succ]
  have pos : (0 : ℝ) < Fintype.card (↥(S ∪ T) → BitVec m) := Nat.cast_pos.2 Fintype.card_pos
  rw [probQROM_eq _ ((hS ()).mono (subset_union_left (s₂ := T))), probQROM_eq _ ((hT ()).mono (subset_union_right (s₁ := S))), init,
    div_add' _ _ _ pos.ne']
  gcongr
  refine (sum_le_sum fun g _ => (form_unitary _ p hε _).trans (add_le_add_right (mul_le_of_le_one_right hε.le one) _)).trans_eq ?_
  simp [sum_add_distrib, mul_comm]

end Games.N000006

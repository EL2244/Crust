import Vrf.Aborts.Proof.Hosts
/-! # Hidden points are hard to name, and stops are paid by the attempt -/
noncomputable section
namespace Vrf.Aborts
open Classical Common Qrom Function
open scoped ENNReal
variable {Z X Y Req S Vd α : Type} {V : Z → Type} [Fintype Y] [Nonempty Y]
variable {g : Table V} {point : Req → S → X} {shown : Vd → Bool} {U : Part Y Req S Vd}

/-- No point has a mass above ε. -/
def Part.Spread (U : Part Y Req S Vd) (point : Req → S → X) (ε : ℝ≥0∞) : Prop :=
  ∀ r x, mean (U.start r) (fun u => ind (u.map (point r) = some x)) ≤ ε
def Differ (l l' : Points X Y) (x : X) : Prop := l.find? (·.1 = x) ≠ l'.find? (·.1 = x)

theorem fresh_point {ε} (sp : U.Spread point ε) (r m) (ρ : PMF α) (name : α → Option X) :
    mean (fresh point U r m) (fun e => mean ρ fun a => ind (∃ x ∈ name a, e.map (·.2.1) = some x)) ≤ ε := by
  rw [mean_comm]
  refine mean_le _ fun a _ => ?_
  cases name a with
  | none => simp
  | some x =>
    refine le_trans ?_ (sp r x)
    unfold fresh
    split
    · simp
    · rw [mean_bind]
      refine mean_mono _ ?_
      rintro (_ | y) -
      · simp
      · simp only [Option.elim, mean_bind, mean_map]
        exact mean_le _ fun a _ => mean_le _ fun v _ => ind_mono (by cases v <;> simp)

theorem hidden_le {ε} (sp : U.Spread point ε) {hidden : Finset Vd} (hh : ∀ v, ¬ shown v → v ∈ hidden) (name : α → Option X)
    (P : Prog (Call Z X Req) (Call.Reply V Y Vd) α) (l m l' T) (D : X → Prop) (hD : ∀ x, Differ l l' x → D x) :
    mean (lawWith (hideH g point shown U false) P (((l, m), l'), T)) (fun r => ind (∃ x ∈ name r.1, Differ r.2.1.1.1 r.2.1.2 x)) ≤
      mean (lawWith (seenH g point shown U) P ((l, m), T)) (fun r => ind (∃ x ∈ name r.1, D x)) + (m - 1 : ℕ) * (hidden.card * ε) := by
  induction P generalizing l m l' T D with
  | ret a => simp only [lawWith, mean_pure]; exact le_add_right (ind_mono fun ⟨x, u, v⟩ => ⟨x, u, hD x v⟩)
  | draw d k ih => simp only [lawWith, mean_bind]; rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b _ _ _ _ _ hD
  | ask c k ih =>
    rcases c with z | x | r <;> simp only [lawWith, mean_bind, hideH, seenH, mean_pure, mean_map, cond]
    · exact ih _ _ _ _ _ _ hD
    · rw [← mean_add_const]; exact mean_mono _ fun b _ => ih _ _ _ _ _ _ hD
    · by_cases hm : m < 2
      · simp only [fresh, hm, if_true, mean_pure]
        exact (ih _ _ _ _ _ _ hD).trans (by simp [next])
      obtain ⟨m, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      let ρ (v) := lawWith (seenH g point shown U) (k v) ((l, m + 1), T)
      have all := Finset.sum_le_card_nsmul hidden _ ε fun v _ => fresh_point sp r (m + 2) (ρ v) fun a => name a.1
      rw [← mean_sum, nsmul_eq_mul] at all
      rw [show m + 2 - 1 = m + 1 from rfl, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      refine le_trans ?_ (add_le_add_right all _)
      rw [← mean_add_const, ← mean_add]
      refine mean_mono _ ?_
      rintro (_ | ⟨v, e⟩) -
      · exact (ih _ _ _ _ _ _ hD).trans (by simp [next])
      · cases hv : shown v <;> simp only [next, Option.elim, hv, if_true, Bool.false_eq_true, if_false, Option.toList, Option.map]
        · refine (ih v _ _ _ _ (fun x => D x ∨ e.1 = x) fun x u => ?_).trans ?_
          · by_cases i : e.1 = x
            · exact .inr i
            · exact .inl (hD x (by simpa [Differ, i] using u))
          · rw [add_right_comm]
            refine add_le_add_left ?_ _
            refine le_trans ?_ (add_le_add_right (Finset.single_le_sum (fun _ _ => zero_le) (hh v (by simp [hv]))) _)
            refine (mean_ind_mono _ fun a _ => ?_).trans (mean_ind_or_le ..)
            rintro ⟨x, u, i | i⟩
            exacts [.inl ⟨x, u, i⟩, .inr ⟨x, u, congrArg _ i⟩]
        · refine (ih v _ _ _ _ D fun x u => hD x ?_).trans le_self_add
          by_cases i : e.1 = x <;> simp_all [Differ]

variable {sim : Req → PMF (Vd × Option (X × Y))}
theorem count_grows (p : Prog (Call Z X Req) (Call.Reply V Y Vd) α) (s) :
    ∀ r ∈ (lawWith (simH g sim) p s).support, s.1.2 ≤ r.2.1.2 := by
  refine lawWith_inv (Inv := fun t : (Points X Y × ℕ) × (X → Option Y) => s.1.2 ≤ t.1.2) ?_ p le_rfl
  rintro (z | x | r) t i ⟨a, s⟩ <;> simp only [simH, PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
  · rintro ⟨-, rfl⟩; exact i
  all_goals rintro ⟨_, -, ⟨⟩⟩; simp only; omega
theorem count_le {p : Prog (Call Z X Req) (Call.Reply V Y Vd) α} {n} (c : Law.Calls (· matches .attempt _) p n) (T) :
    mean (lawWith (simH g sim) p (([], 0), T)) (fun r => (r.2.1.2 : ℝ≥0∞)) ≤ n := by
  refine mean_le _ fun r hr => ?_
  obtain ⟨m, u⟩ := lawWith_inv_calls (Inv := fun m (t : (Points X Y × ℕ) × (X → Option Y)) => t.1.2 + m ≤ n) (by
    rintro (z | x | r) t m j i ⟨a, s⟩ <;> simp only [simH, PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
    · rintro ⟨-, rfl⟩; exact i
    · rintro ⟨_, -, ⟨⟩⟩; exact i
    · rintro ⟨_, -, ⟨⟩⟩; simp only [Bool.toNat_true] at j ⊢; omega) c (by simp) r hr
  exact_mod_cast le_self_add.trans u
theorem sim_le {G : Prover Y Req S Vd} {η₁ η₂ : ℝ≥0∞} {ok : Req → Prop} (high : ∀ r, ok r → High (U.start r) (G.start r) η₁ ∧
    (∀ y a, High (U.verdict r y a) (G.verdict r y a) η₂) ∧ G.joint point shown r = sim r) (E : Prop → Prop)
    {p : Player V X Y Req Vd} (only : Only ok p) {n} (calls : Law.Calls (· matches .attempt _) p n) (l c) {m} (hm : n < m) (T) :
    mean (lawWith (simH g sim) p ((l, c), T)) (fun r => ind (E r.1)) ≤
      mean (lawWith (seenH g point shown U) p ((l, m), T)) (fun r => ind (E r.1 ∧ r.2.1.2 ≠ 0)) +
      (η₁ + η₂) * mean (lawWith (simH g sim) p ((l, c), T)) fun r => (r.2.1.2 - c : ℕ) := by
  induction p generalizing n l c m T with
  | ret a => simp only [lawWith, mean_pure]; exact le_add_right (ind_mono fun u => ⟨u, by omega⟩)
  | draw d k ih =>
    simp only [lawWith, mean_bind]; rw [← mean_mul, ← mean_add]; exact mean_mono _ fun b hb => ih b (only b) (calls b hb) _ _ hm _
  | ask x k ih =>
    rcases x with z | x | r <;> simp only [lawWith, mean_bind, simH, seenH, mean_pure, mean_map]
    · exact ih _ (only.2 _) (calls.2 _) _ _ hm _
    · rw [← mean_mul, ← mean_add]; exact mean_mono _ fun b _ => ih _ (only.2 _) (calls.2 _) _ _ hm _
    · obtain ⟨h₁, h₂, e⟩ := high r (only.1 r rfl)
      have one : 1 ≤ n := calls.1
      let N (v l) := mean (lawWith (simH g sim) (k v) ((l, c + 1), T)) fun r => (r.2.1.2 - (c + 1) : ℕ)
      have step (v l) : mean (lawWith (simH g sim) (k v) ((l, c + 1), T)) (fun r => (r.2.1.2 - c : ℕ)) = N v l + 1 := by
        rw [← mean_add_const]
        refine mean_congr _ fun r hr => ?_
        have := count_grows _ _ r hr
        exact_mod_cast (by simp only at this; omega : r.2.1.2 - c = r.2.1.2 - (c + 1) + 1)
      simp only [step, mean_add_const, ← e, Prover.joint, fresh, if_neg (show ¬ m < 2 by omega), mean_bind, mean_bind', mean_pure']
      refine h₁.two (fun y => mean_le_one _ fun a => mean_le_one _ fun v => mean_ind_le_one ..) fun y => ?_
      simp only [Option.elim, mean_bind, mean_map]
      rw [← add_assoc, ← mean_add_const, ← mean_mul, ← mean_add]
      refine mean_mono _ fun a _ => ?_
      rw [← mean_mul]
      exact h₂ y a _ _ _ (fun v => mean_ind_le_one ..) fun v => ih v (only.2 v) (calls.2 v) _ _ (show n - 1 < m - 1 by omega) T
end Vrf.Aborts

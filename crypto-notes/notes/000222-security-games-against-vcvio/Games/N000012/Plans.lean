import Indifferentiability.Main
import Indifferentiability.Witness
import Games.Layer.Quantum
/-! Note 000012, indifferentiability: plans against the quantum programs of note 000005. -/
open Sylvanite Sylvanite.Quantum SpongeIndiff Matrix ENNReal Finset Classical
open QueryEngine (pm UniM)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Sponge

variable {A B Q Ω Q₀ : Type} {R₀ : Q₀ → Type} [Fintype A] [Fintype B] [Fintype Ω]

/-- A distinguisher is an algorithm that returns a bit. -/
abbrev Judge (A Q : Type) [Fintype A] := Algorithm A Q Bool

/-- A distinguisher as a plan, which ends in the state `yes` or `no`. -/
def back (yes no : A) : Judge A Q → Plan A Q
  | .pure b => .act _ (reset (bif b then yes else no)).K (reset _).sum fun _ => .stop
  | .unif n k => .act _ (die n).K (die n).sum fun i => back yes no (k i)
  | .query (.inl I) k => .act I.n I.K I.sum fun i => back yes no (k i)
  | .query (.inr q) k => .ask q (back yes no (k ()))

/-- The measurement in the basis. -/
def look : Instr A := ⟨Fintype.card A, fun i => single ((Fintype.equivFin A).symm i) ((Fintype.equivFin A).symm i) 1, by
  rw [(Fintype.equivFin A).symm.sum_comp fun w => (single w w (1 : ℂ))ᴴ * single w w 1]
  simp only [conjTranspose_single, single_mul_single_same, star_one, one_mul]
  exact sum_single_one⟩

/-- A plan as a distinguisher, which measures at the end and tests `E`. -/
def up (E : A → Prop) : Plan A Q → Judge A Q
  | .stop => .query (.inl look) fun i => .pure (decide (E ((Fintype.equivFin A).symm i)))
  | .ask q p => .query (.inr q) fun _ => up E p
  | .act n K u p => .query (.inl ⟨n, K, u⟩) fun i => up E (p i)

theorem cost_back (yes no : A) (w : Q → ℕ) (d : Judge A Q) (s : ℕ) :
    (back yes no d).cost w ≤ s ↔ (dice d).Cost (Sum.elim (fun _ => 0) w) s := by
  induction d generalizing s with
  | pure b => exact ⟨fun _ => .pure _ _, fun _ => by simp [back, Plan.cost]⟩
  | unif n k ih => simp only [back, Plan.cost, dice, cost_sample, ← ih, Finset.sup_le_iff, mem_univ, forall_const]; rfl
  | query q k ih =>
    rcases q with I | q
    · simp only [back, Plan.cost, dice, cost_query, ← ih, Finset.sup_le_iff, mem_univ, forall_const]; simp
    · simp only [back, Plan.cost, dice, cost_query, ← ih, Sum.elim_inr]
      exact ⟨fun h => ⟨by omega, fun _ => Nat.le_sub_of_add_le (by rwa [add_comm])⟩, fun h => by have := h.2 (); omega⟩

theorem cost_up (E : A → Prop) (w : Q → ℕ) (p : Plan A Q) (s : ℕ) :
    p.cost w ≤ s ↔ (dice (up E p)).Cost (Sum.elim (fun _ => 0) w) s := by
  induction p generalizing s with
  | stop => exact ⟨fun _ => cost_query.2 ⟨Nat.zero_le _, fun _ => .pure _ _⟩, fun _ => Nat.zero_le _⟩
  | act n K u p ih => simp only [up, Plan.cost, dice, cost_query, ← ih, Finset.sup_le_iff, mem_univ, forall_const]; simp
  | ask q p ih => simp only [up, Plan.cost, dice, cost_query, ← ih, Sum.elim_inr, forall_const]; omega

abbrev val (O : Q → Matrix (A × B) (A × B) ℂ) : Judge A Q → (A × B → ℂ) → ℝ := mass lft O (· = true)

theorem pr_sum {n} (ρ : Fin n → Matrix A A ℂ) (E) : pr (∑ i, ρ i) E = ∑ i, pr (ρ i) E := by
  simp only [pr, Matrix.sum_apply, Complex.re_sum]
  rw [sum_comm]; exact sum_congr rfl fun a _ => by split <;> simp

theorem sum_single (t : A → A) (E : A → Prop) (v : A × B → ℂ) :
    ∑ i : Fin (Fintype.card A), ∑ x, (if E x.1 then
      ‖(lft (single (t ((Fintype.equivFin A).symm i)) ((Fintype.equivFin A).symm i) 1) *ᵥ v) x‖ ^ 2 else 0) =
      ∑ x, if E (t x.1) then ‖v x‖ ^ 2 else 0 := by
  rw [(Fintype.equivFin A).symm.sum_comp fun a => ∑ x : A × B, if E x.1 then ‖(lft (single (t a) a 1) *ᵥ v) x‖ ^ 2 else 0]
  simp only [Fintype.sum_prod_type, lft_mv, single, of_apply, ite_and, sum_ite_irrel, sum_const_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (t a)] <;> simp +contextual [eq_comm, sum_ite_irrel]
  split <;> simp

theorem pr_up (O : Ω → Q → Matrix (A × B) (A × B) ℂ) (E) (p : Plan A Q) (φ) :
    pr (p.state O φ) E = (∑ ω, val (O ω) (up E p) (φ ω)) / Fintype.card Ω := by
  induction p generalizing φ with
  | stop =>
    rw [Plan.state, pr_dens]
    congr; funext ω
    refine (sum_single id E (φ ω)).symm.trans ?_
    refine sum_congr rfl fun i _ => ?_
    by_cases h : E ((Fintype.equivFin A).symm i)
    · simp only [mass, h, decide_true, if_true]
      refine sum_congr rfl fun ⟨a, b⟩ _ => ?_
      by_cases e : (Fintype.equivFin A).symm i = a
      · exact if_pos (e ▸ h)
      · simp [look, lft_mv, single, e]
    · simp only [mass, h, decide_false, Bool.false_eq_true, if_false]
      refine sum_eq_zero fun ⟨a, b⟩ _ => ?_
      by_cases e : (Fintype.equivFin A).symm i = a
      · exact if_neg (e ▸ h)
      · simp [lft_mv, single, e]
  | ask q p ih => exact ih _
  | act n K u p ih => simp only [Plan.state, pr_sum, ih, up, mass, ← Finset.sum_div]; rw [sum_comm]

theorem pr_back (O : Ω → Q → Matrix (A × B) (A × B) ℂ) {yes no : A} (ne : no ≠ yes) (d : Judge A Q) (φ) :
    pr ((back yes no d).state O φ) (· = yes) = (∑ ω, val (O ω) d (φ ω)) / Fintype.card Ω := by
  induction d generalizing φ with
  | pure b =>
    simp only [back, Plan.state, pr_sum, pr_dens, ← Finset.sum_div]
    rw [sum_comm]
    congr; funext ω
    refine (sum_single (fun _ => bif b then yes else no) (· = yes) (φ ω)).trans ?_
    cases b <;> simp [mass, ne]
  | unif n k ih =>
    have e : ∀ (r : ℂ) (v : A × B → ℂ), lft (r • (1 : Matrix A A ℂ)) *ᵥ v = r • v := fun r v => funext fun ⟨a, b⟩ => by
      simp [lft_mv, one_apply]
    simp only [back, Plan.state, pr_sum, ih, mass, ← Finset.sum_div, die, e, mass_smul, ← mul_sum]
    rw [sum_comm, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]
  | query q k ih =>
    rcases q with I | q
    · simp only [back, Plan.state, pr_sum, ih, mass, ← Finset.sum_div]; rw [sum_comm]
    · exact ih ..

theorem lft_sum (I : Instr A) : ∑ i, (lft (I.K i) : Matrix (A × B) _ ℂ)ᴴ * lft (I.K i) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have := congrFun (congrFun I.sum a) a'
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, one_apply] at this
  by_cases h : b = b'
  · subst h; simpa [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, lft, one_apply, apply_ite] using this
  · simp [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, lft, one_apply, apply_ite, h, Ne.symm h]

variable [Fintype Q₀] [DecidableEq Q₀] [∀ q, Nonempty (R₀ q)]

/-- The register of the distinguisher, which starts in `i`, beside a memory that starts in `m`. -/
abbrev reg (Q₀ : Type) [Fintype Q₀] (i : Ket A) (m : B) : Reg Q₀ where
  W := A × B
  D := univ
  init := ⟨fun x => if x.2 = m then i.1 x.1 else 0, by simpa [Fintype.sum_prod_type, apply_ite] using i.2⟩

/-- The distinguisher as a quantum program, its queries being answered by the programs `c q`. -/
def prog {i : Ket A} {m : B} (c : Q → Prog R₀ (reg Q₀ i m) Q₀ R₀ Unit) (d : Judge A Q) : Prog R₀ (reg Q₀ i m) Q₀ R₀ Bool := beside lft_sum c d

/-- The chance that the distinguisher returns true when `ω` is uniform, the oracle is `H ω` and the programs `c q` answer its queries. -/
def chance [Nonempty Ω] {i : Ket A} {m : B} (c : Q → Prog R₀ (reg Q₀ i m) Q₀ R₀ Unit) (H : Ω → ∀ q, R₀ q) (d : Judge A Q) : ℝ≥0∞ :=
  ((PMF.uniformOfFintype Ω).bind fun ω => (den Comp.ask (prog c d)).eval (H ω)) true

theorem mean_eq [Nonempty Ω] {i : Ket A} {m : B} {c : Q → Prog R₀ (reg Q₀ i m) Q₀ R₀ Unit} {H : Ω → _} {O : Ω → Q → _}
    (h : ∀ ω q, Acts (H ω) (c q) (O ω q)) (d : Judge A Q) :
    (∑ ω, val (O ω) d fun x => if x.2 = m then i.1 x.1 else 0) / Fintype.card Ω = (chance c H d).toReal := by
  refine (mean_mass lft_sum h (fun _ => (· = true)) d).trans (congrArg _ ?_)
  simp only [chance, prog, true_eq_Ex, Ex_bind, Pr_eq_Ex]
  congr; funext ω; congr; funext b; cases b <;> simp

/-- The standard query that reads the address `a` off one part of the register and acts on the other. -/
def ask {M : Reg Q₀} {X Z : Type} (hD : M.D = univ) (e : M.W ≃ X × Z) (a : X → Option Q₀) (π : ∀ q, R₀ q → Equiv.Perm Z) :
    Prog R₀ M Q₀ R₀ Unit :=
  .query (.inl (.query (Query.std M e (fun x => (a x).map fun q => ⟨q, hD ▸ mem_univ q⟩) π))) .pure

theorem acts_ask {M : Reg Q₀} {X Z : Type} (hD : M.D = univ) (e : M.W ≃ X × Z) (a : X → Option Q₀) (π : ∀ q, R₀ q → Equiv.Perm Z)
    (H : ∀ q, R₀ q) {σ : M.W → M.W} (h : ∀ w, e (σ w) = ((e w).1, (a (e w).1).elim (e w).2 fun q => π q (H q) (e w).2)) :
    Acts H (ask hD e a π) (pm σ) := Acts.query _ fun w w' => by
  have : σ w' = (Query.std M e (fun x => (a x).map fun q => ⟨q, hD ▸ mem_univ q⟩) π).σ H w' := e.injective (by
    rw [h]; cases c : a (e w').1 <;> simp [Query.std, Equiv.prodShear, c])
  rw [← this]; simp [pm]

section outputs
variable {W Z V I : Type} [Fintype W] [Fintype Z] [Fintype V] [AddCommGroup V] {ℓ : ℕ} {i : Ket (W × Z × (Fin ℓ → V))} {m : B}
  (at' : I → Q₀) (out : ∀ q, R₀ q → V) (addr : W → Fin ℓ → Option I)

/-- A construction query: one standard query for each listed output register `j`, at the input `addr a j`. -/
def outputs : List (Fin ℓ) → Prog R₀ (reg Q₀ i m) Q₀ R₀ Unit
  | [] => .pure ()
  | j :: l => (outputs l).bind fun _ => ask (X := W × Z × B) rfl
      ⟨fun x => ((x.1.1, x.1.2.1, x.2), x.1.2.2), fun x => ((x.1.1, x.1.2.1, x.2), x.1.2.2), fun _ => rfl, fun _ => rfl⟩
      (fun x => (addr x.1 j).map at') fun q r => Equiv.addRight (Pi.single j (out q r))

theorem acts_list (H : ∀ q, R₀ q) (l : List (Fin ℓ)) (hl : l.Nodup) : Acts H (outputs (i := i) (m := m) at' out addr l)
    (pm fun x => ((x.1.1, x.1.2.1, fun j => x.1.2.2 j + if j ∈ l then (addr x.1.1 j).elim 0 fun w => out _ (H (at' w)) else 0), x.2)) := by
  induction l with
  | nil => refine Eq.subst (motive := Acts _ _) ?_ Acts.skip; ext x y; simp [pm, one_apply]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    have := (ih hl).seq (acts_ask (M := reg Q₀ i m) (X := W × Z × B) rfl
      ⟨fun x => ((x.1.1, x.1.2.1, x.2), x.1.2.2), fun x => ((x.1.1, x.1.2.1, x.2), x.1.2.2), fun _ => rfl, fun _ => rfl⟩
      (fun x => (addr x.1 j).map at') (fun q r => Equiv.addRight (Pi.single j (out q r))) H
      (σ := fun x => ((x.1.1, x.1.2.1, fun k => x.1.2.2 k + if k = j then (addr x.1.1 k).elim 0 fun w => out _ (H (at' w)) else 0), x.2))
      fun x => by
        refine Prod.ext rfl (funext fun k => ?_)
        cases c : addr x.1.1 j <;> by_cases e : k = j <;> simp [c, e])
    intro ψ
    obtain ⟨φ, e, r⟩ := this ψ
    refine ⟨φ, e.trans ?_, r⟩
    refine ((mulVec_mulVec ..).symm.trans (pm_mv ..)).trans ?_
    congr; funext x
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))) rfl
    by_cases e : k = j
    · subst e; simp [hj]
    · simp [e]

theorem acts_outputs (H : ∀ q, R₀ q) {g : W → Fin ℓ → V} (h : ∀ a j, g a j = (addr a j).elim 0 fun w => out _ (H (at' w))) :
    Acts H (outputs (i := i) (m := m) at' out addr (List.finRange ℓ)) (pm fun x => ((x.1.1, x.1.2.1, fun j => x.1.2.2 j + g x.1.1 j), x.2)) := by
  simpa [h] using acts_list (i := i) (m := m) at' out addr H _ (List.nodup_finRange ℓ)
end outputs

theorem atAddr_unitary {W Z Y : Type} [Fintype W] [Fintype Z] [Fintype Y] {V : Q → Matrix (Z × B) (Z × B) ℂ}
    {_ : DecidableEq (Z × B)} (hV : ∀ q, (V q)ᴴ * V q = 1) (ad : W → Q) (_ : DecidableEq ((W × Z × Y) × B)) :
    (atAddr ad V : Matrix ((W × Z × Y) × B) _ ℂ)ᴴ * atAddr ad V = 1 := by
  have e : (atAddr ad V : Matrix ((W × Z × Y) × B) _ ℂ)ᴴ = atAddr ad fun q => (V q)ᴴ := by
    ext x y
    simp only [atAddr, conjTranspose_apply, of_apply]
    by_cases h : x.1.1 = y.1.1 ∧ x.1.2.2 = y.1.2.2
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, h.1]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩, star_zero]
  have u : ∀ q, (V q)ᴴ * V q = pm fun x => x := fun q => (hV q).trans (by ext; simp [pm, one_apply])
  rw [e, atAddr_mul]
  simp only [u, atAddr_pm]
  ext; simp [pm, one_apply]

end Games.N000012.Sponge

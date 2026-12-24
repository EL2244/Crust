import OracleKit.Model
import Games.Layer.Quantum
/-! Note 000012, oracle lemmas. Against one oracle, a run of the note is a quantum program of note 000005. -/
open Sylvanite Sylvanite.Quantum OracleKit DepthBound Matrix Finset Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Runs
variable {X Y M C E : Type} [Fintype X] [Fintype Y] [Fintype M] [Fintype E] [AddCommGroup Y] [Inhabited M] {n T : ℕ}

instance : Nonempty Y := ⟨0⟩

/-- The register of a run. -/
abbrev reg (X Y M : Type) [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y] [Inhabited M] (n T : ℕ) : Reg X where
  W := St Y M n T
  D := univ
  init := ⟨fun w => if w = (0, default, 0) then 1 else 0, by simp [apply_ite]⟩

abbrev Program (X Y M : Type) [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y] [Inhabited M] (n T : ℕ) :=
  Quantum.Prog (fun _ : X => Y) (reg X Y M n T) X fun _ => Y

/-- The measurement of `f`. -/
def measure {W : Type} [Fintype W] [DecidableEq W] (f : W → E) : Instr W :=
  ⟨Fintype.card E, fun i => diagonal fun w => if f w = (Fintype.equivFin E).symm i then 1 else 0, by
    rw [(Fintype.equivFin E).symm.sum_comp fun e => (diagonal fun w => if f w = e then (1 : ℂ) else 0)ᴴ * diagonal fun w => if f w = e then 1 else 0]
    ext w w'
    simp only [diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.sum_apply, diagonal_apply, one_apply]
    split <;> simp [apply_ite]⟩

def read {α} (f : St Y M n T → E) (k : E → Program X Y M n T α) : Program X Y M n T α :=
  .query (.inl (.act (measure f))) fun i => k ((Fintype.equivFin E).symm i)

/-- A unitary that the counter controls. -/
def controlled (V : Fin (T + 1) → Matrix (M × (Fin n → Y)) (M × (Fin n → Y)) ℂ) : Matrix (St Y M n T) (St Y M n T) ℂ :=
  of fun w w' => if w.1 = w'.1 then V w.1 w.2 w'.2 else 0

theorem controlled_unitary {V : Fin (T + 1) → Matrix (M × (Fin n → Y)) (M × (Fin n → Y)) ℂ} (h : ∀ c, (V c)ᴴ * V c = 1) :
    (controlled V)ᴴ * controlled V = 1 := by
  ext ⟨c, u⟩ ⟨c', u'⟩
  have := congrFun (congrFun (h c) u) u'
  rw [mul_apply, Fintype.sum_prod_type, sum_eq_single c (fun b _ ne => by simp [controlled, ne]) (by simp)]
  by_cases e : c = c'
  · subst e; simpa [controlled, mul_apply, one_apply] using this
  · simp [controlled, e]

/-- Adds the number of inputs to the counter, modulo its range. -/
def count (inp : M → Fin n → Option X) : Matrix (St Y M n T) (St Y M n T) ℂ :=
  of fun w w' => if w' = (w.1 - Fin.ofNat _ (wid (inp w.2.1)), w.2) then 1 else 0

theorem count_unitary (inp : M → Fin n → Option X) : (count inp : Matrix (St Y M n T) _ ℂ)ᴴ * count inp = 1 := by
  ext u u'
  rw [mul_apply, sum_eq_single (u.1 + Fin.ofNat _ (wid (inp u.2.1)), u.2) (fun w _ ne => by
    have : u ≠ (w.1 - Fin.ofNat _ (wid (inp w.2.1)), w.2) := by rintro rfl; exact ne (by simp)
    rw [conjTranspose_apply, count, of_apply, if_neg this, star_zero, zero_mul]) (by simp)]
  simp [count, one_apply, eq_comm]

/-- One standard query for each listed response register. -/
def asks (inp : M → Fin n → Option X) : List (Fin n) → Program X Y M n T Unit
  | [] => .pure ()
  | j :: l => (asks inp l).bind fun _ => .query (.inl (.query (Query.std (reg X Y M n T) (Equiv.prodAssoc ..).symm
      (fun x => (inp x.2 j).map (⟨·, mem_univ _⟩)) fun _ y => Equiv.addRight (Pi.single j y)))) .pure

theorem acts_asks (H : X → Y) (inp : M → Fin n → Option X) (l : List (Fin n)) (hl : l.Nodup) : ∃ U, Acts H (asks (T := T) inp l) U ∧
    ∀ v w, (U *ᵥ v) w = v (w.1, w.2.1, fun j => w.2.2 j - if j ∈ l then (inp w.2.1 j).elim 0 H else 0) := by
  induction l with
  | nil => exact ⟨1, Acts.skip, by simp⟩
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨U, a, e⟩ := ih hl
    refine ⟨_, a.seq (Acts.query _ (U := of fun w w' : St Y M n T => if w = (w'.1, w'.2.1, w'.2.2 + Pi.single j ((inp w'.2.1 j).elim 0 H)) then 1 else 0)
      fun w w' => if_congr (by cases c : inp w'.2.1 j <;> simp [Query.std, Equiv.prodShear, c]) rfl rfl), fun v w => ?_⟩
    rw [← mulVec_mulVec, mulVec, dotProduct, sum_eq_single (w.1, w.2.1, w.2.2 - Pi.single j ((inp w.2.1 j).elim 0 H))
      (fun w' _ ne => by rw [of_apply, if_neg, zero_mul]; rintro rfl; exact ne (by simp)) (by simp), e]
    simp only [of_apply, sub_add_cancel, if_true, one_mul]
    congr; funext k
    by_cases c : k = j
    · subst c; simp [hj]
    · simp [c]

/-- A run as a program, which returns the label and the measured registers. -/
def up : OracleKit.Prog X Y M C n T → C → Program X Y M n T (C × St Y M n T)
  | .stop, l => read id fun w => .pure (l, w)
  | .step (.act V h) k, l => (Comp.query (.inl (.act (unitary _ (controlled_unitary fun c => by convert h c)))) fun _ => .pure ()).bind
      fun _ => up (k ()) l
  | .step (.round inp) k, l => read (fun w => decide (Fits inp w)) fun b => bif b then
      ((asks inp (List.finRange n)).bind fun _ => .query (.inl (.act (unitary _ (count_unitary inp)))) fun _ => .pure ()).bind
        fun _ => up (k true) l else up (k false) l
  | .step (@Op.read _ _ _ _ _ _ _ _ _ _ f) k, l => read f fun e => up (k e) l
  | .step (@Op.coin _ _ _ _ _ _ _ _ _ _ μ _ _ _ _) k, l => .sample (PMF.ofFintype (fun e => ENNReal.ofReal (μ.p e)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => μ.nonneg e, μ.total, ENNReal.ofReal_one])) fun e => up (k e) l
  | .step (.close _) k, l | .step (.release _) k, l => up (k ()) l
  | .step (.call a) k, l => .query (.inr a) fun y => up (k y) l
  | .step (.note c) k, _ => up (k ()) c

/-- The weight of the final states that meet `G`. -/
def val (H : X → Y) (G : C → St Y M n T → Prop) : OracleKit.Prog X Y M C n T → C → (St Y M n T → ℂ) → ℝ
  | .stop, l, v => wt (G l) v
  | .step o k, l, v => ∑ e, val H G (k e) (match o with | .note c => c | _ => l) (o.kraus H H e v)

theorem val_nonneg (H : X → Y) (G) (P : OracleKit.Prog X Y M C n T) (l v) : 0 ≤ val H G P l v := by
  induction P generalizing l v with
  | stop => exact sum_nonneg fun _ _ => by split <;> positivity
  | step o k ih => exact sum_nonneg fun _ _ => ih ..

theorem val_smul (H : X → Y) (G) (P : OracleKit.Prog X Y M C n T) (l) (r : ℝ) (v) : val H G P l ((r : ℂ) • v) = r ^ 2 * val H G P l v := by
  induction P generalizing l v with
  | stop => simp [val, wt, mul_sum, mul_pow]
  | step o k ih =>
    simp only [val, mul_sum, ← ih]
    congr; funext e; congr 1; funext w
    cases o with
    | act V h => exact congrFun (mulVec_smul (V w.1) (r : ℂ) fun u => v (w.1, u)) w.2
    | round inp => cases e <;> simp [Op.kraus, OracleKit.query, cut]
    | call a => simp only [Op.kraus]; split <;> simp
    | read => simp [Op.kraus, cut]
    | coin => simp [Op.kraus, mul_left_comm]
    | _ => rfl

theorem sum_eq_val (H : X → Y) (G) (P : OracleKit.Prog X Y M C n T) (c : Cfg X Y M C n T) :
    P.sum (fun _ _ => 0) (fun c => wt (G c.lab) (c.ψ H H)) c = val H G P c.lab (c.ψ H H) := by
  induction P generalizing c with
  | stop => rfl
  | step o k ih =>
    have m : merge c.rel H H = H := funext fun x => by simp [merge]
    simp only [Prog.sum, zero_add, ih, val, Cfg.next, m]
    cases o <;> rfl

theorem ex_read {α} (H : X → Y) (f : St Y M n T → E) (k : E → Program X Y M n T α) (g) (ψ : Ket (St Y M n T)) {V : E → (St Y M n T → ℂ) → ℝ}
    (h0 : ∀ e v, 0 ≤ V e v) (h2 : ∀ e (r : ℝ) v, V e ((r : ℂ) • v) = r ^ 2 * V e v)
    (h : ∀ e (φ : Ket _), ENNReal.ofReal (V e φ.1) = Ex (((k e).sim (step Comp.ask) φ).eval H) g) :
    ENNReal.ofReal (∑ e, V e (cut (f · = e) ψ.1)) = Ex (((read f k).sim (step Comp.ask) ψ).eval H) g := by
  change _ = Ex (PMF.bind ((measure f).born ψ) fun o => ((k ((Fintype.equivFin E).symm o.1)).sim (step Comp.ask) o.2).eval H) _
  simp only [Ex_bind, ← h]
  rw [← sum_eq_born (measure f) ψ (V := fun i => V ((Fintype.equivFin E).symm i)) (fun _ _ => h0 ..) fun _ _ _ => h2 ..,
    ← (Fintype.equivFin E).symm.sum_comp]
  congr; funext i; congr; funext w
  simp [measure, cut, mulVec_diagonal]

theorem ex_acts {α} {H : X → Y} {c U} (a : Acts H c U) (k : Program X Y M n T α) (g) (ψ : Ket (St Y M n T)) {V : (St Y M n T → ℂ) → ℝ}
    (h : ∀ φ : Ket _, ENNReal.ofReal (V φ.1) = Ex ((k.sim (step Comp.ask) φ).eval H) g) :
    ENNReal.ofReal (V (U *ᵥ ψ.1)) = Ex (((c.bind fun _ => k).sim (step Comp.ask) ψ).eval H) g := by
  obtain ⟨φ, e, r⟩ := a ψ
  rw [sim_bind, eval_bind, r, PMF.pure_bind, ← h, e]

theorem val_eq (H : X → Y) (G) (P : OracleKit.Prog X Y M C n T) (l) (ψ : Ket (St Y M n T)) : ENNReal.ofReal (val H G P l ψ.1) =
    Ex (((up P l).sim (step Comp.ask) ψ).eval H) fun o => if G o.1.1 o.1.2 then 1 else 0 := by
  induction P generalizing l ψ with
  | stop =>
    refine Eq.trans (congrArg _ ?_) (ex_read H id _ _ ψ (V := fun w v => if G l w then ∑ x, ‖v x‖ ^ 2 else 0)
      (fun _ _ => by split <;> positivity) (fun _ _ _ => by simp [mul_sum, mul_pow]) fun w φ => by
        simp only [Comp.sim, Comp.eval, Ex_pure, φ.2]; split <;> simp)
    simp [val, wt, cut, apply_ite]
  | step o k ih =>
    cases o with
    | act V h =>
      refine Eq.trans (congrArg _ ?_) (ex_acts (Acts.unitary _) _ _ ψ (ih () l))
      refine (Fintype.sum_unique (ι := Unit) _).trans (congrArg _ (funext fun w => ?_))
      simp [Op.kraus, controlled, mulVec, dotProduct, Fintype.sum_prod_type (α₁ := Fin (T + 1))]
    | round inp =>
      obtain ⟨U, a, e⟩ := acts_asks (T := T) H inp _ (List.nodup_finRange n)
      refine Eq.trans (congrArg _ ?_) (ex_read H (fun w => decide (Fits inp w)) _ _ ψ
        (V := fun b v => bif b then val H G (k true) l ((count inp * U) *ᵥ v) else val H G (k false) l v)
        (fun b _ => by cases b <;> exact val_nonneg ..) (fun b _ _ => by cases b <;> simp only [cond, mulVec_smul, val_smul]) fun
          | true, φ => ex_acts (a.seq (Acts.unitary _)) _ _ φ (ih true l)
          | false, φ => ih false l φ)
      refine (Fintype.sum_bool _).trans (Eq.trans ?_ (Fintype.sum_bool _).symm)
      simp only [cond, Op.kraus, decide_eq_true_eq, decide_eq_false_iff_not]
      congr 2
      funext w
      rw [← mulVec_mulVec, mulVec, dotProduct, sum_eq_single (w.1 - Fin.ofNat _ (wid (inp w.2.1)), w.2)
        (fun w' _ ne => by rw [count, of_apply, if_neg ne, zero_mul]) (by simp), e]
      simp only [count, of_apply, if_true, one_mul, List.mem_finRange, cut, Fits, OracleKit.query]
      have lt := w.1.2
      by_cases c : wid (inp w.2.1) ≤ w.1
      · have : w.1 - Fin.ofNat _ (wid (inp w.2.1)) = ⟨w.1 - wid (inp w.2.1), by omega⟩ := Fin.ext (by
          rw [Fin.coe_sub_iff_le.2 (by rwa [Fin.le_def, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]), Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)])
        rw [if_pos c, this, if_pos (by dsimp only; omega)]
      · rw [if_neg c, if_neg]
        intro fit
        have : Fin.ofNat (T + 1) (wid (inp w.2.1)) = ⟨wid (inp w.2.1), by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [this, Fin.coe_sub_iff_lt.2 (by exact not_le.1 c)] at fit
        dsimp only at fit; omega
    | read E f => exact ex_read H f _ _ ψ (V := fun e => val H G (k e) l) (fun _ _ => val_nonneg ..) (fun _ _ _ => val_smul ..) fun e => ih e l
    | coin E μ Z b b0 le =>
      simp only [up, Comp.sim, Comp.eval, Ex_bind, ← ih, val, Op.kraus, val_smul, Real.sq_sqrt (μ.nonneg _)]
      rw [Ex, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (μ.nonneg e) (val_nonneg ..)]
      exact sum_congr rfl fun e _ => ENNReal.ofReal_mul (μ.nonneg e)
    | call a =>
      refine Eq.trans (congrArg _ ?_) (ih (H a) l ψ)
      refine (sum_eq_single (H a) (fun y _ ne => ?_) (by simp)).trans (by simp [Op.kraus])
      simpa [Op.kraus, Ne.symm ne] using val_smul H G (k y) l 0 0
    | close Z => exact (congrArg _ (Fintype.sum_unique (ι := Unit) _)).trans (ih () l ψ)
    | release Z => exact (congrArg _ (Fintype.sum_unique (ι := Unit) _)).trans (ih () l ψ)
    | note c => exact (congrArg _ (Fintype.sum_unique (ι := Unit) _)).trans (ih () c ψ)

/-- With one oracle `H` for rounds and calls, a run has the probabilities of its program. -/
theorem pr_up [Inhabited C] (H : X → Y) (G : C → St Y M n T → Prop) (P : OracleKit.Prog X Y M C n T) :
    ENNReal.ofReal (P.pr H H G) = Pr ((den Comp.ask (up P default)).eval H) fun o => G o.1 o.2 := by
  refine (congrArg _ (sum_eq_val H G P .start)).trans (Eq.trans ?_ ((val_eq H G P default (reg X Y M n T).init).trans ?_))
  · congr!
  · change _ = Pr (Comp.eval _ (Comp.bind _ _)) _
    simp only [Pr_eq_Ex, eval_bind, Ex_bind, Function.comp, Comp.eval, Ex_pure]

theorem cost_mono {Q α} {R : Q → Type} {w} {c : Comp Q R α} {a b} (h : c.Cost w a) (le : a ≤ b) : c.Cost w b := by
  induction h generalizing b with
  | pure => exact .pure _ _
  | query q k a _ ih => exact cost_query.2 ⟨by omega, fun r => ih r (by omega)⟩
  | sample p k a _ ih => exact .sample _ _ _ fun x => ih x le

theorem cost_asks {α} {a₀ : ℕ} (inp : M → Fin n → Option X) (l : List (Fin n)) (k : Program X Y M n T α) (m) (h : k.Cost (weight 1 fun _ => a₀) m) :
    ((asks inp l).bind fun _ => k).Cost (weight 1 fun _ => a₀) (l.length + m) := by
  induction l generalizing k m with
  | nil => simpa [asks, Comp.bind] using h
  | cons j l ih =>
    rw [asks, bind_assoc, List.length_cons, add_assoc]
    exact ih _ _ (.query _ _ m fun _ => h)

theorem cost_up_from (a₀ D : ℕ) (P : OracleKit.Prog X Y M C n T) (c l) (h : P.All (fun c o => o.IsRound → c.rounds < D) c)
    (g : P.All (fun _ o => a₀ = 0 ∨ ∀ a, o ≠ .call a) c) :
    (up P l).Cost (weight 1 fun _ => a₀) (n * (D - c.rounds)) := by
  have free : ∀ {I : Instr (St Y M n T)} {k : Fin I.n → Program X Y M n T (C × St Y M n T)} {m}, (∀ i, (k i).Cost (weight 1 fun _ => a₀) m) →
      (Comp.query (.inl (.act I)) k : Program X Y M n T _).Cost (weight 1 fun _ => a₀) m := fun h => cost_query.2 ⟨Nat.zero_le _, h⟩
  induction P generalizing c l with
  | stop => exact free fun _ => .pure _ _
  | step o k ih =>
    replace ih := fun e l => ih e _ l (h.2 e) (g.2 e)
    cases o with
    | act V u => exact free fun _ => ih () l
    | round inp =>
      have e : n * (D - c.rounds) = (List.finRange n).length + n * (D - (c.rounds + 1)) := by
        have := h.1 trivial
        rw [List.length_finRange, show D - c.rounds = D - (c.rounds + 1) + 1 by omega]; ring
      refine free fun i => ?_
      rw [e]
      cases (Fintype.equivFin Bool).symm i
      · exact cost_mono (ih false l) (Nat.le_add_left ..)
      · simp only [cond, bind_assoc]
        exact cost_asks _ _ _ _ (free fun _ => ih true l)
    | read E f => exact free fun _ => ih _ l
    | coin => exact .sample _ _ _ fun e => ih e l
    | call a =>
      obtain rfl : a₀ = 0 := g.1.resolve_right fun n => n a rfl
      exact cost_query.2 ⟨Nat.zero_le _, fun y => ih y l⟩
    | close Z => exact ih () l
    | release Z => exact ih () l
    | note a => exact ih () a

theorem all_mono {p q} (h : ∀ c o, p c o → q c o) (P : OracleKit.Prog X Y M C n T) (c) (a : P.All p c) : P.All q c := by
  induction P generalizing c with
  | stop => trivial
  | step o k ih => exact ⟨h _ _ a.1, fun e => ih e _ (a.2 e)⟩

/-- A run of depth `D` with `n` response registers makes at most `n * D` standard queries. Its classical calls are not counted. -/
theorem cost_up [Inhabited C] {D : ℕ} {P : OracleKit.Prog X Y M C n T} (h : P.Depth D) : (up P default).Cost (weight 1 fun _ => 0) (n * D) :=
  cost_up_from 0 D P .start default h (all_mono (fun _ _ _ => .inl rfl) P _ h)

/-- A plain run makes no classical call, so `n * D` bounds all its queries. -/
theorem cost_plain [Inhabited C] {D : ℕ} {P : OracleKit.Prog X Y M C n T} (h : P.Depth D) (g : P.Plain) :
    (up P default).Cost (weight 1 fun _ => 1) (n * D) :=
  cost_up_from 1 D P .start default h (all_mono (fun _ _ a => .inr a.1) P _ g)

end Games.N000012.Runs

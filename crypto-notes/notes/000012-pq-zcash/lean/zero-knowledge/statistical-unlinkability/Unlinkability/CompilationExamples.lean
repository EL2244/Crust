import CosetLeafHiding.CompilationTheorem
/-! Companions of the compilation theorem: shift transform, examples, explicit restart output, HVZK ⇒ PWI. -/
set_option linter.unusedSectionVars false
namespace HashProofs.CompileCore
open Finset HashProofs.AdaptiveIndist

section shift
variable {Msg C J M Ω Ω' : Type*} [Fintype J] [DecidableEq J] [AddCommGroup M] [Fintype M]
  [Fintype Ω] [Fintype Ω'] {n : ℕ}

def kx (κ : Fin n → M) (i : ℕ) : M := if h : i < n then κ ⟨i, h⟩ else 0

/-- round-i message carries the fresh public shift k0_i -/
def shMsg (msg : Ω → List C → Msg) (x : Ω × (Fin n → M)) (c : List C) : Msg × M :=
  (msg x.1 c, kx x.2 c.length)

def shiftOf : List (Msg × M) → ℕ → M
  | [], _ => 0
  | m :: ms, i => if ms.length = i then m.2 else shiftOf ms i

def proj (v : View (Msg × M) C) : View Msg C := (v.1.map Prod.fst, v.2)

theorem fed_sh (msg : Ω → List C → Msg) (x : Ω × (Fin n → M)) (c : List C) (ms) :
    fed (shMsg msg x) c = ms ↔ fed (msg x.1) c = ms.map Prod.fst ∧
      fed (fun c : List C => kx x.2 c.length) c = ms.map Prod.snd := by
  induction c generalizing ms with
  | nil => cases ms <;> simp [fed]
  | cons a c ih =>
    cases ms with
    | nil => simp [fed]
    | cons m ms =>
      simp only [fed, List.map_cons, List.cons.injEq, ih, shMsg, Prod.ext_iff]
      tauto

theorem shiftOf_fed (msg : Ω → List C → Msg) (x : Ω × (Fin n → M)) (c : List C) (i : ℕ)
    (hi : i < c.length) : shiftOf (fed (shMsg msg x) c) i = kx x.2 i := by
  induction c with
  | nil => simp at hi
  | cons a c ih =>
    simp only [fed, shiftOf, fed_length]
    split_ifs with e
    · simp [shMsg, e]
    · exact ih (by simp at hi; omega)

/-- any prover, with uniform leaves or not, becomes an IOP after one fresh public shift per round -/
def shiftIOP (lvl : J → ℕ) (hl : ∀ j, lvl j < n) (opened : View Msg C → J → Bool)
    (ans : View Msg C → J → M) (msg : Ω → List C → Msg) (leaf : Ω → List C → J → M)
    (hans : ∀ r (c : List C) j, c.length = n → opened (fed (msg r) c, c) j →
      ans (fed (msg r) c, c) j = leaf r (pre c (lvl j)) j) :
    IOP n lvl (fun v : View (Msg × M) C => opened (proj v))
      (fun v j => ans (proj v) j + shiftOf v.1 (lvl j)) (Ω × (Fin n → M)) where
  msg := shMsg msg
  leaf x c j := leaf x.1 c j + kx x.2 (lvl j)
  leaf_uniform j c hc e g := by
    classical
    rw [sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    have hk : ∀ (s s' : Fin n → M), (∀ b, b ≠ ⟨lvl j, hl j⟩ → s b = s' b) →
        ∀ i < lvl j, kx s i = kx s' i := by
      intro s s' hs i hi
      unfold kx
      split_ifs with h
      · exact hs _ (fun e => by simp at e; omega)
      · rfl
    have := sum_indep (V := M) (⟨lvl j, hl j⟩ : Fin n)
      (fun κ => past lvl (shMsg msg) (fun x c j => leaf x.1 c j + kx x.2 (lvl j)) (lvl j) c (r, κ))
      (fun s s' hs => by
        unfold past
        congr 1
        · funext i
          split_ifs with hi
          · have : (pre c i).length = i := by simp [pre]; omega
            simp [shMsg, this, hk s s' hs i hi]
          · rfl
        · funext b
          split_ifs with hi
          · simp [hk s s' hs _ hi]
          · rfl)
      (fun A v => e A * g (leaf r c j + v))
    have e2 : ∑ v, g (leaf r c j + v) = ∑ m, g m := Equiv.sum_comp (Equiv.addLeft _) g
    simp only [← mul_sum, e2, mul_div_assoc] at this
    rw [← this]
    exact sum_congr rfl fun κ _ => by simp [kx, hl j]
  hans x c j hc ho := by
    have e : proj (fed (shMsg msg x) c, c) = (fed (msg x.1) c, c) := by
      simp [proj, ((fed_sh msg x c _).mp rfl).1]
    simp only [e] at ho ⊢
    rw [hans _ _ _ hc ho, shiftOf_fed _ _ _ _ (hc ▸ hl j)]

theorem pFed_shift [DecidableEq Msg] [DecidableEq M] (msg : Ω → List C → Msg)
    (v : View (Msg × M) C) :
    pFed (fun _ => 1 / (Fintype.card (Ω × (Fin n → M)) : ℝ)) (shMsg (n := n) msg) v
      = pFed (fun _ => 1 / (Fintype.card Ω : ℝ)) msg (proj v) *
        ∑ κ : Fin n → M, if fed (fun c : List C => kx κ c.length) v.2 = v.1.map Prod.snd
          then 1 / (Fintype.card (Fin n → M) : ℝ) else 0 := by
  unfold pFed
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun κ _ => ?_
  simp only [fed_sh, proj, Fintype.card_prod, Nat.cast_mul, ite_and]
  split_ifs <;> simp [mul_comm] <;> tauto

/-- the shift preserves PWI -/
theorem shift_pwi [DecidableEq Msg] [DecidableEq M] (Good : View Msg C → Prop)
    (msg : Ω → List C → Msg) (msg' : Ω' → List C → Msg)
    (h : PWI Good n (fun _ => 1 / (Fintype.card Ω : ℝ)) msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) msg') :
    PWI (fun v : View (Msg × M) C => Good (proj v)) n
      (fun _ => 1 / (Fintype.card (Ω × (Fin n → M)) : ℝ)) (shMsg (n := n) msg)
      (fun _ => 1 / (Fintype.card (Ω' × (Fin n → M)) : ℝ)) (shMsg (n := n) msg') := by
  intro v hn hv
  rw [pFed_shift, pFed_shift, h (proj v) hn hv]
end shift

section examples
variable {M : Type*} [AddCommGroup M] [Fintype M] [DecidableEq M]

def share (w r : M) (j : Bool) : M := if j then r + w else r

theorem share_sum (w : M) (j : Bool) (g : M → ℝ) : ∑ r, g (share w r j) = ∑ m, g m := by
  cases j
  · rfl
  · exact Equiv.sum_comp (Equiv.addRight w) g

/-- one tree with leaves r, r + w; the first challenge opens one of them -/
def ex1 (w : M) : IOP (Msg := M) (C := Bool) 2 (fun _ : Bool => 0)
    (fun v j => v.2.getLastD false == j) (fun v _ => v.1.headD 0) M where
  msg r c := match c with | [] => 0 | a :: _ => share w r a
  leaf r _ j := share w r j
  leaf_uniform j c _ e g := by
    have c1 := cardV_pos (V := M)
    simp only [past, Nat.not_lt_zero, ite_false, ← mul_sum, share_sum, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp
  hans r c j hc ho := by
    match c, hc with
    | [b, a], _ => simp [fed] at ho ⊢; rw [ho]

theorem ex1_pwi (w w' : M) : PWI (fun _ => True) 2 (fun _ => 1 / (Fintype.card M : ℝ)) (ex1 w).msg
    (fun _ => 1 / (Fintype.card M : ℝ)) (ex1 w').msg := by
  rintro ⟨ms, c⟩ hc -
  match c, hc with
  | [b, a], _ =>
    exact (share_sum w a fun m => if [m, 0] = ms then 1 / (Fintype.card M : ℝ) else 0).trans
      (share_sum w' a fun m => if [m, 0] = ms then 1 / (Fintype.card M : ℝ) else 0).symm

/-- any function of (k, d) is a causal challenge function once the first message is sent -/
theorem ex1_causal {K Z : Type*} (H : K → (Bool → Z) → List M → Bool) :
    Causal (fun _ : Bool => 0) (fun k d ms => if ms = [] then false else H k d ms) := by
  intro k d d' ms hd
  cases ms with
  | nil => simp
  | cons m ms => rw [show d = d' from funext fun j => hd j (by simp)]

/-- closed instance of the compilation theorem: no IOP hypothesis is left -/
theorem compile_closed_example {K V Z : Type*} [Fintype K] [Nonempty K] [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype Z] [DecidableEq Z] (T : K → V → M) (hT : DiffUniform T) (h : Bool → M × V → Z)
    (H : K → (Bool → Z) → List M → Bool) (w w' : M) (φ)
    (h0 : ∀ k d v t, 0 ≤ φ k d v t) (h1 : ∀ k d v t, φ k d v t ≤ 1) :
    |((ex1 w).attempts T (fun _ k => k) (fun _ : Unit => h) (fun _ => ex1_causal H) (by simp)
          (fun _ => True) (fun _ _ => rfl)).real φ
      - ((ex1 w').attempts T (fun _ k => k) (fun _ : Unit => h) (fun _ => ex1_causal H) (by simp)
          (fun _ => True) (fun _ _ => rfl)).real φ|
      ≤ 2 * Real.sqrt (Fintype.card Z / Fintype.card V) := by
  simpa using (compilation_theorem T (fun _ k => k) (fun _ : Unit => h) (ex1 w) (ex1 w') (fun _ => ex1_causal H)
    (by simp) (fun _ => True) (fun _ _ => rfl) (ex1_pwi w w') _
    (fun _ j => leaf_hiding_primal T hT (h j)) φ h0 h1).2

def ex2msg (w r : M) : List Bool → M
  | [a, _] => share w r a
  | _ => 0

/-- two levels: r sealed in round 0, r + w in round 1 (determined by the past, so leaf uniformity comes only
from the shift); the second challenge opens one of them -/
def ex2 (w : M) := shiftIOP (n := 3) (fun j : Bool => if j then 1 else 0)
  (by rintro (_ | _) <;> simp) (fun v j => v.2.getD 1 false == j) (fun v _ => v.1.headD 0)
  (ex2msg w) (fun r _ j => share w r j) (fun r c j hc ho => by
    match c, hc with
    | [x, a, b], _ => simp [fed, ex2msg] at ho ⊢; rw [ho])

theorem ex2_pwi (w w' : M) :
    PWI (fun _ => True) 3 (fun _ => 1 / (Fintype.card (M × (Fin 3 → M)) : ℝ)) (ex2 w).msg
      (fun _ => 1 / (Fintype.card (M × (Fin 3 → M)) : ℝ)) (ex2 w').msg := by
  refine shift_pwi (fun _ => True) (ex2msg w) (ex2msg w') ?_
  rintro ⟨ms, c⟩ hc -
  match c, hc with
  | [x, a, b], _ =>
    exact (share_sum w a fun m => if [m, 0, 0] = ms then 1 / (Fintype.card M : ℝ) else 0).trans
      (share_sum w' a fun m => if [m, 0, 0] = ms then 1 / (Fintype.card M : ℝ) else 0).symm
end examples

section restart
variable {Msg C J M V K K0 Z Ω Ω' Pf : Type*} [Fintype K0] [Fintype J]
  [DecidableEq J] [AddCommGroup M] [Fintype M] [DecidableEq Msg] [DecidableEq C]
  [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V] [Nonempty K]
  [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] {n R : ℕ} {lvl : J → ℕ}
  {opened : View Msg C → J → Bool} {ans : View Msg C → J → M}

/-- proof string of the first attempt that is Good and within the caps (enc = none when a cap
fails), else bot; enc may record the attempt number -/
def firstGood (enc : Fin R → K → (J → Z) → View Msg C → (J → Option V) → Option Pf)
    (k : Fin R → K) (d : Fin R × J → Z) (v : Fin R → Option (View Msg C))
    (t : Fin R × J → Option V) : Option Pf :=
  (List.finRange R).findSome? fun i =>
    (v i).bind fun x => enc i (k i) (fun j => d (i, j)) x (fun j => t (i, j))

/-- statistical distance of the output of Prove with restarts -/
theorem compile_restart_output (T : K0 → V → M) (key : J → K → K0) (h : Fin R → J → M × V → Z)
    {S : Fin R → K → (J → Z) → List Msg → C}
    (I : IOP n lvl opened ans Ω) (I0 : IOP n lvl opened ans Ω') (hS : ∀ i, Causal lvl (S i))
    (hl) (Good : View Msg C → Prop) [DecidablePred Good] (hkey)
    (pwi : PWI Good n (fun _ => 1 / (Fintype.card Ω : ℝ)) I.msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) I0.msg)
    (ε : ℝ) (hε : ∀ i j, avgChi2 T (h i j) ≤ ε)
    (enc : Fin R → K → (J → Z) → View Msg C → (J → Option V) → Option Pf)
    (A : Option Pf → Bool) :
    let φ := fun k d v t => if A (firstGood enc k d v t) then (1 : ℝ) else 0
    |(I.attempts T key h hS hl Good hkey).real φ - (I0.attempts T key h hS hl Good hkey).ideal φ|
        ≤ Real.sqrt (R * Fintype.card J * ε / 2) ∧
    |(I.attempts T key h hS hl Good hkey).real φ - (I0.attempts T key h hS hl Good hkey).real φ|
        ≤ 2 * Real.sqrt (R * Fintype.card J * ε / 2) := by
  intro φ
  have := compilation_theorem T key h I I0 hS hl Good hkey pwi ε hε φ
    (fun _ _ _ _ => by simp only [φ]; split_ifs <;> simp)
    (fun _ _ _ _ => by simp only [φ]; split_ifs <;> simp)
  rwa [Fintype.card_fin] at this
end restart

section hvzk
variable {Msg C Ω Ω' : Type*} [DecidableEq Msg] [DecidableEq C] [Fintype C] [Inhabited C]
  [Fintype Ω] [Fintype Ω'] {n : ℕ}

/-- honest verifier with coins γ: the i-th challenge is γ i -/
def honest (γ : Fin n → C) (ms : List Msg) : C :=
  if h : ms.length - 1 < n then γ ⟨ms.length - 1, h⟩ else default

/-- mass of view v against the honest verifier with uniform coins -/
noncomputable def pHonest (n : ℕ) (μ : Ω → ℝ) (P : Ω → List C → Msg) (v : View Msg C) : ℝ :=
  (∑ γ : Fin n → C, pRun μ P (honest γ) n v) / Fintype.card (Fin n → C)

theorem chal_honest (g : ℕ → C) (ms : List Msg) (h : ms.length ≤ n) :
    chal (honest (fun i : Fin n => g (i + 1))) ms = chal (fun l => g l.length) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have h' : ms.length < n := by simpa using h
    simp [chal, honest, h', ih h'.le]

/-- perfect HVZK (one simulated law for both witnesses) gives PWI with Good = true -/
theorem hvzk_pwi (μ : Ω → ℝ) (P : Ω → List C → Msg) (μ' : Ω' → ℝ) (P' : Ω' → List C → Msg)
    (sim : View Msg C → ℝ) (h : ∀ v, pHonest n μ P v = sim v) (h' : ∀ v, pHonest n μ' P' v = sim v) :
    PWI (fun _ => True) n μ P μ' P' := by
  intro v hn _
  by_cases hl : v.1.length = v.2.length
  · have e := (h v).trans (h' v).symm
    have c := cardV_pos (V := Fin n → C)
    unfold pHonest at e
    rw [div_left_inj' c.ne'] at e
    simp only [pRun_eq, ← sum_filter, sum_const, nsmul_eq_mul] at e
    refine mul_left_cancel₀ ?_ e
    obtain ⟨g, hg⟩ := exists_nonadaptive (Msg := Msg) v.2
    rw [Nat.cast_ne_zero]
    refine card_ne_zero.mpr ⟨fun i => g (i + 1), mem_filter.mpr ⟨mem_univ _, hn, ?_⟩⟩
    rw [chal_honest g _ (by omega), hg _ hl]
  · have : ∀ Q : List C → Msg, fed Q v.2 ≠ v.1 := fun Q e => hl (by rw [← e, fed_length])
    simp [pFed, this]
end hvzk
end HashProofs.CompileCore
#print axioms HashProofs.CompileCore.shiftIOP
#print axioms HashProofs.CompileCore.shift_pwi
#print axioms HashProofs.CompileCore.compile_closed_example
#print axioms HashProofs.CompileCore.ex2_pwi
#print axioms HashProofs.CompileCore.compile_restart_output
#print axioms HashProofs.CompileCore.hvzk_pwi

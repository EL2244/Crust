import CosetLeafHiding.ManyProofs
/-! The compilation theorem when later challenges also absorb the opened salts (one sealed oracle, sent before
any challenge).  Attempts and requests are sequential calls. -/
set_option linter.unusedSectionVars false
namespace HashProofs.CompileCore
open Finset HashProofs.AdaptiveIndist
variable {Msg C J M V K K0 Z Ω Ω' : Type*} [Fintype K0] [Fintype J]
  [DecidableEq J] [AddCommGroup M] [Fintype M] [DecidableEq M] [DecidableEq Msg] [DecidableEq C]
  [Fintype V] [Fintype K] [Fintype Z] [DecidableEq Z] [DecidableEq V] [Nonempty V] [Nonempty K]
  [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω']

theorem table_marg (a : J × M → V → ℝ) (ha : ∀ p, ∑ v, a p v = 1) (m : J → M) (G : (J → V) → ℝ) :
    ∑ s : J → V, (∏ j, a (j, m j) (s j)) * G s
      = ∑ σ : J × M → V, (∏ p, a p (σ p)) * G (fun j => σ (j, m j)) := by
  have e : ∀ s : J → V, ∏ j, a (j, m j) (s j) = ∏ p : J × M, ∑ v, a p v *
      (if p.2 = m p.1 then (if v = s p.1 then 1 else 0) else 1) := by
    intro s
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    rw [prod_eq_single (m j)]
    · simp
    · intro b _ hb; simp [hb, ha]
    · simp
  simp only [e, Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (fun j => σ (j, m j))]
  · congr 1
    refine prod_congr rfl ?_
    rintro ⟨j, b⟩ -
    by_cases hb : b = m j <;> simp [hb]
  · intro s _ hs
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
    rw [prod_eq_zero (mem_univ (j, m j)), zero_mul]
    simp [Ne.symm hj]
  · simp

/-- IOP with one sealed oracle; op/an read opened positions and leaves off the messages so far -/
structure IOP1 (C : Type*) (op : List Msg → J → Bool) (an : List Msg → J → M) (Ω : Type*)
    [Fintype Ω] where
  msg : Ω → List C → Msg
  leaf : Ω → J → M
  leaf_uniform : ∀ j (g : M → ℝ), (∑ r, g (leaf r j)) / Fintype.card Ω = (∑ m, g m) / Fintype.card M
  hans : ∀ r (c : List C) j, op (fed (msg r) c) j → an (fed (msg r) c) j = leaf r j

abbrev Out1 (Msg C J V K Z : Type*) := K × (J → Z) × Option (View Msg C × (J → Option V))

variable {op : List Msg → J → Bool} {an : List Msg → J → M}
  (T : K0 → V → M) (key : J → K → K0) (h : J → M × V → Z)
  (S : K → (J → Z) → List Msg → (J → Option V) → C) (n : ℕ)
  (Good : View Msg C → Prop) [DecidablePred Good]

/-- output when the salts shown after messages ms are t ms -/
def outOf (P : List C → Msg) (k : K) (d : J → Z) (t : List Msg → J → Option V) :
    Out1 Msg C J V K Z :=
  (k, d, if Good (run P (fun ms => S k d ms (t ms)) n)
    then some (run P (fun ms => S k d ms (t ms)) n, t (run P (fun ms => S k d ms (t ms)) n).1)
    else none)

theorem outOf_congr (P : List C → Msg) (k : K) (d : J → Z) (t t' : List Msg → J → Option V)
    (H : ∀ c, t (fed P c) = t' (fed P c)) : outOf S n Good P k d t = outOf S n Good P k d t' := by
  have f : ∀ S' m, fed P (run P S' m).2 = (run P S' m).1 :=
    fun S' m => ((run_eq_iff P S' m _).mp rfl).2
  have e : ∀ m, run P (fun ms => S k d ms (t ms)) m = run P (fun ms => S k d ms (t' ms)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have := H (S k d [] (t []) :: (run P (fun ms => S k d ms (t' ms)) m).2)
      simp only [fed, f] at this
      simp only [run, ih, this]
  unfold outOf
  rw [e, ← f, H]

noncomputable def IOP1.real (I : IOP1 C op an Ω) (ψ : Out1 Msg C J V K Z → ℝ) : ℝ :=
  (∑ k, ∑ r, ∑ s : J → V, ψ (outOf S n Good (I.msg r) k
      (fun j => h j (I.leaf r j + T (key j k) (s j), s j)) (fun ms => mask (op ms) s)))
    / (Fintype.card K * Fintype.card Ω * Fintype.card (J → V))

/-- ideal run: digests from h(U), a table σ of salts for every possible leaf value; the leaves
themselves are not used -/
noncomputable def IOP1.ideal (I : IOP1 C op an Ω) (ψ : Out1 Msg C J V K Z → ℝ) : ℝ :=
  (∑ k, ∑ d : J → Z, (∏ j, P0 (h j) (d j)) * ∑ σ : J × M → V,
      (∏ p : J × M, cond T (h p.1) (key p.1 k) p.2 (d p.1) (σ p)) *
        ((∑ r, ψ (outOf S n Good (I.msg r) k d (fun ms => mask (op ms) (fun j => σ (j, an ms j)))))
          / Fintype.card Ω)) / Fintype.card K

def IOP1.full (I : IOP1 C op an Ω)
    (hkey : ∀ j (g : K0 → ℝ), (∑ k, g (key j k)) / Fintype.card K = (∑ t, g t) / Fintype.card K0) :
    Prover T key h (fun (_ : Ω) _ => true) I.leaf Ω where
  f _ r _ := I.leaf r
  D k r s j := h j (I.leaf r j + T (key j k) (s j), s j)
  view _ r _ := r
  hD _ _ _ _ := funext_iff
  hU j g := by
    have e1 := fun t m => avg_pi j (g t m)
    have e2 := fun t => I.leaf_uniform j (fun m => (∑ v, g t m v) / Fintype.card V)
    have e3 := hkey j (fun t => (∑ m, (∑ v, g t m v) / Fintype.card V) / Fintype.card M)
    conv at e3 => lhs; simp only [← e2]
    conv at e3 => lhs; simp only [← e1]
    simp only [← sum_div] at e3
    calc _ = _ := by rw [mul_comm, mul_comm (Fintype.card K : ℝ), ← div_div, ← div_div]
      _ = _ := e3
      _ = _ := by ring
  hans _ _ _ _ _ := rfl

theorem IOP1.real_isEx (I : IOP1 C op an Ω) : IsEx (I.real T key h S n Good) := by
  have := isEx_avg _ fun k => isEx_avg _ fun r => isEx_avg _ fun s : J → V =>
    isEx_pt (outOf S n Good (I.msg r) k
      (fun j => h j (I.leaf r j + T (key j k) (s j), s j)) (fun ms => mask (op ms) s))
  convert this using 2
  simp only [IOP1.real, ← sum_div]; ring

theorem IOP1.ideal_isEx (I : IOP1 C op an Ω) : IsEx (I.ideal T key h S n Good) :=
  isEx_avg _ fun k => isEx_sum (fun d : J → Z => ∏ j, P0 (h j) (d j))
    (fun _ => prod_nonneg fun _ _ => P0_nonneg _ _) (by rw [← Fintype.prod_sum]; simp [sum_P0]) _
    fun d => isEx_sum
      (fun σ : J × M → V => ∏ p : J × M, cond T (h p.1) (key p.1 k) p.2 (d p.1) (σ p))
      (fun _ => prod_nonneg fun _ _ => cond_nonneg _ _ _ _ _ _)
      (sum_prod_one (fun (p : J × M) v => cond T (h p.1) (key p.1 k) p.2 (d p.1) v)
        (fun _ => sum_cond _ _ _ _ _)) _
      fun σ => isEx_avg _ fun r => isEx_pt
        (outOf S n Good (I.msg r) k d (fun ms => mask (op ms) (fun j => σ (j, an ms j))))

theorem IOP1.dv (I : IOP1 C op an Ω)
    (hkey : ∀ j (g : K0 → ℝ), (∑ k, g (key j k)) / Fintype.card K = (∑ t, g t) / Fintype.card K0) :
    DV (∑ j, avgChi2 T (h j)) (I.real T key h S n Good) (I.ideal T key h S n Good) := by
  intro ψ
  have a := (I.full T key h hkey).real_ideal_dv
    (fun k d r t => ψ (outOf S n Good (I.msg r) k d (fun ms j => if op ms j then t j else none)))
  refine le_trans (le_trans (le_of_eq rfl) a) (le_of_eq ?_)
  congr 2
  unfold Prover.ideal IOP1.ideal
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
  congr 1
  simp only [mul_div_assoc', ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  refine Eq.trans (table_marg (fun (p : J × M) v => cond T (h p.1) (key p.1 k) p.2 (d p.1) v)
    (fun _ => sum_cond _ _ _ _ _) (I.leaf r)
    (fun s => Real.exp (ψ (outOf S n Good (I.msg r) k d (fun ms => mask (op ms) s))))) ?_
  refine sum_congr rfl fun σ _ => ?_
  rw [outOf_congr S n Good (I.msg r) k d _ (fun ms => mask (op ms) (fun j => σ (j, an ms j)))]
  intro c; funext j
  unfold mask
  split_ifs with hj
  · simp only [I.hans r c j hj]
  · rfl

theorem IOP1.ideal_eq (I : IOP1 C op an Ω) (I0 : IOP1 C op an Ω')
    (pwi : PWI Good n (fun _ => 1 / (Fintype.card Ω : ℝ)) I.msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) I0.msg) :
    I.ideal T key h S n Good = I0.ideal T key h S n Good := by
  funext ψ
  unfold IOP1.ideal
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  have c1 := cardV_pos (V := Ω)
  have c2 := cardV_pos (V := Ω')
  have := adaptive_wi_abort pwi (by simp [c1.ne', c2.ne'])
    (fun ms => S k d ms (mask (op ms) (fun j => σ (j, an ms j))))
    (fun v => ψ (k, d, some (v, mask (op v.1) (fun j => σ (j, an v.1 j))))) (ψ (k, d, none))
  simp only [← mul_sum] at this
  simp only [outOf, apply_ite (fun x => ψ (k, d, x))]
  rw [div_eq_inv_mul, div_eq_inv_mul, ← one_div, ← one_div]
  exact this

/-- m sequential attempts (restarts and new requests alike); everything about attempt
number i may depend on all earlier outputs; challenges may read opened salts. -/
theorem compilation_salt (h : List (Out1 Msg C J V K Z) → J → M × V → Z)
    (S : List (Out1 Msg C J V K Z) → K → (J → Z) → List Msg → (J → Option V) → C)
    (n : List (Out1 Msg C J V K Z) → ℕ)
    (Good : List (Out1 Msg C J V K Z) → View Msg C → Prop) [∀ l, DecidablePred (Good l)]
    (I : List (Out1 Msg C J V K Z) → IOP1 C op an Ω)
    (I0 : List (Out1 Msg C J V K Z) → IOP1 C op an Ω')
    (hkey : ∀ j (g : K0 → ℝ), (∑ k, g (key j k)) / Fintype.card K = (∑ t, g t) / Fintype.card K0)
    (pwi : ∀ l, PWI (Good l) (n l) (fun _ => 1 / (Fintype.card Ω : ℝ)) (I l).msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) (I0 l).msg)
    (ε : ℝ) (hε : ∀ l j, avgChi2 T (h l j) ≤ ε) (m : ℕ)
    (φ : List (Out1 Msg C J V K Z) → ℝ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    |seq (fun l => (I l).real T key (h l) (S l) (n l) (Good l)) m [] φ
      - seq (fun l => (I0 l).ideal T key (h l) (S l) (n l) (Good l)) m [] φ|
      ≤ Real.sqrt (m * (Fintype.card J * ε) / 2) := by
  refine DV.pinsker (seq_isEx _ (fun l => IOP1.real_isEx _ _ _ _ _ _ _) m [])
    (seq_isEx _ (fun l => IOP1.ideal_isEx _ _ _ _ _ _ _) m [])
    (seq_DV _ _ (fun l => IOP1.real_isEx _ _ _ _ _ _ _) (fun l => IOP1.ideal_isEx _ _ _ _ _ _ _)
      _ ?_ m []) φ h0 h1
  intro l ψ
  have a := (I l).dv T key (h l) (S l) (n l) (Good l) hkey ψ
  rw [(I l).ideal_eq T key (h l) (S l) (n l) (Good l) (I0 l) (pwi l)] at a
  refine le_trans a (add_le_add_left ?_ _)
  exact le_trans (sum_le_sum fun j _ => hε l j) (by simp)

/-- a fresh public nonce ν (h, S may depend on it): DV bounds average with no loss -/
theorem DV.nonce {N O : Type*} [Fintype N] [Nonempty N] {δ : ℝ} (P Q : N → (O → ℝ) → ℝ)
    (hQ : ∀ ν, IsEx (Q ν)) (H : ∀ ν, DV δ (P ν) (Q ν)) :
    DV δ (fun ψ : N × O → ℝ => (∑ ν, P ν (fun o => ψ (ν, o))) / Fintype.card N)
      (fun ψ => (∑ ν, Q ν (fun o => ψ (ν, o))) / Fintype.card N) := by
  intro ψ
  have c := cardV_pos (V := N)
  have pos : ∀ ν, 0 < Q ν (fun o => Real.exp (ψ (ν, o))) :=
    fun ν => (hQ ν).pos _ fun _ => Real.exp_pos _
  have j := jensen_exp (fun _ : N => (Fintype.card N : ℝ)⁻¹)
    (fun ν => Real.log (Q ν (fun o => Real.exp (ψ (ν, o))))) (fun _ => by positivity)
    (by simp [c.ne'])
  simp only [fun ν => Real.exp_log (pos ν), ← div_eq_inv_mul, ← sum_div] at j
  have l := Real.log_le_log (Real.exp_pos _) j
  rw [Real.log_exp] at l
  have s := sum_le_sum (s := univ) fun ν _ => H ν (fun o => ψ (ν, o))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at s
  have := div_le_div_of_nonneg_right s c.le
  rw [add_div, mul_div_cancel_left₀ _ c.ne'] at this
  exact le_trans this (by linarith)

/-- draw a uniform nonce, show it, and run P on it -/
noncomputable def withNonce {N O : Type*} [Fintype N] (P : N → (O → ℝ) → ℝ) (ψ : N × O → ℝ) : ℝ :=
  (∑ ν, P ν (fun o => ψ (ν, o))) / Fintype.card N

theorem withNonce_isEx {N O : Type*} [Fintype N] [Nonempty N] (P : N → (O → ℝ) → ℝ)
    (hP : ∀ ν, IsEx (P ν)) : IsEx (withNonce P) :=
  isEx_avg (fun ν (ψ : N × O → ℝ) => P ν fun o => ψ (ν, o)) fun ν =>
    ⟨fun _ _ h => (hP ν).mono _ _ fun _ => h _, fun c t a => (hP ν).aff c t fun o => a (ν, o),
      fun _ h => (hP ν).pos _ fun _ => h _⟩

/-- compilation_salt with a fresh public nonce in each attempt, which h and S may read -/
theorem compilation_nonce {N : Type*} [Fintype N] [Nonempty N]
    (h : List (N × Out1 Msg C J V K Z) → N → J → M × V → Z)
    (S : List (N × Out1 Msg C J V K Z) → N → K → (J → Z) → List Msg → (J → Option V) → C)
    (n : List (N × Out1 Msg C J V K Z) → ℕ)
    (Good : List (N × Out1 Msg C J V K Z) → View Msg C → Prop) [∀ l, DecidablePred (Good l)]
    (I : List (N × Out1 Msg C J V K Z) → IOP1 C op an Ω)
    (I0 : List (N × Out1 Msg C J V K Z) → IOP1 C op an Ω')
    (hkey : ∀ j (g : K0 → ℝ), (∑ k, g (key j k)) / Fintype.card K = (∑ t, g t) / Fintype.card K0)
    (pwi : ∀ l, PWI (Good l) (n l) (fun _ => 1 / (Fintype.card Ω : ℝ)) (I l).msg
      (fun _ => 1 / (Fintype.card Ω' : ℝ)) (I0 l).msg)
    (ε : ℝ) (hε : ∀ l ν j, avgChi2 T (h l ν j) ≤ ε) (m : ℕ)
    (φ : List (N × Out1 Msg C J V K Z) → ℝ) (h0 : ∀ l, 0 ≤ φ l) (h1 : ∀ l, φ l ≤ 1) :
    |seq (fun l => withNonce fun ν => (I l).real T key (h l ν) (S l ν) (n l) (Good l)) m [] φ
      - seq (fun l => withNonce fun ν => (I0 l).ideal T key (h l ν) (S l ν) (n l) (Good l)) m [] φ|
      ≤ Real.sqrt (m * (Fintype.card J * ε) / 2) := by
  have a := fun l => withNonce_isEx _ fun ν => (I l).real_isEx T key (h l ν) (S l ν) (n l) (Good l)
  have b := fun l => withNonce_isEx _ fun ν => (I0 l).ideal_isEx T key (h l ν) (S l ν) (n l) (Good l)
  refine DV.pinsker (seq_isEx _ a m []) (seq_isEx _ b m []) (seq_DV _ _ a b _ (fun l => ?_) m []) φ h0 h1
  refine DV.nonce _ _ (fun ν => IOP1.ideal_isEx _ _ _ _ _ _ _) fun ν ψ => ?_
  have a := (I l).dv T key (h l ν) (S l ν) (n l) (Good l) hkey ψ
  rw [(I l).ideal_eq T key (h l ν) (S l ν) (n l) (Good l) (I0 l) (pwi l)] at a
  refine le_trans a (add_le_add_left ?_ _)
  exact le_trans (sum_le_sum fun j _ => hε l ν j) (by simp)
end HashProofs.CompileCore
#print axioms HashProofs.CompileCore.compilation_salt
#print axioms HashProofs.CompileCore.compilation_nonce

import Mathlib
/-! The flip lemma (Theorem 1, Proposition B.1) and the blind refuter (Theorem 2, Proposition C.1). -/
open Finset
namespace PrivateServerProving.Flip
set_option linter.unusedSectionVars false

/-! ## 1. Refuter, deterministic logic -/
section Refuter
variable {B : ℕ} {X W D K S N CT CM Rho : Type*}

/-- The blind fault finder: least violated segment, else segment 0. -/
noncomputable def faultFinder (R : Fin (B+1) → X → W → Prop) (x : X) (w : W) : Fin (B+1) := by
  classical
  exact if h : (univ.filter fun j => ¬ R j x w).Nonempty then (univ.filter fun j => ¬ R j x w).min' h else 0

theorem FF_violated (R : Fin (B+1) → X → W → Prop) (x : X) (w : W) (h : ¬ ∀ j, R j x w) :
    ¬ R (faultFinder R x w) x w := by
  classical
  have hne : (univ.filter fun j => ¬ R j x w).Nonempty := by
    push Not at h; obtain ⟨j, hj⟩ := h; exact ⟨j, by simp [hj]⟩
  have := Finset.min'_mem _ hne
  unfold faultFinder
  rw [dif_pos hne]
  simpa using this

/-- The client's statement Phi with witness (s,k,rho). unpad d k nu is d + PRF_k(nu). -/
def Phi (R : Fin (B+1) → X → W → Prop) (H : S → K → Rho → CM) (Dec : S → CT → Fin (B+1))
    (unpad : D → K → N → W) (cm : CM) (x : X) (nu : N) (d : D) (ct : CT)
    (s : S) (k : K) (rho : Rho) : Prop :=
  cm = H s k rho ∧ R (Dec s ct) x (unpad d k nu)

variable (R : Fin (B+1) → X → W → Prop) (H : S → K → Rho → CM) (Dec : S → CT → Fin (B+1))
  (unpad : D → K → N → W)

/-- True w: Phi holds for EVERY string ct (no property of the encryption is used). -/
theorem refuter_true_every_ct (x : X) (nu : N) (d : D) (s : S) (k : K) (rho : Rho)
    (hw : ∀ j, R j x (unpad d k nu)) (ct : CT) :
    Phi R H Dec unpad (H s k rho) x nu d ct s k rho := ⟨rfl, hw _⟩

/-- False w, honest evaluation: Phi fails. -/
theorem refuter_false_honest (cm : CM) (x : X) (nu : N) (d : D) (s : S) (k : K) (rho : Rho) (ct : CT)
    (hcorr : Dec s ct = faultFinder R x (unpad d k nu)) (hw : ¬ ∀ j, R j x (unpad d k nu)) :
    ¬ Phi R H Dec unpad cm x nu d ct s k rho := by
  rintro ⟨-, h⟩
  rw [hcorr] at h
  exact FF_violated R x _ hw h

/-- Knowledge core. (s,k,rho) is the opening extracted from the well-formedness proof and (s',k',rho') the opening extracted from the second message; ct is the honest evaluation.
Under all-keys correctness, either w := unpad d k nu satisfies R, or the two openings are a
collision of the commitment. -/
theorem refuter_knowledge_core {RK : Type*} (WF : RK → S → K → Prop) (Eval : RK → X → N → D → CT)
    (allKeys : ∀ rk s k x nu d, WF rk s k → Dec s (Eval rk x nu d) = faultFinder R x (unpad d k nu))
    (rk : RK) (cm : CM) (x : X) (nu : N) (d : D) (s s' : S) (k k' : K) (rho rho' : Rho)
    (hwf : WF rk s k ∧ cm = H s k rho)
    (hm2 : Phi R H Dec unpad cm x nu d (Eval rk x nu d) s' k' rho') :
    (∀ j, R j x (unpad d k nu)) ∨ ((s, k) ≠ (s', k') ∧ H s k rho = H s' k' rho') := by
  by_cases he : (s, k) = (s', k')
  · left
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    by_contra hw
    exact refuter_false_honest R H Dec unpad cm x nu d s k rho' _ (allKeys rk s k x nu d hwf.1) hw hm2
  · exact Or.inr ⟨he, hwf.2.symm.trans hm2.1⟩

end Refuter

/-! ## 2. The flip lemma -/

/-- A refuter for R. Every false witness is refuted, whatever the verifier's randomness. -/
structure Refuter (X W Rho Qy Ans : Type) where
  R : X → W → Prop
  chi : Rho → X → W → Qy
  P : X → W → Qy → Ans
  V : X → W → Rho → Ans → Prop
  complete : ∀ x w ρ, ¬ R x w → V x w ρ (P x w (chi ρ x w))

section FlipGame
open Classical
variable {X W Rho Qy Ans : Type} [Fintype Rho] [Nonempty Rho] (T : Refuter X W Rho Qy Ans)

/-- For a true witness, a prover that sees only the query is accepted with probability at most σ. -/
def Refuter.Sound (σ : ℝ) : Prop :=
  ∀ x w, T.R x w → ∀ A : Qy → Ans,
    (#{ρ | T.V x w ρ (A (T.chi ρ x w))} : ℝ) ≤ σ * Fintype.card Rho

/-- Theorem 1(1). If cs is the evaluation, every witness (s, ξ, w, ρ) of the client's statement has R x w. -/
theorem flip_sound {EK S Xi C CT : Type} (WF : EK → C → S → W × Qy → Xi → Prop) (Dec : S → CT → Ans)
    (Eval : EK → X → C → CT)
    (allKeys : ∀ x evk c s v ξ, WF evk c s v ξ → Dec s (Eval evk x c) = T.P x v.1 v.2)
    (x : X) (evk : EK) (c : C) (s : S) (ξ : Xi) (w : W) (ρ : Rho)
    (hwf : WF evk c s (w, T.chi ρ x w) ξ) (hV : ¬ T.V x w ρ (Dec s (Eval evk x c))) : T.R x w := by
  by_contra h
  rw [allKeys _ _ _ _ _ _ hwf] at hV
  exact hV (T.complete x w ρ h)

/-- Everything in the game but the verifier's randomness: keys, encryption coins, the simulator's coins and
the environment's coins are fixed inside these functions. A view lists, for each past session, the client's
ciphertext and its reply, with none for an abort. The number given to Enc and sim is the session's. -/
structure Env (X W Qy Ans C CT M : Type) where
  Enc : ℕ → W × Qy → C
  Dec : CT → Ans
  sim : ℕ → X → C → CT → M
  input : List (C × Option M) → X × W
  server : List (C × Option M) → C → CT
  out : List (C × Option M) → Prop

variable {C CT M : Type} (E : Env X W Qy Ans C CT M)

/-- One session. With real = true the client aborts when the refutation is accepted (game 1 of the proof,
zero knowledge being ideal). With real = false it always sends the simulated proof (game 2). -/
noncomputable def session (real : Bool) (v : List (C × Option M)) (ρ : Rho) : List (C × Option M) :=
  let x := (E.input v).1
  let w := (E.input v).2
  let c := E.Enc v.length (w, T.chi ρ x w)
  let cs := E.server v c
  (c, if real ∧ T.V x w ρ (E.Dec cs) then none else some (E.sim v.length x c cs)) :: v

/-- Probability that the environment outputs 1 after n more sessions, each with a fresh uniform ρ. -/
noncomputable def fresh (real : Bool) : ℕ → List (C × Option M) → ℝ
  | 0, v => if E.out v then 1 else 0
  | n + 1, v => (∑ ρ, fresh real n (session T E real v ρ)) / Fintype.card Rho

/-- The same with one uniform ρ for all sessions. -/
noncomputable def reused (real : Bool) (n : ℕ) : ℝ :=
  (∑ ρ, if E.out ((fun v => session T E real v ρ)^[n] []) then 1 else 0) / Fintype.card Rho

/-- Theorem 1(2). In a true session the client aborts with probability at most σ, against any server,
also one that holds the key. -/
theorem flip_true {σ : ℝ} (hs : T.Sound σ) (v : List (C × Option M)) (h : T.R (E.input v).1 (E.input v).2) :
    (#{ρ | session T E true v ρ ≠ session T E false v ρ} : ℝ) ≤ σ * Fintype.card Rho := by
  refine le_trans ?_ (hs _ _ h fun q => E.Dec (E.server v (E.Enc v.length ((E.input v).2, q))))
  refine Nat.cast_le.2 (card_le_card fun ρ hρ => ?_)
  simp only [mem_filter, mem_univ, true_and] at hρ ⊢
  by_contra hV
  exact hρ (by simp [session, hV])

theorem fresh01 (real : Bool) : ∀ n v, 0 ≤ fresh T E real n v ∧ fresh T E real n v ≤ 1
  | 0, v => by unfold fresh; split_ifs <;> simp
  | n + 1, v => by
    have c : (0 : ℝ) < Fintype.card Rho := by exact_mod_cast Fintype.card_pos
    unfold fresh
    refine ⟨div_nonneg (sum_nonneg fun ρ _ => (fresh01 real n _).1) c.le, ?_⟩
    rw [div_le_one c]
    simpa using sum_le_card_nsmul univ _ (1 : ℝ) fun ρ _ => (fresh01 real n (session T E real v ρ)).2

/-- Theorem 1(3), games 1 and 2. One key, a fresh ρ in each of Q true sessions, inputs and replies chosen
adaptively: the aborts can be removed at cost Qσ. -/
theorem flip_fresh {σ : ℝ} (hs : T.Sound σ) (h : ∀ v, T.R (E.input v).1 (E.input v).2) :
    ∀ (Q : ℕ) v, |fresh T E true Q v - fresh T E false Q v| ≤ Q * σ
  | 0, v => by simp [fresh]
  | Q + 1, v => by
    have c : (0 : ℝ) < Fintype.card Rho := by exact_mod_cast Fintype.card_pos
    have s0 : 0 ≤ σ := by
      have := le_trans (Nat.cast_nonneg _) (flip_true T E hs v (h v))
      exact nonneg_of_mul_nonneg_left this c
    have pt : ∀ ρ, |fresh T E true Q (session T E true v ρ) - fresh T E false Q (session T E false v ρ)|
        ≤ Q * σ + if session T E true v ρ ≠ session T E false v ρ then 1 else 0 := fun ρ => by
      split_ifs with e
      · have a := fresh01 T E true Q (session T E true v ρ)
        have b := fresh01 T E false Q (session T E false v ρ)
        have : 0 ≤ Q * σ := by positivity
        rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
      · rw [not_not.1 e, add_zero]; exact flip_fresh hs h Q _
    unfold fresh
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos c, div_le_iff₀ c]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun ρ _ => pt ρ).trans ?_)
    rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
    have := flip_true T E hs v (h v)
    push_cast; linarith

/-- Theorem 1(3), last sentence. If no true witness is ever refuted, ρ may be reused at no cost. -/
theorem flip_reused_zero (hs : ∀ x w ρ η, T.R x w → ¬ T.V x w ρ η)
    (h : ∀ v, T.R (E.input v).1 (E.input v).2) (Q : ℕ) : reused T E true Q = reused T E false Q := by
  have : ∀ ρ, (fun v => session T E true v ρ) = fun v => session T E false v ρ := fun ρ =>
    funext fun v => by simp [session, hs _ _ _ _ (h v)]
  simp only [reused, this]
end FlipGame

/-- The fault finder as a refuter. It has no randomness. -/
noncomputable def faultRefuter {B : ℕ} {X W : Type} (R : Fin (B+1) → X → W → Prop) :
    Refuter X W Unit Unit (Fin (B+1)) where
  R x w := ∀ j, R j x w
  chi _ _ _ := ()
  P x w _ := faultFinder R x w
  V x w _ j := ¬ R j x w
  complete x w _ h := FF_violated R x w h

theorem faultRefuter_sound {B : ℕ} {X W : Type} (R : Fin (B+1) → X → W → Prop) :
    (faultRefuter R).Sound 0 := fun x w h A => by
  have : ∀ ρ, ¬ (faultRefuter R).V x w ρ (A ((faultRefuter R).chi ρ x w)) := fun _ hV => hV (h _)
  simp [this]

/-! ## 3. The line refuter of Proposition B.1 -/
section Line
open Classical Polynomial
variable {F ι : Type} [Field F] [Fintype F] [Fintype ι]

/-- The restriction of φ to the line w + X χ. -/
noncomputable def restrict (φ : MvPolynomial ι F) (w χ : ι → F) : F[X] :=
  MvPolynomial.aeval (fun i => C (χ i) * X + C (w i)) φ

theorem restrict_eval (φ : MvPolynomial ι F) (w χ : ι → F) (t : F) :
    (restrict φ w χ).eval t = MvPolynomial.eval (w + t • χ) φ := by
  unfold restrict
  induction φ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval_mul, hp]
    simp; left; ring

theorem restrict_deg (φ : MvPolynomial ι F) {d : ℕ} (hd : φ.totalDegree ≤ d) (w χ : ι → F) :
    (restrict φ w χ).natDegree ≤ d := by
  simpa [restrict] using MvPolynomial.aeval_natDegree_le φ hd _ (fun i => natDegree_linear_le (a := χ i) (b := w i))

theorem on_line (w r : ι → F) (α : Fˣ) : w + (α : F) • ((α⁻¹ : Fˣ) : F) • (r - w) = r := by
  rw [smul_smul]; simp

noncomputable def lineRefuter (φ : MvPolynomial ι F) (d : ℕ) (hd : φ.totalDegree ≤ d) :
    Refuter Unit (ι → F) ((ι → F) × Fˣ) (ι → F) F[X] where
  R _ w := MvPolynomial.eval w φ = 1
  chi ρ _ w := ((ρ.2⁻¹ : Fˣ) : F) • (ρ.1 - w)
  P _ w χ := restrict φ w χ
  V _ _ ρ η := η.natDegree ≤ d ∧ η.eval (ρ.2 : F) = MvPolynomial.eval ρ.1 φ ∧ η.eval 0 ≠ 1
  complete _ w ρ h := ⟨restrict_deg φ hd _ _, by rw [restrict_eval, on_line], by
    rw [restrict_eval]; simpa using h⟩

variable (φ : MvPolynomial ι F) (d : ℕ) (hd : φ.totalDegree ≤ d)

/-- The line refuter has σ = d / (|F| - 1). -/
theorem lineRefuter_sound : (lineRefuter φ d hd).Sound (d / (Fintype.card F - 1)) := by
  intro x w hw A
  let bad : (ι → F) → Finset Fˣ := fun χ =>
    {α | (A χ).natDegree ≤ d ∧ (A χ).eval (α : F) = (restrict φ w χ).eval (α : F) ∧ (A χ).eval 0 ≠ 1}
  have hb : ∀ χ, #(bad χ) ≤ d := fun χ => by
    rcases (bad χ).eq_empty_or_nonempty with e | ⟨a, ha⟩
    · simp [e]
    simp only [bad, mem_filter, mem_univ, true_and] at ha
    have ne : A χ - restrict φ w χ ≠ 0 := fun e => ha.2.2 (by
      rw [sub_eq_zero.1 e, restrict_eval]; simpa [lineRefuter] using hw)
    have dg : (A χ - restrict φ w χ).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le ha.1 (restrict_deg φ hd _ _))
    refine le_trans (card_le_card_of_injOn (t := (A χ - restrict φ w χ).roots.toFinset) (fun α => (α : F))
      (fun α hα => ?_) fun _ _ _ _ e => Units.ext e) ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans dg))
    simp only [bad, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hα
    simp [ne, hα.2.1]
  have h1 : #{ρ | (lineRefuter φ d hd).V x w ρ (A ((lineRefuter φ d hd).chi ρ x w))}
      ≤ #(univ.sigma bad) := by
    refine card_le_card_of_injOn (fun ρ => ⟨((ρ.2⁻¹ : Fˣ) : F) • (ρ.1 - w), ρ.2⟩) (fun ρ hρ => ?_) ?_
    · replace hρ := (mem_filter.1 hρ).2
      simp only [lineRefuter] at hρ
      simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, true_and, bad, coe_filter, mem_univ,
        Set.mem_setOf_eq, restrict_eval, on_line]
      exact hρ
    · rintro ⟨r, a⟩ - ⟨r', a'⟩ - e
      obtain ⟨e1, e2⟩ := Sigma.mk.inj e
      obtain rfl : a = a' := eq_of_heq e2
      rw [← on_line w r a, ← on_line w r' a]; simp only at e1; rw [e1]
  have h2 : #(univ.sigma bad) ≤ Fintype.card (ι → F) * d := by
    rw [card_sigma]; simpa using sum_le_card_nsmul univ _ d fun χ _ => hb χ
  have h3 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h4 : (Fintype.card Fˣ : ℝ) = Fintype.card F - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos]; simp
  have h5 : ((#{ρ | (lineRefuter φ d hd).V x w ρ (A ((lineRefuter φ d hd).chi ρ x w))} : ℕ) : ℝ)
      ≤ Fintype.card (ι → F) * d := by exact_mod_cast h1.trans h2
  refine h5.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Nat.cast_mul, h4]
  have : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The answer that the server computes from the plaintexts of two sessions. -/
noncomputable def combine (i : ι) (h : (ι → F) → Bool) (m m' : (ι → F) × (ι → F)) : F[X] :=
  restrict φ m'.1 m'.2 + if h m'.1 then C (m'.2 i - m.2 i) * X + C (m'.1 i - m.1 i) else 0

/-- Proposition B.1. With one ρ for two true witnesses that differ at i, the combined answer is accepted,
so that the client aborts, exactly when h w' holds. -/
theorem reuse_leaks (hd1 : 1 ≤ d) (i : ι) (h : (ι → F) → Bool) (w w' : ι → F) (hw : w i ≠ w' i)
    (h1 : (lineRefuter φ d hd).R () w') (ρ : (ι → F) × Fˣ) :
    (lineRefuter φ d hd).V () w' ρ (combine φ i h (w, (lineRefuter φ d hd).chi ρ () w)
      (w', (lineRefuter φ d hd).chi ρ () w')) ↔ h w' := by
  simp only [lineRefuter] at h1
  simp only [lineRefuter, combine]
  by_cases hh : h w'
  · simp only [hh, if_true, iff_true, eval_add, restrict_eval, on_line]
    refine ⟨(natDegree_add_le _ _).trans (max_le (restrict_deg φ hd _ _) (natDegree_linear_le.trans hd1)), ?_, ?_⟩
    · simp; field_simp; ring
    · simpa [h1, sub_eq_zero] using hw.symm
  · simp [hh, restrict_eval, h1]

/-- The attack as an environment. Its server uses only ciphertexts and Eval, and it outputs 1 on an abort. -/
noncomputable def reuseEnv {C CT M : Type} (Enc : ℕ → (ι → F) × (ι → F) → C) (Dec : CT → F[X])
    (Eval : ((ι → F) × (ι → F) → (ι → F) × (ι → F) → F[X]) → C → C → CT) (sim : ℕ → Unit → C → CT → M)
    (i : ι) (h : (ι → F) → Bool) (w w' : ι → F) : Env Unit (ι → F) (ι → F) F[X] C CT M where
  Enc := Enc
  Dec := Dec
  sim := sim
  input v := ((), if v.length = 0 then w else w')
  server v c := match v with
    | [] => Eval (fun _ m => restrict φ m.1 m.2) c c
    | p :: _ => Eval (combine φ i h) p.1 c
  out v := ∃ p ∈ v, p.2 = none

/-- So the bound of flip_fresh fails for one key and a reused ρ: in two true sessions the attack outputs h w'
with certainty, while it outputs 0 in game 2. Evaluation has to be correct on the attack's two circuits only. -/
theorem reuse_game {C CT M : Type} (Enc : ℕ → (ι → F) × (ι → F) → C) (Dec : CT → F[X])
    (Eval : ((ι → F) × (ι → F) → (ι → F) × (ι → F) → F[X]) → C → C → CT) (sim : ℕ → Unit → C → CT → M)
    (i : ι) (h : (ι → F) → Bool)
    (corr1 : ∀ m, Dec (Eval (fun _ m => restrict φ m.1 m.2) (Enc 0 m) (Enc 0 m)) = restrict φ m.1 m.2)
    (corr2 : ∀ m m', Dec (Eval (combine φ i h) (Enc 0 m) (Enc 1 m')) = combine φ i h m m')
    (hd1 : 1 ≤ d) (w w' : ι → F) (hw : w i ≠ w' i)
    (h0 : (lineRefuter φ d hd).R () w) (h1 : (lineRefuter φ d hd).R () w') :
    reused (lineRefuter φ d hd) (reuseEnv φ Enc Dec Eval sim i h w w') true 2 = (if h w' then 1 else 0) ∧
    reused (lineRefuter φ d hd) (reuseEnv φ Enc Dec Eval sim i h w w') false 2 = 0 := by
  have c : (Fintype.card ((ι → F) × Fˣ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have first : ∀ ρ χ, ¬ (lineRefuter φ d hd).V () w ρ (restrict φ w χ) := fun ρ χ hV =>
    hV.2.2 (by rw [restrict_eval]; simpa [lineRefuter] using h0)
  have second := reuse_leaks φ d hd hd1 i h w w' hw h1
  constructor
  · have : ∀ ρ, (reuseEnv φ Enc Dec Eval sim i h w w').out ((fun v => session (lineRefuter φ d hd)
        (reuseEnv φ Enc Dec Eval sim i h w w') true v ρ)^[2] []) ↔ h w' := fun ρ => by
      simp [session, reuseEnv, corr1, corr2, first, second]
    simp only [reused, this, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · simp [reused, session, reuseEnv]

include hd in
theorem combine_deg (hd1 : 1 ≤ d) (i : ι) (h : (ι → F) → Bool) (m m') : (combine φ i h m m').natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (restrict_deg φ hd _ _) ?_)
  split_ifs
  · exact natDegree_linear_le.trans hd1
  · simp

include hd in
/-- Results of d + 1 field elements meet both premises. Secrecy is not modelled, so messages stand for their
own ciphertexts. -/
theorem reuse_bounded (hd1 : 1 ≤ d) (i : ι) (h : (ι → F) → Bool) :
    ∃ (Dec : (Fin (d + 1) → F) → F[X])
      (Eval : ((ι → F) × (ι → F) → (ι → F) × (ι → F) → F[X]) → (ι → F) × (ι → F) → (ι → F) × (ι → F) →
        Fin (d + 1) → F),
      (∀ m, Dec (Eval (fun _ m => restrict φ m.1 m.2) m m) = restrict φ m.1 m.2) ∧
      ∀ m m', Dec (Eval (combine φ i h) m m') = combine φ i h m m' := by
  have e : ∀ p : F[X], p.natDegree ≤ d → ∑ j : Fin (d + 1), monomial j.val (p.coeff j) = p := fun p hp => by
    rw [Fin.sum_univ_eq_sum_range (fun j => monomial j (p.coeff j)) (d + 1)]
    exact (as_sum_range' p _ (Nat.lt_succ_of_le hp)).symm
  exact ⟨fun c => ∑ j, monomial j.val (c j), fun f c c' j => (f c c').coeff j,
    fun m => e _ (restrict_deg φ hd _ _), fun m m' => e _ (combine_deg φ d hd hd1 i h _ _)⟩

/-- Correctness for every function into F[X] would need infinitely many ciphertexts. -/
theorem all_functions_unbounded {C CT : Type} [Finite CT] (Enc : ℕ → (ι → F) × (ι → F) → C) (Dec : CT → F[X])
    (Eval : ((ι → F) × (ι → F) → (ι → F) × (ι → F) → F[X]) → C → C → CT) :
    ¬ ∀ f a b m m', Dec (Eval f (Enc a m) (Enc b m')) = f m m' := fun corr =>
  not_finite_iff_infinite.2 (inferInstance : Infinite F[X])
    (Finite.of_surjective Dec fun p => ⟨_, corr (fun _ _ => p) 0 0 0 0⟩)

/-- The term in σ is needed: a server that guesses α makes the client abort in one true session with
probability 1 / (|F| - 1). -/
theorem guess_aborts (hd1 : 1 ≤ d) (a : Fˣ) (w : ι → F) (h1 : (lineRefuter φ d hd).R () w)
    (ρ : (ι → F) × Fˣ) :
    (lineRefuter φ d hd).V () w ρ (restrict φ w ((lineRefuter φ d hd).chi ρ () w) + (X - C (a : F)))
      ↔ ρ.2 = a := by
  simp only [lineRefuter] at h1
  have dg : (restrict φ w (((ρ.2⁻¹ : Fˣ) : F) • (ρ.1 - w)) + (X - C (a : F))).natDegree ≤ d :=
    (natDegree_add_le _ _).trans (max_le (restrict_deg φ hd _ _) ((natDegree_X_sub_C _).le.trans hd1))
  simp only [lineRefuter, dg, true_and, eval_add, restrict_eval, on_line]
  simp [h1, sub_eq_zero, Units.ext_iff]

/-- The same in the game of flip_fresh, where it meets the bound for d = 1. -/
theorem guess_game {C' CT M : Type} (E : Env Unit (ι → F) (ι → F) F[X] C' CT M) (hd1 : 1 ≤ d) (a : Fˣ)
    (h1 : (lineRefuter φ d hd).R () (E.input []).2)
    (hS : ∀ m, E.Dec (E.server [] (E.Enc 0 m)) = restrict φ m.1 m.2 + (X - C (a : F)))
    (hO : ∀ v, E.out v ↔ ∃ p ∈ v, p.2 = none) :
    fresh (lineRefuter φ d hd) E true 1 [] - fresh (lineRefuter φ d hd) E false 1 []
      = 1 / (Fintype.card F - 1) := by
  have g := guess_aborts φ d hd hd1 a _ h1
  have h4 : (Fintype.card Fˣ : ℝ) = Fintype.card F - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos]; simp
  have c : (Fintype.card (ι → F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : ∀ ρ, E.out (session (lineRefuter φ d hd) E true [] ρ) ↔ ρ.2 = a := fun ρ => by
    simp [hO, session, hS, g]
  have e0 : ∀ ρ, ¬ E.out (session (lineRefuter φ d hd) E false [] ρ) := fun ρ => by simp [hO, session]
  simp only [fresh, e1, e0, if_false, sum_const_zero, zero_div, sub_zero, Fintype.sum_prod_type, sum_ite_eq',
    mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, h4]
  field_simp
end Line

/-! ## 4. The stateless client of the blind refuter -/
section Mac
open Classical
variable {I N : Type} [Fintype I] [DecidableEq I] [Fintype N] [AddCommGroup N]

/-- f is uniform in I → N. A run reads f on a set rel f that it chooses adaptively, and outputs an input
with a tag. The input is unread and the tag right for at most a 1/|N| fraction of the functions f. -/
theorem mac_guess (rel : (I → N) → Set I) (A : (I → N) → I × N)
    (hview : ∀ f g : I → N, (∀ i ∈ rel f, g i = f i) → rel g = rel f ∧ A g = A f) :
    #{f : I → N | (A f).1 ∉ rel f ∧ f (A f).1 = (A f).2} * Fintype.card N ≤ Fintype.card (I → N) := by
  let sh : (I → N) × N → (I → N) := fun p i => if i ∈ rel p.1 then p.1 i else p.1 i + p.2
  have hA : ∀ p, rel (sh p) = rel p.1 ∧ A (sh p) = A p.1 := fun p => hview _ _ fun i hi => by simp [sh, hi]
  rw [← card_univ (α := N), ← card_product, ← card_univ]
  refine card_le_card_of_injOn sh (fun _ _ => by simp) ?_
  rintro ⟨f, a⟩ hf ⟨g, b⟩ hg h
  simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf hg
  have e : A f = A g := by rw [← (hA (f, a)).2, h, (hA (g, b)).2]
  have er : rel f = rel g := by rw [← (hA (f, a)).1, h, (hA (g, b)).1]
  have h1 := congrFun h (A f).1
  have hg2 := hg.1.2
  rw [← e] at hg2
  simp only [sh, ← er, hf.1.1, if_false, hf.1.2, hg2] at h1
  obtain rfl : a = b := add_left_cancel h1
  have : f = g := by
    funext i
    have := congrFun h i
    by_cases hi : i ∈ rel f
    · simpa [sh, ← er, hi] using this
    · simpa [sh, ← er, hi] using this
  rw [this]
end Mac

section Echo
open Classical
variable {B : ℕ} {X W D N CT M : Type}

/-- A request: a first step (x, w), or an echo (x, ν, d) with a ciphertext. -/
abbrev Req (X W D N CT : Type) := (X × W) ⊕ ((X × N × D) × CT)
/-- A reply: the first message or a refusal, or the proof or an abort. -/
abbrev Rep (X D N M : Type) := Option (X × N × D) ⊕ Option M

/-- The client's secrets K and s are fixed inside pad, unpad and Dec. -/
structure Client (B : ℕ) (X W D N CT M : Type) where
  R : Fin (B+1) → X → W → Prop
  pad : W → N → D
  unpad : D → N → W
  Dec : CT → Fin (B+1)
  sim : X × N × D → CT → M
  unpad_pad : ∀ w ν, unpad (pad w ν) ν = w
  pad_unpad : ∀ d ν, pad (unpad d ν) ν = d

/-- The page's client: the pad is added to the witness. -/
def Client.ofPad [AddCommGroup W] (R : Fin (B+1) → X → W → Prop) (G : N → W) (Dec : CT → Fin (B+1))
    (sim : X × N × W → CT → M) : Client B X W W N CT M :=
  ⟨R, fun w ν => w + G ν, fun d ν => d - G ν, Dec, sim, by simp, by simp⟩

variable (K : Client B X W D N CT M)

/-- The stateless client, with f for the MAC and ideal zero knowledge. The protocol has check = echo = true. -/
noncomputable def Client.real (check echo : Bool) (f : X × W → N) : Req X W D N CT → Rep X D N M
  | .inl p => .inl (if check ∧ ¬ ∀ j, K.R j p.1 p.2 then none else some (p.1, f p, K.pad p.2 (f p)))
  | .inr (t, ct) => .inr (if echo ∧ t.2.1 ≠ f (t.1, K.unpad t.2.2 t.2.1) then none
      else if K.R (K.Dec ct) t.1 (K.unpad t.2.2 t.2.1) then some (K.sim t ct) else none)

/-- Game 2: an echo is answered exactly when it is logged. Nothing is decrypted or unpadded. -/
noncomputable def Client.logged (f : X × W → N) (v : List (Rep X D N M)) : Req X W D N CT → Rep X D N M
  | .inl p => K.real true true f (.inl p)
  | .inr (t, ct) => .inr (if .inl (some t) ∈ v then some (K.sim t ct) else none)

/-- Replies to n requests, each chosen by Z after all earlier replies. -/
def hist {Q A : Type} (Z : List A → Q) (reply : List A → Q → A) : ℕ → List A
  | 0 => []
  | n + 1 => reply (hist Z reply n) (Z (hist Z reply n)) :: hist Z reply n

/-- The pairs (x, w) whose first step has been answered. -/
def Client.released (v : List (Rep X D N M)) : Set (X × W) :=
  {p | ∃ ν d, .inl (some (p.1, ν, d)) ∈ v ∧ K.unpad d ν = p.2}

variable (Z : List (Rep X D N M) → Req X W D N CT)

theorem logged_inv (f : X × W → N) : ∀ n t, .inl (some t) ∈ hist Z (K.logged f) n →
    t.2.1 = f (t.1, K.unpad t.2.2 t.2.1) ∧ ∀ j, K.R j t.1 (K.unpad t.2.2 t.2.1)
  | 0, t, h => by simp [hist] at h
  | n + 1, t, h => by
    rcases List.mem_cons.1 h with e | e
    · rcases hz : Z (hist Z (K.logged f) n) with p | ⟨t', ct⟩
      · rw [hz] at e
        by_cases hR : ∀ j, K.R j p.1 p.2
        · obtain rfl : t = (p.1, f p, K.pad p.2 (f p)) := by simpa [Client.logged, Client.real, hR] using e
          simp [K.unpad_pad, hR]
        · simp [Client.logged, Client.real, hR] at e
      · rw [hz] at e; simp [Client.logged] at e
    · exact logged_inv f n t e

theorem logged_local (f g : X × W → N) : ∀ n, (∀ p ∈ K.released (hist Z (K.logged f) n), g p = f p) →
    hist Z (K.logged g) n = hist Z (K.logged f) n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := logged_local f g n fun p ⟨ν, d, h1, h2⟩ => h p ⟨ν, d, List.mem_cons_of_mem _ h1, h2⟩
    simp only [hist, ih] at h ⊢
    congr 1
    rcases hz : Z (hist Z (K.logged f) n) with p | ⟨t', ct⟩
    · rw [hz] at h
      by_cases hR : ∀ j, K.R j p.1 p.2
      · have := h p ⟨f p, K.pad p.2 (f p), by simp [Client.logged, Client.real, hR], K.unpad_pad _ _⟩
        simp [Client.logged, Client.real, this]
      · simp [Client.logged, Client.real, hR]
    · rfl

variable [Fintype X] [Fintype W] [Fintype N] [AddCommGroup N]

theorem echo_step (n : ℕ) :
    #{f : X × W → N | K.real true true f (Z (hist Z (K.logged f) n))
      ≠ K.logged f (hist Z (K.logged f) n) (Z (hist Z (K.logged f) n))} * Fintype.card N
      ≤ Fintype.card (X × W → N) := by
  let A : (X × W → N) → (X × W) × N := fun f => match Z (hist Z (K.logged f) n) with
    | .inl p => (p, 0)
    | .inr (t, _) => ((t.1, K.unpad t.2.2 t.2.1), t.2.1)
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun f hf => ?_))
    (mac_guess (fun f => K.released (hist Z (K.logged f) n)) A fun f g h => by
      simp only [A, logged_local K Z f g n h, and_self])
  simp only [mem_filter, mem_univ, true_and, A] at hf ⊢
  rcases hz : Z (hist Z (K.logged f) n) with p | ⟨⟨x, ν, d⟩, ct⟩
  · rw [hz] at hf; exact absurd rfl hf
  · rw [hz] at hf
    by_cases hl : .inl (some (x, ν, d)) ∈ hist Z (K.logged f) n
    · have := logged_inv K Z f n _ hl
      exact absurd (by simp [Client.real, Client.logged, hl, ← this.1, this.2]) hf
    · have hν : ν = f (x, K.unpad d ν) := by
        by_contra hν; exact hf (by simp [Client.real, Client.logged, hl, hν])
      refine ⟨?_, hν.symm⟩
      rintro ⟨ν', d', h1, h2⟩
      have h3 := (logged_inv K Z f n _ h1).1
      simp only at h1 h2 h3
      rw [h2, ← hν] at h3
      subst h3
      have : d' = d := by rw [← K.pad_unpad d' ν', h2, K.pad_unpad]
      exact hl (this ▸ h1)

/-- Theorem 2(2), game 2. Over a uniform f, and any Q requests in any order, replays included, the stateless
client and the logged one give the same replies except with probability Q / |N|. -/
theorem echo_game (Q : ℕ) :
    #{f : X × W → N | hist Z (fun _ => K.real true true f) Q ≠ hist Z (K.logged f) Q} * Fintype.card N
      ≤ Q * Fintype.card (X × W → N) := by
  induction Q with
  | zero => simp [hist]
  | succ Q ih =>
    have : ({f : X × W → N | hist Z (fun _ => K.real true true f) (Q + 1) ≠ hist Z (K.logged f) (Q + 1)} : Finset _)
        ⊆ univ.filter (fun f => hist Z (fun _ => K.real true true f) Q ≠ hist Z (K.logged f) Q) ∪
          univ.filter (fun f => K.real true true f (Z (hist Z (K.logged f) Q))
            ≠ K.logged f (hist Z (K.logged f) Q) (Z (hist Z (K.logged f) Q))) := fun f hf => by
      simp only [mem_filter, mem_univ, true_and, mem_union] at hf ⊢
      by_contra hc
      push Not at hc
      exact hf (by simp only [hist, hc.1, hc.2])
    have h1 := Nat.mul_le_mul_right (Fintype.card N) ((card_le_card this).trans (card_union_le _ _))
    have h2 := echo_step K Z Q
    rw [add_mul] at h1 ⊢
    omega

/-- Without the echo test the bound fails: one unlogged request is answered, whatever f is. To make this
request with no earlier reply, the environment has to know the pad. -/
theorem no_echo_differs (t : X × N × D) (ct : CT) (h : K.R (K.Dec ct) t.1 (K.unpad t.2.2 t.2.1)) (f : X × W → N) :
    hist (fun _ => .inr (t, ct)) (fun _ => K.real true false f) 1
      ≠ hist (fun _ => .inr (t, ct)) (K.logged f) 1 := by
  simp [hist, Client.real, Client.logged, h]

/-- The attack of Proposition C.1. It asks for a first step on (x, w), and then echoes the answer with Δ added
to the padded witness and with the ciphertexts ct 0, ct 1, …. -/
def probe [AddCommGroup W] (x : X) (w Δ : W) (ct : ℕ → CT) (v : List (Rep X W N M)) : Req X W W N CT :=
  match v.getLast? with
  | some (.inl (some t)) => .inr ((t.1, t.2.1, t.2.2 + Δ), ct (v.length - 1))
  | _ => .inl (x, w)

/-- The same from an environment that does not know the pad. It takes a first step on a true w, and echoes
the answer with Δ ≠ 0 added and a ciphertext whose segment holds of w + Δ. -/
theorem no_echo_probe [AddCommGroup W] (R : Fin (B+1) → X → W → Prop) (Dec : CT → Fin (B+1))
    (sim : X × N × W → CT → M) (ct : ℕ → CT) (x : X) (w Δ : W) (hw : ∀ j, R j x w) (hΔ : Δ ≠ 0)
    (h : R (Dec (ct 0)) x (w + Δ)) (G : N → W) (f : X × W → N) :
    hist (probe x w Δ ct) (fun _ => (Client.ofPad R G Dec sim).real true false f) 2
      ≠ hist (probe x w Δ ct) ((Client.ofPad R G Dec sim).logged f) 2 := by
  have e : w + G (f (x, w)) + Δ - G (f (x, w)) = w + Δ := by abel
  simp [hist, probe, Client.real, Client.logged, Client.ofPad, hw, e, h, hΔ]

/-- Proposition C.1. Let w + Δ violate exactly segment j0, and let ct i decrypt to j0 exactly when bit i of the
key is 1. A client without its own check is probed with Δ = 0 and a false w, and a client without the echo test
with a true w. Either aborts on request i + 2 exactly when bit i is 1. -/
theorem unchecked_leaks [AddCommGroup W] (R : Fin (B+1) → X → W → Prop) (G : N → W) (Dec : CT → Fin (B+1))
    (sim : X × N × W → CT → M) (check echo : Bool) (key : ℕ → Bool) (ct : ℕ → CT) (j0 : Fin (B+1))
    (hct : ∀ i, Dec (ct i) = j0 ↔ key i) (x : X) (w Δ : W) (hw : ∀ j, R j x (w + Δ) ↔ j ≠ j0)
    (hc : check → ∀ j, R j x w) (he : echo → Δ = 0) (f : X × W → N) (i : ℕ) :
    (hist (probe x w Δ ct) (fun _ => (Client.ofPad R G Dec sim).real check echo f) (i + 2)).head?
      = some (.inr none) ↔ key i := by
  have inv : ∀ n, (hist (probe x w Δ ct) (fun _ => (Client.ofPad R G Dec sim).real check echo f) (n + 1)).length
      = n + 1 ∧ (hist (probe x w Δ ct) (fun _ => (Client.ofPad R G Dec sim).real check echo f) (n + 1)).getLast?
      = some (.inl (some (x, f (x, w), w + G (f (x, w))))) := fun n => by
    induction n with
    | zero =>
      simpa [hist, probe, Client.real, Client.ofPad] using hc
    | succ n ih =>
      rw [hist, List.length_cons, ih.1, List.getLast?_cons, ih.2]; simp
  have e : w + G (f (x, w)) + Δ - G (f (x, w)) = w + Δ := by abel
  have t : ¬ (echo = true ∧ f (x, w) ≠ f (x, w + Δ)) := fun h => h.2 (by rw [he h.1, add_zero])
  rw [hist, List.head?_cons, probe, (inv i).1, (inv i).2]
  simp only [Client.real, Client.ofPad, e, if_neg t, hw, Nat.add_sub_cancel]
  simp [hct]
end Echo

#print axioms refuter_true_every_ct
#print axioms refuter_false_honest
#print axioms refuter_knowledge_core
#print axioms flip_sound
#print axioms flip_true
#print axioms flip_fresh
#print axioms flip_reused_zero
#print axioms faultRefuter_sound
#print axioms lineRefuter_sound
#print axioms reuse_leaks
#print axioms reuse_game
#print axioms reuse_bounded
#print axioms all_functions_unbounded
#print axioms guess_aborts
#print axioms guess_game
#print axioms no_echo_differs
#print axioms no_echo_probe
#print axioms mac_guess
#print axioms echo_game
#print axioms unchecked_leaks
end PrivateServerProving.Flip

import ProofWarden.LogRingSwitch

/-! kappa = 3 * 2^n (such as 384): n binary rounds, then the ternary split. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace TernarySwitch
open Classical WardenIop
noncomputable section
variable {F : Type} [Field F] [Fintype F] {V : Type} [AddCommGroup V] [Module F V]

def phi (τ : RingAut F) (n : ℕ) (w : ℕ → V →ₗ[F] F) (f : V) : F :=
  ∑ i ∈ range (2^n * 3), (τ^i) (w i f)
def phi0 (τ : RingAut F) (n : ℕ) (w : ℕ → V →ₗ[F] F) := phi (τ^2) n fun i => w (2*i)
def phi1 (τ : RingAut F) (n : ℕ) (w : ℕ → V →ₗ[F] F) := phi (τ^2) n fun i => w (2*i+1)
theorem phi_split (τ : RingAut F) (n) (w : ℕ → V →ₗ[F] F) (f) :
    phi τ (n+1) w f = phi0 τ n w f + τ (phi1 τ n w f) := by
  simp only [phi, phi0, phi1, pow_succ' 2 n, mul_assoc, sum_pairs, map_sum, ← pow_mul,
    pow_succ' τ (2*_)]
  rfl
theorem phi_step (τ : RingAut F) (n) (w : ℕ → V →ₗ[F] F) (π π' e f) :
    phi (τ^2) n (step τ w π π' e) f
      = e * (phi0 τ n w f + π' f) + e^2 * (phi1 τ n w f + π f) := by
  have : ∑ i ∈ range (2^n * 3),
      ((τ^2)^i) ((if i = 0 then e • π' + e^2 • π else 0 : V →ₗ[F] F) f)
      = e * π' f + e^2 * π f := by
    rw [sum_eq_single 0]
    · simp
    · intro b _ hb; rw [if_neg hb, LinearMap.zero_apply, map_zero]
    · simp
  simp only [phi, phi0, phi1, step, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    map_add, map_mul, RingEquiv.apply_symm_apply, sum_add_distrib, this, ← mul_sum]
  ring
lemma phi_zero (τ : RingAut F) (w : ℕ → V →ₗ[F] F) (f) :
    phi τ 0 w f = w 0 f + τ (w 1 f) + τ (τ (w 2 f)) := by
  simp [phi, sum_range_succ]

/- Message and pad slots 0..n-1 are the binary rounds; slots n, n+1 are y1, y2 with pads
pi n, pi (n+1); pi' n is the single word pi1^(2^s) + pi2^(2^2s). g is the last challenge. -/
def Omega (g : F) : RingAut F → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) →
    List F → V →ₗ[F] F
  | _, w, π, π', [] => g • (w 0 + π' 0) + g^2 • (w 1 + π 0) + g^3 • (w 2 + π 1)
  | τ, w, π, π', e :: es =>
      Omega g (τ^2) (step τ w (π 0) (π' 0) e) (fun s => π (s+1)) (fun s => π' (s+1)) es
def val (g : F) : RingAut F → F → (ℕ → F) → List F → F
  | τ, v, y, [] => g * (v + τ (y 0) + τ (τ (y 1))) + g^2 * y 0 + g^3 * y 1
  | τ, v, y, e :: es => val g (τ^2) (e * (v + τ (y 0)) + e^2 * y 0) (fun s => y (s+1)) es
def raw (f : V) : RingAut F → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) →
    List F → ℕ → F
  | _, w, _, _, [], s => w (s+1) f
  | τ, w, _, _, _ :: es, 0 => phi1 τ es.length w f
  | τ, w, π, π', e :: es, s+1 =>
      raw f (τ^2) (step τ w (π 0) (π' 0) e) (fun s => π (s+1)) (fun s => π' (s+1)) es s
/-- offset of slot s when n binary rounds are run -/
def off (f : V) (τ : RingAut F) (π π' : ℕ → V →ₗ[F] F) (n s : ℕ) : F :=
  π' s f + (τ^(2^s)) (π s f) + if s = n then (τ^(2^s)) ((τ^(2^s)) (π (s+1) f)) else 0
def Clean (f : V) (τ : RingAut F) (w π π' : ℕ → V →ₗ[F] F) (v : F) (y : ℕ → F) (es : List F) :=
  phi τ es.length w f = v ∧ (∀ s < es.length + 2, y s = raw f τ w π π' es s + π s f) ∧
  ∀ s < es.length + 1, off f τ π π' es.length s = 0
lemma off_succ (f : V) (τ) (π π' : ℕ → V →ₗ[F] F) (n s) : off f τ π π' (n+1) (s+1)
    = off f (τ^2) (fun s => π (s+1)) (fun s => π' (s+1)) n s := by
  simp only [off, pow_succ' 2 s, pow_mul, add_left_inj]

theorem raw_congr (f f' : V) : ∀ (es : List F) (s : ℕ) (τ) (w π π' : ℕ → V →ₗ[F] F),
    (∀ i, i ≠ 0 → w i f = w i f') → raw f τ w π π' es s = raw f' τ w π π' es s
  | [], _, _, _, _, _, h => by simp [raw, h]
  | _ :: _, 0, _, _, _, _, h => by simp [raw, phi1, phi, h]
  | _ :: es, s+1, _, _, _, _, h => raw_congr f f' es s _ _ _ _ fun i hi => by
      simp [step, hi, h]

variable [CharP F 2]
theorem switch_complete (f : V) (g : F) : ∀ (es : List F) (τ) (w π π' : ℕ → V →ₗ[F] F) (v y),
    Clean f τ w π π' v y es → Omega g τ w π π' es f = val g τ v y es
  | [], τ, w, π, π', v, y, ⟨h0, h1, h2⟩ => by
      have a := h1 0 (by simp)
      have b := h1 1 (by simp)
      have c := h2 0 (by simp)
      simp only [raw, off, List.length_nil, phi_zero, pow_zero, pow_one, if_true, zero_add,
        Nat.reduceAdd] at a b c h0
      simp only [Omega, val, a, b, ← h0, map_add, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      linear_combination g * c - g * (τ (w 1 f) + τ (τ (w 2 f)) + τ (π 0 f) + τ (τ (π 1 f)))
        * two0 (F := F)
  | e :: es, τ, w, π, π', v, y, ⟨h0, h1, h2⟩ => by
      refine switch_complete f g es _ _ _ _ _ _
        ⟨?_, fun s hs => h1 (s+1) (by simpa using hs), fun s hs => ?_⟩
      · have a := h1 0 (by simp)
        have c := h2 0 (by simp)
        simp only [List.length_cons, phi_split] at h0
        simp [raw, off] at a c
        rw [phi_step, a, ← h0, map_add]
        linear_combination e * c - e * (τ (phi1 τ es.length w f) + τ (π 0 f)) * two0 (F := F)
      · rw [← off_succ]; exact h2 (s+1) (by simpa using hs)

/-- adaptive prover Y (slot s reads the first s challenges, never g): error (2n+3)/|F| -/
theorem switch_sound (f : V) : ∀ (n : ℕ) (τ) (w π π' : ℕ → V →ₗ[F] F) (v) (Y : ℕ → List F → F),
    (phi τ n w f + v ≠ off f τ π π' n 0 ∨ phi τ n w f = v) →
    avgL n (fun es => avg fun g =>
      ind (Omega g τ w π π' es f = val g τ v (fun s => Y s (es.take s)) es ∧
      ¬ Clean f τ w π π' v (fun s => Y s (es.take s)) es)) ≤ (2 * n + 3) / Fintype.card F
  | 0, τ, w, π, π', v, Y, h => by
      simp only [avgL, List.take_nil]
      set E0 := w 0 f + π' 0 f - (v + τ (Y 0 []) + τ (τ (Y 1 []))) with hE0
      set E1 := w 1 f + π 0 f - Y 0 [] with hE1
      set E2 := w 2 f + π 1 f - Y 1 [] with hE2
      by_cases hE : (![E0, E1, E2] : Fin 3 → F) = 0
      · have a0 : E0 = 0 := congrFun hE 0
        have a1 : Y 0 [] = w 1 f + π 0 f := (sub_eq_zero.1 (congrFun hE 1)).symm
        have a2 : Y 1 [] = w 2 f + π 1 f := (sub_eq_zero.1 (congrFun hE 2)).symm
        have hEo : phi τ 0 w f + v = off f τ π π' 0 0 := by
          simp only [a1, a2, map_add] at hE0
          simp only [phi_zero, off, pow_zero, pow_one, if_true, zero_add]
          linear_combination a0 - hE0
            + (v + τ (w 1 f) + τ (τ (w 2 f)) - π' 0 f) * two0 (F := F)
        have hv := h.resolve_left (not_not.2 hEo)
        refine avg_le fun g => (ind_false fun h' => h'.2 ⟨hv, fun s hs => ?_, fun s hs => ?_⟩).le.trans
          (by positivity)
        · have : s = 0 ∨ s = 1 := by simp at hs; omega
          rcases this with rfl | rfl
          exacts [a1, a2]
        · obtain rfl : s = 0 := by simpa using hs
          exact hEo.symm.trans (by rw [hv, CharTwo.add_self_eq_zero])
      · refine (round_le 0 ![E0, E1, E2] (Or.inr hE) le_rfl (fun _ => ind_le _)
          fun g hg => (ind_false fun h' => hg ?_).le).trans (by simp)
        have := h'.1
        simp only [Omega, val, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
        simp [Fin.sum_univ_three]
        linear_combination this + g * hE0 + g^2 * hE1 + g^3 * hE2
  | n+1, τ, w, π, π', v, Y, h => by
      have hc : (0:ℝ) ≤ (2 * n + 3) / Fintype.card F := by positivity
      have e1 : (2 * ((n+1:ℕ):ℝ) + 3) / Fintype.card F
          = (2:ℕ) / Fintype.card F + (2 * n + 3) / Fintype.card F := by push_cast; ring
      have IH := fun e => switch_sound f n (τ^2) (step τ w (π 0) (π' 0) e) (fun s => π (s+1))
        (fun s => π' (s+1)) (e * (v + τ (Y 0 [])) + e^2 * Y 0 []) (fun s l => Y (s+1) (e :: l))
      rw [e1]
      set E0 := phi0 τ n w f + π' 0 f + v + τ (Y 0 []) with hE0
      set E1 := phi1 τ n w f + π 0 f + Y 0 [] with hE1
      set o := off f (τ^2) (fun s => π (s+1)) (fun s => π' (s+1)) n 0 with ho
      by_cases hE : (![E0, E1] : Fin 2 → F) = 0
      · have a0 : E0 = 0 := congrFun hE 0
        have a1 : E1 = 0 := congrFun hE 1
        have hy : Y 0 [] = phi1 τ n w f + π 0 f := by
          linear_combination a1 - hE1 - (phi1 τ n w f + π 0 f) * two0 (F := F)
        have hEo : phi τ (n+1) w f + v = π' 0 f + τ (π 0 f) := by
          rw [hy, map_add] at hE0
          rw [phi_split]
          linear_combination a0 - hE0 - (π' 0 f + τ (π 0 f)) * two0 (F := F)
        have hv : phi τ (n+1) w f = v := h.resolve_left (by simp [off, hEo])
        have hπ : π' 0 f + τ (π 0 f) = 0 := by rw [← hEo, hv, CharTwo.add_self_eq_zero]
        refine (avg_le fun e => le_trans ?_ (IH e (Or.inr ?_))).trans
          (le_add_of_nonneg_left (by positivity))
        · refine (avgL_le_add (c := 0) n fun l hl => avg_le_add fun g => ?_).trans (add_zero _).le
          rw [add_zero]
          refine ind_mono fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ⟨by simpa [hl] using hv, ?_, ?_⟩⟩
          · intro s hs
            cases s with
            | zero => simpa [raw, hl] using hy
            | succ s => exact h3.2.1 s (by simpa using hs)
          · intro s hs
            cases s with
            | zero => simpa [off] using hπ
            | succ s => rw [List.length_cons, off_succ]; exact h3.2.2 s (by simpa using hs)
        · rw [phi_step]
          linear_combination e * (a0 - hE0) + e^2 * (a1 - hE1)
            - (e * (v + τ (Y 0 [])) + e^2 * Y 0 []) * two0 (F := F)
      · refine round_le o ![E0, E1] (Or.inr hE) hc
          (fun e => avgL_le n fun _ _ => avg_le fun _ => ind_le _) fun e he => ?_
        have hne : phi (τ^2) n (step τ w (π 0) (π' 0) e) f
            + (e * (v + τ (Y 0 [])) + e^2 * Y 0 []) ≠ o := by
          intro h'; apply he
          rw [phi_step] at h'
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
            Fin.val_one]
          linear_combination h' + e * hE0 + e^2 * hE1 + o * two0 (F := F)
        refine le_trans ?_ (IH e (Or.inl hne))
        refine (avgL_le_add (c := 0) n fun l hl => avg_le_add fun g => ?_).trans (add_zero _).le
        rw [add_zero]
        refine ind_mono fun ⟨h1, _⟩ => ⟨h1, fun h3 => hne ?_⟩
        have h4 := h3.1
        have h5 := h3.2.2 0 (by omega)
        rw [hl] at h4 h5
        rw [h4, CharTwo.add_self_eq_zero, ho, h5]
end
end TernarySwitch
#print axioms TernarySwitch.switch_complete
#print axioms TernarySwitch.switch_sound
#print axioms TernarySwitch.raw_congr

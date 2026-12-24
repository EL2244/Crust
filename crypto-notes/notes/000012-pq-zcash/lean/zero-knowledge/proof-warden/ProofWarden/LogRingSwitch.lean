import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Aut
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! A ring switch in log2(kappa) rounds. Ring switching is due to Diamond and Posen (ePrint 2024/504).
Words live in an F-module V, weights are
F-linear functionals, tau is the current Frobenius power x -> x^(2^s); index i stands for j = i*s. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace WardenIop
open Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F]

def avg (g : F → ℝ) : ℝ := (∑ x, g x) / Fintype.card F
/-- average over n independent uniform challenges -/
def avgL : ℕ → (List F → ℝ) → ℝ
  | 0, g => g []
  | n+1, g => avg fun x => avgL n fun l => g (x :: l)
def ind (p : Prop) : ℝ := if p then 1 else 0

lemma cpos : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
lemma ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> first | tauto | norm_num
lemma ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
lemma avg_le_add {g h : F → ℝ} {c : ℝ} (H : ∀ x, g x ≤ h x + c) : avg g ≤ avg h + c := by
  unfold avg
  rw [div_add' _ _ _ cpos.ne']
  refine div_le_div_of_nonneg_right ?_ cpos.le
  calc _ ≤ ∑ x, (h x + c) := sum_le_sum fun x _ => H x
    _ = _ := by simp [sum_add_distrib, mul_comm]
lemma avg_le {g : F → ℝ} {c : ℝ} (H : ∀ x, g x ≤ c) : avg g ≤ c := by
  simpa [avg] using avg_le_add (g := g) (h := fun _ => 0) (c := c) (by simpa using H)
lemma avgL_le_add {c : ℝ} : ∀ (n : ℕ) {g h : List F → ℝ},
    (∀ l, l.length = n → g l ≤ h l + c) → avgL n g ≤ avgL n h + c
  | 0, _, _, H => H [] rfl
  | n+1, _, _, H => avg_le_add fun x => avgL_le_add n fun l hl => H (x :: l) (by simp [hl])
lemma avgL_le {c : ℝ} : ∀ (n : ℕ) {g : List F → ℝ}, (∀ l, l.length = n → g l ≤ c) → avgL n g ≤ c
  | 0, _, H => H [] rfl
  | n+1, _, H => avg_le fun x => avgL_le n fun l hl => H (x :: l) (by simp [hl])
lemma le_ind_add {p : Prop} {x c : ℝ} (hc : 0 ≤ c) (h1 : x ≤ 1) (h : ¬ p → x ≤ c) :
    x ≤ ind p + c := by
  unfold ind; split_ifs with hp
  · linarith
  · simpa using h hp

open Polynomial in
lemma roots_le {d : ℕ} (c0 : F) (δ : Fin d → F) (h : c0 ≠ 0 ∨ δ ≠ 0) :
    avg (fun x : F => ind (c0 + ∑ i, δ i * x ^ (i.val + 1) = 0)) ≤ d / Fintype.card F := by
  set p : F[X] := C c0 + ∑ i, C (δ i) * X ^ (i.val + 1) with hp
  have hd : p.natDegree ≤ d := by
    refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans i.2
  have h0 : p ≠ 0 := by
    intro hz
    rcases h with h | h
    · have := congrArg (fun q => q.coeff 0) hz
      simp [hp] at this; exact h this
    · apply h; funext j
      have := congrArg (fun q => q.coeff (j.val+1)) hz
      simpa [hp, coeff_X_pow, Fin.val_inj] using this
  unfold avg ind
  refine div_le_div_of_nonneg_right ?_ cpos.le
  rw [sum_boole]
  have : (univ.filter fun x : F => c0 + ∑ i, δ i * x ^ (i.val + 1) = 0) ⊆ p.roots.toFinset := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, mem_roots h0]
    simpa [hp, eval_finset_sum] using hx
  exact_mod_cast (card_le_card this).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd))

lemma round_le {d : ℕ} (c0 : F) (δ : Fin d → F) (h : c0 ≠ 0 ∨ δ ≠ 0) {g : F → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h1 : ∀ x, g x ≤ 1) (h2 : ∀ x, c0 + ∑ i, δ i * x ^ (i.val + 1) ≠ 0 → g x ≤ c) :
    avg g ≤ d / Fintype.card F + c :=
  (avg_le_add fun x => le_ind_add hc (h1 x) (h2 x)).trans (by have := roots_le c0 δ h; linarith)

variable {V : Type} [AddCommGroup V] [Module F V]

def phi (τ : RingAut F) (n : ℕ) (w : ℕ → V →ₗ[F] F) (f : V) : F :=
  ∑ i ∈ range (2^n), (τ^i) (w i f)
def phi0 (τ : RingAut F) (n : ℕ) (w : ℕ → V →ₗ[F] F) := phi (τ^2) n fun i => w (2*i)
def phi1 (τ : RingAut F) (n : ℕ) (w : ℕ → V →ₗ[F] F) := phi (τ^2) n fun i => w (2*i+1)
/-- w_j <- e^(2^-j) w_j + e^(2*2^-j) w_(j+s), and e*pi' + e^2*pi joins w_0 -/
def step (τ : RingAut F) (w : ℕ → V →ₗ[F] F) (π π' : V →ₗ[F] F) (e : F) : ℕ → V →ₗ[F] F :=
  fun i => ((τ^2)^i).symm e • w (2*i) + ((τ^2)^i).symm (e^2) • w (2*i+1)
    + if i = 0 then e • π' + e^2 • π else 0

lemma sum_pairs (g : ℕ → F) (m : ℕ) :
    ∑ i ∈ range (2*m), g i = ∑ i ∈ range m, g (2*i) + ∑ i ∈ range m, g (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      sum_range_succ]; ring

theorem phi_split (τ : RingAut F) (n) (w : ℕ → V →ₗ[F] F) (f) :
    phi τ (n+1) w f = phi0 τ n w f + τ (phi1 τ n w f) := by
  simp only [phi, phi0, phi1, pow_succ' 2 n, sum_pairs, map_sum, ← pow_mul, pow_succ' τ (2*_)]
  rfl

theorem phi_step (τ : RingAut F) (n) (w : ℕ → V →ₗ[F] F) (π π' e f) :
    phi (τ^2) n (step τ w π π' e) f
      = e * (phi0 τ n w f + π' f) + e^2 * (phi1 τ n w f + π f) := by
  have : ∑ i ∈ range (2^n), ((τ^2)^i) ((if i = 0 then e • π' + e^2 • π else 0 : V →ₗ[F] F) f)
      = e * π' f + e^2 * π f := by
    rw [sum_eq_single 0]
    · simp
    · intro b _ hb; rw [if_neg hb, LinearMap.zero_apply, map_zero]
    · simp
  simp only [phi, phi0, phi1, step, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    map_add, map_mul, RingEquiv.apply_symm_apply, sum_add_distrib, this, ← mul_sum]
  ring

def Omega : RingAut F → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) → List F → V →ₗ[F] F
  | _, w, _, _, [] => w 0
  | τ, w, π, π', e :: es =>
      Omega (τ^2) (step τ w (π 0) (π' 0) e) (fun s => π (s+1)) (fun s => π' (s+1)) es
/-- the verifier's running value -/
def val : RingAut F → F → (ℕ → F) → List F → F
  | _, v, _, [] => v
  | τ, v, y, e :: es => val (τ^2) (e * (v + τ (y 0)) + e^2 * y 0) (fun s => y (s+1)) es
/-- phi1(f) in round s; the canonical message is raw + pi_s -/
def raw (f : V) : RingAut F → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) → (ℕ → V →ₗ[F] F) →
    List F → ℕ → F
  | _, _, _, _, [], _ => 0
  | τ, w, _, _, _ :: es, 0 => phi1 τ es.length w f
  | τ, w, π, π', e :: es, s+1 =>
      raw f (τ^2) (step τ w (π 0) (π' 0) e) (fun s => π (s+1)) (fun s => π' (s+1)) es s
/-- claim true, messages canonical, offsets zero -/
def Clean (f : V) (τ : RingAut F) (w π π' : ℕ → V →ₗ[F] F) (v : F) (y : ℕ → F) (es : List F) :=
  phi τ es.length w f = v ∧
  ∀ s < es.length, y s = raw f τ w π π' es s + π s f ∧ π' s f = (τ^(2^s)) (π s f)

/-- the canonical message of round s reads only the first s challenges -/
theorem raw_causal (f : V) : ∀ (s : ℕ) (τ) (w π π' : ℕ → V →ₗ[F] F) (es es' : List F),
    es.length = es'.length → es.take s = es'.take s → raw f τ w π π' es s = raw f τ w π π' es' s
  | _, _, _, _, _, [], [], _, _ => rfl
  | _, _, _, _, _, [], _ :: _, h, _ => by simp at h
  | _, _, _, _, _, _ :: _, [], h, _ => by simp at h
  | 0, _, _, _, _, _ :: _, _ :: _, h, _ => by simp at h; simp [raw, h]
  | s+1, _, _, _, _, _ :: _, _ :: _, h, h' => by
      simp at h h'; obtain ⟨rfl, h'⟩ := h'
      exact raw_causal f s _ _ _ _ _ _ h h'

/-- phi1 reads only w_j with j >= 1 (wire words) -/
theorem raw_congr (f f' : V) : ∀ (es : List F) (s : ℕ) (τ) (w π π' : ℕ → V →ₗ[F] F),
    (∀ i, i ≠ 0 → w i f = w i f') → raw f τ w π π' es s = raw f' τ w π π' es s
  | [], _, _, _, _, _, _ => by simp [raw]
  | _ :: _, 0, _, _, _, _, h => by simp [raw, phi1, phi, h]
  | _ :: es, s+1, _, _, _, _, h => raw_congr f f' es s _ _ _ _ fun i hi => by
      simp [step, hi, h]

variable [CharP F 2]
lemma two0 : (2:F) = 0 := CharTwo.two_eq_zero

theorem switch_complete (f : V) : ∀ (es : List F) (τ) (w π π' : ℕ → V →ₗ[F] F) (v y),
    Clean f τ w π π' v y es → Omega τ w π π' es f = val τ v y es
  | [], τ, w, _, _, v, _, h => by
      have := h.1; simp [phi] at this; exact this
  | e :: es, τ, w, π, π', v, y, h => by
      refine switch_complete f es _ _ _ _ _ _ ⟨?_, fun s hs => ?_⟩
      · obtain ⟨h1, h2⟩ := h.2 0 (by simp)
        have h0 := h.1
        simp only [List.length_cons, phi_split] at h0
        simp only [raw, pow_zero, pow_one] at h1 h2
        rw [phi_step, h1, h2, ← h0, map_add]
        linear_combination (-e * τ (phi1 τ es.length w f)) * two0 (F := F)
      · have := h.2 (s+1) (by simpa using hs)
        rwa [pow_succ' 2, pow_mul] at this

/-- first offset o (0 when no round is left) -/
def off1 (f : V) (τ : RingAut F) (π π' : ℕ → V →ₗ[F] F) (n : ℕ) : F :=
  if n = 0 then 0 else π' 0 f + τ (π 0 f)

/-- Soundness, switch rounds: any adaptive prover Y; error 2/|F| per round -/
theorem switch_sound (f : V) : ∀ (n : ℕ) (τ) (w π π' : ℕ → V →ₗ[F] F) (v) (Y : List F → F),
    (phi τ n w f + v ≠ off1 f τ π π' n ∨ phi τ n w f = v) →
    avgL n (fun es => ind (Omega τ w π π' es f = val τ v (fun s => Y (es.take s)) es ∧
      ¬ Clean f τ w π π' v (fun s => Y (es.take s)) es)) ≤ 2 * n / Fintype.card F
  | 0, τ, w, π, π', v, Y, _ => by
      simp only [avgL]
      rw [ind_false]; · simp
      rintro ⟨h1, h2⟩
      exact h2 ⟨by simpa [phi, Omega, val] using h1, by simp⟩
  | n+1, τ, w, π, π', v, Y, h => by
      have hc : (0:ℝ) ≤ 2 * n / Fintype.card F := by positivity
      have e1 : (2 * ((n+1:ℕ):ℝ)) / Fintype.card F
          = (2:ℕ) / Fintype.card F + 2 * n / Fintype.card F := by push_cast; ring
      have IH := fun e => switch_sound f n (τ^2) (step τ w (π 0) (π' 0) e) (fun s => π (s+1))
        (fun s => π' (s+1)) (e * (v + τ (Y [])) + e^2 * Y []) (fun l => Y (e :: l))
      rw [e1]
      set E0 := phi0 τ n w f + π' 0 f + v + τ (Y []) with hE0
      set E1 := phi1 τ n w f + π 0 f + Y [] with hE1
      set o := off1 f (τ^2) (fun s => π (s+1)) (fun s => π' (s+1)) n with ho
      by_cases hE : (![E0, E1] : Fin 2 → F) = 0
      · have a0 : E0 = 0 := congrFun hE 0
        have a1 : E1 = 0 := congrFun hE 1
        have hy : Y [] = phi1 τ n w f + π 0 f := by
          linear_combination a1 - hE1 - (phi1 τ n w f + π 0 f) * two0 (F := F)
        have hEo : phi τ (n+1) w f + v = π' 0 f + τ (π 0 f) := by
          rw [hy, map_add] at hE0
          rw [phi_split]
          linear_combination a0 - hE0 - (π' 0 f + τ (π 0 f)) * two0 (F := F)
        have hv : phi τ (n+1) w f = v := h.resolve_left (by simp [off1, hEo])
        have hπ : π' 0 f = τ (π 0 f) := by
          linear_combination hv - hEo + (v - τ (π 0 f)) * two0 (F := F)
        refine (avg_le fun e => le_trans ?_ (IH e (Or.inr ?_))).trans
          (le_add_of_nonneg_left (by positivity))
        · refine (avgL_le_add (c := 0) n fun l hl => ?_).trans (add_zero _).le
          rw [add_zero]
          refine ind_mono fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ⟨by simpa [hl] using hv, ?_⟩⟩
          intro s hs
          cases s with
          | zero => simpa [raw, hl, hπ] using hy
          | succ s =>
            have := h3.2 s (by simpa using hs)
            rwa [pow_succ' 2, pow_mul]
        · rw [phi_step]
          linear_combination e * (a0 - hE0) + e^2 * (a1 - hE1)
            - (e * (v + τ (Y [])) + e^2 * Y []) * two0 (F := F)
      · refine round_le o ![E0, E1] (Or.inr hE) hc
          (fun e => avgL_le n fun _ _ => ind_le _) fun e he => ?_
        have hne : phi (τ^2) n (step τ w (π 0) (π' 0) e) f
            + (e * (v + τ (Y [])) + e^2 * Y []) ≠ o := by
          intro h'; apply he
          rw [phi_step] at h'
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
            Fin.val_one]
          linear_combination h' + e * hE0 + e^2 * hE1 + o * two0 (F := F)
        refine le_trans ?_ (IH e (Or.inl hne))
        refine (avgL_le_add (c := 0) n fun l hl => ?_).trans (add_zero _).le
        rw [add_zero]
        refine ind_mono fun ⟨h1, _⟩ => ⟨h1, fun h3 => hne ?_⟩
        have h4 := h3.1
        rw [hl] at h4
        rw [h4, CharTwo.add_self_eq_zero, ho, off1]
        split_ifs with hn
        · rfl
        · have := (h3.2 0 (by omega)).2
          simp only [pow_zero, pow_one] at this
          rw [this, CharTwo.add_self_eq_zero]

/-! initial decomposition: bit_i(x) = Tr(x d_i) = sum_j (x d_i)^(2^j) -/
def frob : RingAut F := frobeniusEquiv F 2
lemma frob_pow (j : ℕ) (x : F) : ((frob : RingAut F)^j) x = x^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ, pow_mul, ← ih]; rfl

theorem bit_eq [Algebra (ZMod 2) F] {κ : ℕ} (b : Module.Basis (Fin κ) (ZMod 2) F) (x : F)
    (i : Fin κ) : algebraMap (ZMod 2) F (b.repr x i)
      = ∑ j ∈ range κ, ((frob : RingAut F)^j) (x * b.traceDual i) := by
  have h1 : b.repr x i = Algebra.trace (ZMod 2) F (x * b.traceDual i) := by
    conv_lhs => rw [← b.traceDual_traceDual]
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  rw [h1, FiniteField.algebraMap_trace_eq_sum_pow, Module.finrank_eq_card_basis b]
  simp [frob_pow]
end
end WardenIop
#print axioms WardenIop.switch_complete
#print axioms WardenIop.switch_sound
#print axioms WardenIop.bit_eq

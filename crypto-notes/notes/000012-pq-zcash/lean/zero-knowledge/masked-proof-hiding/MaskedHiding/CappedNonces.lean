import MaskedHiding.ChainStopChance
import MaskedHiding.SeededTools
/-! Capped nonce searches whose choice reads only the ground bits leave the challenges uniform. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {W Ω Msg Nn Sn St J A V T C : Type} [Finite T] [Nonempty T] [Finite C] [Nonempty C]

theorem search_words (g : T → Prop) {f : T × C → ℝ} {h : C → ℝ} (h0 : ∀ w, 0 ≤ h w) (fh : ∀ y, g y.1 → f y ≤ h y.2) : ∀ n,
    ((search (unif (T × C)) (fun y => g y.1) n).E fun o => o.elim 1 f) ≤ (1 - (unif T).Pr g) ^ n + (unif C).E h
  | 0 => by simpa [search] using E_nonneg _ h0
  | n + 1 => by
    have ih := search_words g h0 fh n
    have e0 := E_nonneg (unif C) h0
    have : ((unif T).E fun τ => if g τ then (unif C).E h else (1 - (unif T).Pr g) ^ n + (unif C).E h)
        = (1 - (unif T).Pr g) ^ (n + 1) + (unif C).E h := by
      rw [pow_succ]
      generalize (1 - (unif T).Pr g) ^ n = r
      rw [E_congr (g := fun τ => r + (unif C).E h - r * if g τ then 1 else 0) _ fun τ => by split_ifs <;> simp, E_sub, E_const, E_mul, Pr]
      ring
    rw [← this, search, E_bind, E_unif_prod]
    refine E_mono _ fun τ => ?_
    split_ifs with k
    · exact E_mono _ fun w => by simpa [k] using fh (τ, w) k
    · exact E_le _ fun w => by simpa [k] using ih

/-- every answer in the list has passed the grinding test of its round -/
def Ground (g : ℕ → T → Prop) : List (T × C) → Prop
  | [] => True
  | y :: cs => Ground g cs ∧ g cs.length y.1

variable [LinearOrder Nn] [Fintype Nn] [AddCommGroup A] [AddCommGroup V]
/-- An answer is a pair (ground bits, challenge words), and it passes if its ground bits do.  If the words of a whole run lie
in `Ev`, no test stops the prover.  Then the chance of a stop is at most n ρ, for a search that fails, plus the chance that
uniform words miss `Ev`. -/
theorem capped_stop (I : Iop W Ω Msg (T × C) Nn Sn St J A V) (g : ℕ → T → Prop) (hp : ∀ cs y, I.pass cs y ↔ g cs.length y.1)
    (g0 : ∀ i, ∃ τ, g i τ) {ρ : ℝ} (hρ : ∀ i, (1 - (unif T).Pr (g i)) ^ #{ν | I.cap i ν} ≤ ρ) (Ev : List C → Prop) (n : ℕ)
    (hE : ∀ L, L.length = n → Ground g L → Ev (L.map Prod.snd) → ∀ l, l <:+ L → l ≠ [] → I.go l) :
    stopP (unif _) I n [] ≤ n * ρ + (unif (Fin n → C)).Pr fun z => ¬ Ev (List.ofFn z).reverse := by
  let F := fun k (ws : List C) => (unif (Fin k → C)).Pr fun z => ¬ Ev ((List.ofFn z).reverse ++ ws)
  have ρ0 : 0 ≤ ρ := (pow_nonneg (sub_nonneg.mpr (Pr_le_one _ _)) _).trans (hρ 0)
  have step : ∀ k ws, F (k + 1) ws = (unif C).E fun w => F k (w :: ws) := fun k ws => by
    simp only [F, Pr_cons]; simp only [Pr]; rw [E_comm]; simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact E_congr _ fun _ => E_congr _ fun _ => by congr
  have ext : ∀ (ws : List C) (cs : List (T × C)), Ground g cs → ∃ L, Ground g L ∧ cs <:+ L ∧ L.map Prod.snd = ws ++ cs.map Prod.snd := fun ws cs a => by
    induction ws with
    | nil => exact ⟨cs, a, List.suffix_rfl, rfl⟩
    | cons w ws ih =>
      obtain ⟨L, a, b, c⟩ := ih
      obtain ⟨τ, e⟩ := g0 L.length
      exact ⟨(τ, w) :: L, ⟨a, e⟩, b.trans (List.suffix_cons _ _), by simp [c]⟩
  suffices ∀ k cs, cs.length + k = n → Ground g cs → stopP (unif _) I k cs ≤ k * ρ + F k (cs.map Prod.snd) by
    simpa [F] using this n [] (by simp) trivial
  intro k
  induction k with
  | zero => intro cs _ _; simpa [stopP] using Pr_nonneg _ _
  | succ k ih =>
    intro cs l a
    rw [stopP, show I.pass cs = fun y => g cs.length y.1 from funext fun y => propext (hp cs y)]
    refine (search_words (g cs.length) (h := fun w => k * ρ + F k (w :: cs.map Prod.snd))
      (fun w => add_nonneg (by positivity) (Pr_nonneg _ _)) (fun y b => ?_) _).trans ?_
    · split_ifs with c
      · exact ih (y :: cs) (by simp; omega) ⟨a, b⟩
      · have : F k (y.2 :: cs.map Prod.snd) = 1 := by
          refine (E_congr _ fun z => if_pos fun e => c ?_).trans (E_const _ _)
          obtain ⟨L, a', b', c'⟩ := ext (List.ofFn z).reverse (y :: cs) ⟨a, b⟩
          exact hE L (by have := congrArg List.length c'; simp at this; omega) a' (c' ▸ e) _ b' (by simp)
        rw [this]; have : 0 ≤ k * ρ := by positivity
        linarith
    · rw [E_add, E_const, ← step]; push_cast; linarith [hρ cs.length]

/-- a search with b ground bits and at least 2^(b+8) nonces fails with chance at most exp(-256) -/
theorem cap_exp {p : ℝ} {b m : ℕ} (hp : (2 ^ b : ℝ)⁻¹ ≤ p) (p1 : p ≤ 1) (hm : 2 ^ (b + 8) ≤ m) : (1 - p) ^ m ≤ Real.exp (-256) := by
  refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) m).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have : ((2 : ℝ) ^ (b + 8)) * (2 ^ b)⁻¹ ≤ m * p := mul_le_mul (by exact_mod_cast hm) hp (by positivity) (by positivity)
  rw [pow_add, mul_right_comm, mul_inv_cancel₀ (by positivity)] at this
  norm_num at this ⊢; linarith

/-- on a uniform table, the chance that an attempt on the chain stops before its last call -/
theorem chain_stop {Val Co Sn' Wd Z Rc Sp : Type} [Finite Val] [Nonempty Val] [Finite St] [Finite Wd] [Finite Sn] [Fintype J]
    (c : Chunk Val Co Nn Sn St Sp) (I : Iop W Ω Msg Co Nn Sn' St J A V) (fit : c.Fits I) (hc : ∀ j, ∃ ν, c.cap j ν)
    (H : Hsh (Msg × Sp) Val Nn St Wd J A V Z Rc) (u : W) :
    (((unif _).bind fun O => prv (c.iop I) ⟨H.h, H.init, H.ab, fun a => a.2.2.2.1.length⟩ O u).Pr fun a => a.1 < c.n)
      ≤ stopP ((unif Val).map c.dec) I I.n [] := by
  have cs := c.stop I (unif Val) hc c.n []
  rw [List.length_nil, zero_add, fit.n, show c.cnt 0 = 0 from rfl, Nat.sub_zero] at cs
  refine le_trans ?_ cs.le
  simp only [Pr, prv, attempt, E_bind, E_map]
  rw [E_comm]
  refine E_le _ fun T => ?_
  rw [E_comm]
  refine E_le _ fun ω => ?_
  rw [E_comm]
  refine E_le _ fun s => le_of_eq ?_
  have := loop_stop (c.iop I) fit.num (fun as => pt (c.iop I) H T (fun j => H.h j (((c.iop I).P u).col ω j + T (s j), s j))
    (fun ms j => ((c.iop I).opens ms j).map fun _ => s j) (((c.iop I).P u).view ω (as.map Prod.snd)) as) (fun _ => rfl) c.n [] (zero_add _)
  refine Eq.trans (E_congr _ fun O => ?_) this
  exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
end MaskedHiding

import Reproof.TreeSaltCompiled
import Reproof.FormalDegree
import Reproof.InstanceSoundness
/-! Re-proofs with the tree generator, the Ligero variant's errors in round-by-round form, and soundness of the whole sumcheck. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

namespace Circuit
variable {F X P Dt CW D A' V' Z' Sl Cl : Type} [Field F] [AddCommGroup A'] [AddCommGroup V']
  {n n'' : ℕ} (c : Circuit F X P Dt CW D A' V' Z' Sl Cl n n'') [Finite F] [Finite V']
  {W Ω Msg C J A V Z : Type} [AddCommGroup A] [AddCommGroup V] [Fintype J]

omit [Fintype J] in
theorem deriveS_eq (I : IOP (X × (Fin n → F) × F) W Ω Msg C J A)
    (K : Compiler (X × (Fin n → F) × F) Msg C J A V Z P) (wires σ x inp) :
    c.deriveS I K wires σ x inp = (c.accLaw x inp).bind fun o =>
      ((K.key.bind fun T => attemptS I K σ T (x, o.1, mle c.μ o.1) (wires (x, o.1, mle c.μ o.1) o.2)).map
        (K.result (x, o.1, mle c.μ o.1))).map fun r =>
          (r.filter fun π => c.Check (true, x, π, o.1, mle c.μ o.1)).map fun π => (π, o.1, mle c.μ o.1) := by
  refine ext_E fun f => ?_
  simp only [deriveS, bind_eq, pure_eq, E_bind, E_map, E_ret]
  refine E_congr _ fun o => E_congr _ fun T => E_congr _ fun rc => ?_
  simp only [Compiler.result, checked]
  split_ifs <;> rfl

theorem deriveS_law [Finite A'] [Finite Z'] [Finite A] [Finite Z]
    (I : IOP (X × (Fin n → F) × F) W Ω Msg C J A)
    (K : Compiler (X × (Fin n → F) × F) Msg C J A V Z P) (wires) (hE : ∀ d, MultiAffine (c.E d))
    (hS : ∀ st a, c.Drawable a → c.Holds st a → I.R st (wires st a)) (hτ : c.PadDraws) (pwi : I.PWI K.Good) {m}
    (hD : Draws I K m) : ∃ Ds : X → Law _, ∀ x inp, c.Valid x inp →
      DV (c.deriveS I K wires (pi fun _ => K.salt) x inp) (Ds x)
        (Nat.card Z' / Nat.card V' + Fintype.card J * (Nat.card Z * m)) := by
  obtain ⟨D, hD⟩ := attempt_law I K pwi hD
  refine ⟨fun x => (unif (Fin n → F)).bind fun ρ => ((D (x, ρ, mle c.μ ρ)).map
    (K.result (x, ρ, mle c.μ ρ))).map fun r => (r.filter fun π =>
      c.Check (true, x, π, ρ, mle c.μ ρ)).map fun π => (π, ρ, mle c.μ ρ), fun x inp h => ?_⟩
  rw [deriveS_eq]
  refine DV.mono ((c.acc_near_uniform hτ x inp).chain
    (e := fun _ => Fintype.card J * (Nat.card Z * m)) fun o ho => ?_) (by simp)
  simp only [accLaw, bind_eq, pure_eq] at ho
  obtain ⟨T, hT, ho⟩ := supp_bind ho
  obtain ⟨η, -, ho⟩ := supp_bind ho
  obtain ⟨k, hk, ho⟩ := supp_bind ho
  obtain ⟨s, -, ho⟩ := supp_bind ho
  rw [← supp_ret ho]
  exact ((hD _ _ (hS _ _ ⟨hT, hk⟩ (c.acc_holds hE h η k s T))).map _).map _
end Circuit

theorem first_dv {P : Type} {a b : Law (Option P)} {ε : ℝ} (h : DV a b ε) (cap : ℕ) :
    DV (first a cap) (first b cap) (cap * ε) :=
  ((retry_dv h id cap).mono (mul_le_mul_of_nonneg_right (retry_len _ _ _) h.nonneg)).map _

theorem sumcheck_sound {F : Type} [Field F] [Finite F] : ∀ (n : ℕ) (U M : (Fin n → F) → F) (η : Fin n → F)
    (Γ : F) (ms : (Fin n → F) → Fin n → F × F), MultiAffine U → MultiAffine M → Γ ≠ cube (U * M) →
    (∀ g g' i, (∀ j < i, g j = g' j) → ms g i = ms g' i) →
    ((unif (Fin n → F)).Pr fun g => gamEnd (g + η) (ms g) Γ = U (g + η) * M (g + η))
      ≤ n * (2 / Nat.card F)
  | 0, U, M, η, Γ, ms, _, _, h, _ => by
    have : ∀ g : Fin 0 → F, ¬ gamEnd (g + η) (ms g) Γ = U (g + η) * M (g + η) := fun g e =>
      h (by rw [cube_zero _ (g + η)]; exact e)
    simp only [Pr, this, ite_false, E_const]; simp
  | n + 1, U, M, η, Γ, ms, hU, hM, h, hc => by
    have m0 : ∀ g, ms g 0 = ms 0 0 := fun g => hc _ _ _ fun j hj => absurd hj (Fin.not_lt_zero j)
    rw [Pr_ind, ← E_unif_equiv (Fin.consEquiv fun _ => F), E_unif_prod, Nat.cast_succ, add_mul,
      one_mul, ← (unif F).E_const (n * _)]
    refine le_trans ?_ (add_le_add le_rfl (sound_round hU hM h (ms 0 0) (η 0)))
    rw [Pr_ind, ← E_add]
    refine E_mono _ fun a => ?_
    by_cases b : gpoly Γ (ms 0 0) (a + η 0) = cube (fix U (a + η 0) * fix M (a + η 0))
    · refine (E_le _ fun g => ind_mono fun _ => b).trans (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (le_trans (by simp [ind]) (ind_mono False.elim)))
    refine le_trans (E_mono _ fun g => ind_mono fun e => ?_) (sumcheck_sound n _ _ (Fin.tail η) _
      (fun g => Fin.tail (ms (Fin.cons a g))) (hU.fix _) (hM.fix _) b fun g g' i e =>
        hc _ _ _ fun j hj => by
          obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
          exacts [rfl, e j (Fin.succ_lt_succ_iff.mp hj)])
    have s : (Fin.consEquiv fun _ => F) (a, g) + η = Fin.cons (a + η 0) (g + Fin.tail η) := by
      funext j; refine Fin.cases rfl (fun j => rfl) j
    rw [s] at e
    simpa [gamEnd, List.ofFn_succ, m0, fix, Fin.tail_def, Fin.consEquiv] using e

theorem Inst.rbr {F κ : Type} [Field F] [Finite F] [Fintype κ] (S : Inst F κ) [Nonempty S.L] {Δ : ℕ}
    (hI : S.I.Nonempty) (ht : 1 ≤ S.t) (hΔ : 3 * Δ + S.lam1 ≤ S.L.card) :
    RBR S.Rel S.Acc (fun _ => S.Ext Δ) fun i => if i = 0 then
      max ((Δ + 1 : ℝ) / (Nat.card F - 1)) (S.nM / Nat.card F) else (1 - (Δ + 1) / S.L.card) ^ S.t := by
  obtain ⟨B₁, B₂, h1, h2, h3⟩ := S.bad_event_bounds hI ht hΔ
  refine ⟨fun x tr mv => tr.casesOn (B₁ x mv.2) fun e _ => B₂ e.1.2 e.2 mv.1.1, fun x tr mv => ?_, ?_⟩
  · cases tr with
    | nil => exact h1 _ _
    | cons e tr => exact h2 _ _ _
  · rintro x _ ⟨e₁, e₂, rfl, a⟩ ⟨b₂, b₁, -⟩
    obtain ⟨ŵ, d, r⟩ := h3 x _ _ _ _ a b₁ b₂
    have : Classical.epsilon (S.Decodes Δ e₁.1.2) = ŵ := S.decodes_unique (by
      have := hI.card_pos; unfold Inst.lam1 Inst.lam0 at *; omega) (Classical.epsilon_spec ⟨ŵ, d⟩) d
    rw [← this] at r; exact r

theorem hvzk_pwi {X W Ω Msg C J A : Type} [Finite C] [Nonempty C] (I : IOP X W Ω Msg C J A)
    (Sim : X → Law (View Msg C)) (h : ∀ x w, I.R x w → ((unif (Fin I.n → C)).bind fun c =>
      (I.coins x w).map fun r => (fed (I.msg x w r) (List.ofFn c), List.ofFn c)) = Sim x) :
    I.PWI fun _ _ => True := by
  rintro x w w' ⟨m, c⟩ hw hw' hc -
  obtain ⟨c, rfl⟩ : ∃ c' : Fin I.n → C, List.ofFn c' = c :=
    ⟨fun i => c.get (i.cast hc.symm), List.ext_get (by simpa using hc.symm) (by simp)⟩
  have e : ∀ w, I.R x w → (Sim x).w (m, List.ofFn c)
      = (unif (Fin I.n → C)).w c * I.p x w (m, List.ofFn c) := fun w hw => by
    rw [← h x w hw, w_bind, ← E_ind _ c fun _ => I.p x w (m, List.ofFn c)]
    refine E_congr _ fun c' => ?_
    rw [w_map]
    by_cases q : c' = c
    · simp [q, IOP.p]
    · simp [q, Pr, List.ofFn_inj]
  have := (e w hw).symm.trans (e w' hw')
  exact mul_left_cancel₀ (by rw [w_unif]; exact inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) this
end Reproofs

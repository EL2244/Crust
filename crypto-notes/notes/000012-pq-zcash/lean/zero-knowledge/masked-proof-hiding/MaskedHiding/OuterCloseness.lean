import MaskedHiding.CompiledProverDefs
import Reproof.Divergences
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

section tab
variable {X Y : Type}
def pw (Q : Finset X) (g O : X → Y) : X → Y := fun x => if x ∈ Q then g x else O x

theorem E_upd [Finite X] [Finite Y] [Nonempty Y] (x : X) (F : (X → Y) → ℝ) :
    (unif (X → Y)).E F = (unif Y).E fun y => (unif (X → Y)).E fun O => F (Function.update O x y) := by
  have e : Function.Injective fun p : Y × (X → Y) => (p.2 x, Function.update p.2 x p.1) :=
    Function.LeftInverse.injective (g := fun p : Y × (X → Y) => (p.2 x, Function.update p.2 x p.1))
      fun p => by simp
  have := E_unif_inj e (fun p => F p.2)
  rw [E_unif_prod, E_unif_prod] at this
  simpa using this.symm

theorem upd_pw (Q : Finset X) (g O : X → Y) (x : X) (y : Y) :
    Function.update (pw Q g O) x y = pw (insert x Q) (Function.update g x y) O := by
  funext z; by_cases h : z = x
  · subst h; simp [pw]
  · simp [pw, h]

theorem pw_upd {Q : Finset X} (g O : X → Y) {x : X} (hx : x ∉ Q) (y : Y) :
    pw Q g (Function.update O x y) = pw (insert x Q) (Function.update g x y) O := by
  funext z; by_cases h : z = x
  · subst h; simp [pw, hx]
  · simp [pw, h]

theorem pw_ins (Q : Finset X) (g O : X → Y) (x : X) (y : Y) :
    pw (insert x Q) (Function.update g x y) O x = y := by simp [pw]

theorem E_pw [Finite X] [Finite Y] [Nonempty Y] {Q : Finset X} (g : X → Y) {x : X} (hx : x ∉ Q)
    (F : (X → Y) → ℝ) : ((unif (X → Y)).E fun O => F (pw Q g O))
      = (unif Y).E fun y => (unif (X → Y)).E fun O => F (pw (insert x Q) (Function.update g x y) O) := by
  rw [E_upd x]; simp only [pw_upd g _ hx]

theorem reveal [Finite X] [Finite Y] [Nonempty Y] (Q : Finset X) (g : X → Y) (x : X) :
    ∃ ν : Law Y, ∀ F : (X → Y) → ℝ, ((unif (X → Y)).E fun O => F (pw Q g O))
      = ν.E fun y => (unif (X → Y)).E fun O => F (pw (insert x Q) (Function.update g x y) O) := by
  by_cases hx : x ∈ Q
  · exact ⟨ret (g x), fun F => by simp [insert_eq_of_mem hx]⟩
  · exact ⟨unif Y, E_pw g hx⟩

theorem pw_empty (g O : X → Y) : pw ∅ g O = O := by funext z; simp [pw]
end tab

theorem E_sub_le {α : Type} (μ : Law α) {f g : α → ℝ} {b : ℝ} (h : ∀ a, f a - g a ≤ b) :
    μ.E f - μ.E g ≤ b := by rw [← E_sub]; exact E_le _ h

namespace Adv
variable {Pt Val Rq Rc Out σ σ' : Type}
theorem play_done (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (o : Out) (s) (f : Out → ℝ) :
    (play rd O (done o) s).E f = f o := by simp [play, playS]
theorem play_call (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (x) (k : Val → Adv Pt Val Rq Rc Out) (s) :
    play rd O (call x k) s = play rd O (k (rd s x)) s := rfl
theorem play_req (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (q) (k : Rc → Adv Pt Val Rq Rc Out) (s) :
    play rd O (req q k) s = (O s q).bind fun a => play rd O (k a.1) a.2 :=
  ext_E fun f => by simp [play, playS]

theorem play_dv (rd : σ → Pt → Val) {O O' : σ → Rq → Law (Rc × σ)} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ s q, DV (O s q) (O' s q) ε) (A : Adv Pt Val Rq Rc Out) :
    ∀ (n : ℕ) s, A.Reqs n → DV (A.play rd O s) (A.play rd O' s) (n * ε) := by
  induction A with
  | done o => intro n s _; exact (DV.refl _).mono (by positivity)
  | call x k ih => intro n s hn; exact ih _ n s (hn _)
  | req q k ih =>
    intro n s hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; omega⟩
    rw [play_req, play_req]
    exact ((h s q).bind (e := fun _ => n * ε) fun a _ => ih _ n _ (hn.2 _)).mono (by simp; linarith)

theorem play_map {rd : σ → Pt → Val} {O : σ → Rq → Law (Rc × σ)} {rd' : σ' → Pt → Val}
    {O' : σ' → Rq → Law (Rc × σ')} (h : σ → σ') (hr : ∀ s, rd' (h s) = rd s)
    (hO : ∀ s q, O' (h s) q = (O s q).map fun a => (a.1, h a.2)) (A : Adv Pt Val Rq Rc Out) :
    ∀ s, A.play rd' O' (h s) = A.play rd O s := by
  induction A with
  | done o => intro s; exact ext_E fun f => by simp [play_done]
  | call x k ih => intro s; rw [play_call, play_call, hr, ih]
  | req q k ih =>
    intro s; rw [play_req, play_req, hO]
    exact ext_E fun f => by simp [ih]
end Adv

section outer
variable {X Y Sn Λ P0 Nn Val Rq Rc Out : Type} [Finite X] [Finite Y] [Nonempty Y]
/-- at most T points of each class -/
def Sm (cls : X → Sn) (Q : Finset X) (T : ℕ) : Prop := ∀ j, (Q.filter fun x => cls x = j).card ≤ T
omit [Finite X] in
theorem Sm.ins {cls : X → Sn} {Q : Finset X} {T : ℕ} (h : Sm cls Q T) (x : X) : Sm cls (insert x Q) (T + 1) := by
  intro j; rw [filter_insert]; split_ifs
  · exact (card_insert_le _ _).trans (by have := h j; omega)
  · have := h j; omega

def Close (cls : X → Sn) (Jv : Λ → Finset X → Prop) (K0 K1 : (X → Y) × Λ → Law (Rc × (X → Y) × Λ))
    (ε : ℝ) : Prop :=
  ∀ (Q : Finset X) g L (T : ℕ) (F0 F1 : Rc × (X → Y) × Λ → ℝ) (b : ℝ), Sm cls Q T → Jv L Q →
    (∀ a, F0 a ≤ 1) → (∀ a, 0 ≤ F1 a) → 0 ≤ b →
    (∀ r Q' g' L', Sm cls Q' (T + 1) → Jv L' Q' →
      ((unif (X → Y)).E fun O => F0 (r, pw Q' g' O, L')) - ((unif (X → Y)).E fun O => F1 (r, pw Q' g' O, L')) ≤ b) →
    ((unif (X → Y)).E fun O => (K0 (pw Q g O, L)).E F0) - ((unif (X → Y)).E fun O => (K1 (pw Q g O, L)).E F1)
      ≤ b + T * ε

def rdO (H0 : P0 → Val) (v : Λ → X → Y → Nn → Val) (s : (X → Y) × Λ) : P0 ⊕ X × Nn → Val
  | .inl p => H0 p
  | .inr (x, ν) => v s.2 x (s.1 x) ν

theorem outer {cls : X → Sn} {Jv : Λ → Finset X → Prop} (hJ : ∀ L Q x, Jv L Q → Jv L (insert x Q))
    {K0 K1 : (X → Y) × Λ → Rq → Law (Rc × (X → Y) × Λ)} {ε : ℝ} (h0 : 0 ≤ ε)
    (hK : ∀ q, Close cls Jv (fun s => K0 s q) (fun s => K1 s q) ε) (H0 : P0 → Val)
    (v : Λ → X → Y → Nn → Val) (f : Out → ℝ) (f0 : ∀ o, 0 ≤ f o) (f1 : ∀ o, f o ≤ 1) (C N : ℕ)
    (A : Adv (P0 ⊕ X × Nn) Val Rq Rc Out) : ∀ (n c r : ℕ) Q g L, A.Reqs n → A.Early C c →
      Sm cls Q (c + r) → r + n ≤ N → Jv L Q →
      ((unif (X → Y)).E fun O => (A.play (rdO H0 v) K0 (pw Q g O, L)).E f)
        - ((unif (X → Y)).E fun O => (A.play (rdO H0 v) K1 (pw Q g O, L)).E f) ≤ n * ((C + N) * ε) := by
  induction A with
  | done o => intro n c r Q g L _ _ _ _ _; simp only [Adv.play_done, sub_self]; positivity
  | call p k ih =>
    intro n c r Q g L hn hc hQ hr hL
    simp only [Adv.play_call]
    rcases p with p | ⟨x, ν⟩
    · exact ih _ n (c + 1) r Q g L (hn _) (hc _) (fun j => by have := hQ j; omega) hr hL
    · obtain ⟨μ, hμ⟩ := reveal Q g x
      rw [hμ fun O => ((k (rdO H0 v (O, L) (.inr (x, ν)))).play (rdO H0 v) K0 (O, L)).E f,
        hμ fun O => ((k (rdO H0 v (O, L) (.inr (x, ν)))).play (rdO H0 v) K1 (O, L)).E f]
      refine E_sub_le _ fun y => ?_
      simp only [rdO, pw_ins]
      exact ih _ n (c + 1) r _ _ L (hn _) (hc _) (fun j => by have := hQ.ins x j; omega) hr (hJ _ _ _ hL)
  | req q k ih =>
    intro n c r Q g L hn hc hQ hr hL
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.1; omega⟩
    simp only [Adv.play_req, E_bind]
    refine (hK q Q g L (c + r) (fun a => ((k a.1).play (rdO H0 v) K0 a.2).E f)
      (fun a => ((k a.1).play (rdO H0 v) K1 a.2).E f) (n * ((C + N) * ε)) hQ hL (fun a => E_le _ f1) (fun a => E_nonneg _ f0)
      (by positivity) fun r' Q' g' L' hQ' hL' =>
        ih r' n c (r + 1) Q' g' L' (hn.2 _) (hc.2 _) hQ' (by omega) hL').trans ?_
    have : ((c + r : ℕ) : ℝ) ≤ C + N := by have := hc.1; exact_mod_cast (by omega : c + r ≤ C + N)
    have := mul_le_mul_of_nonneg_right this h0
    push_cast at *; linarith

theorem outer_SD {cls : X → Sn} {Jv : Λ → Finset X → Prop} (hJ : ∀ L Q x, Jv L Q → Jv L (insert x Q))
    {K0 K1 : (X → Y) × Λ → Rq → Law (Rc × (X → Y) × Λ)} {ε : ℝ} (h0 : 0 ≤ ε)
    (hK : ∀ q, Close cls Jv (fun s => K0 s q) (fun s => K1 s q) ε) (H0 : P0 → Val)
    (v : Λ → X → Y → Nn → Val) (f : Out → ℝ) (f0 : ∀ o, 0 ≤ f o) (f1 : ∀ o, f o ≤ 1) {C N : ℕ}
    (A : Adv (P0 ⊕ X × Nn) Val Rq Rc Out) (hN : A.Reqs N) (hC : A.Early C 0) (L) (hL : Jv L ∅) :
    |((unif (X → Y)).E fun O => (A.play (rdO H0 v) K0 (O, L)).E f)
        - ((unif (X → Y)).E fun O => (A.play (rdO H0 v) K1 (O, L)).E f)| ≤ N * ((C + N) * ε) := by
  have g : X → Y := fun _ => Classical.arbitrary Y
  have a := outer hJ h0 hK H0 v f f0 f1 C N A N 0 0 ∅ g L hN hC (fun j => by simp) (by omega) hL
  have b := outer hJ h0 hK H0 v (fun o => 1 - f o) (fun o => by linarith [f1 o]) (fun o => by linarith [f0 o])
    C N A N 0 0 ∅ g L hN hC (fun j => by simp) (by omega) hL
  simp only [pw_empty, E_sub, E_const] at a b
  rw [abs_le]; constructor <;> linarith
end outer
end MaskedHiding

import MaskedHiding.FreshLinePatch
import Reproof.FreezingAndKeyedLeaf
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

section close
variable {X Y Sn Λ An Rc Δ : Type} [Finite X] [Finite Y] [Nonempty Y] [Finite Sn]
theorem close_loop {cls : X → Sn} {Jv : Λ → Finset X → Prop} {fr : ℕ → Prop}
    {W0 W1 : Λ → List An → X → Y → Λ × Option An} {num : ℕ → Sn} {n : ℕ}
    (hnum : ∀ i < n, ∀ j < n, num i = num j → i = j)
    (hW : ∀ L Q as x l, Jv L Q → (fr as.length → x ∉ Q) → W1 L as x l = W0 L as x l)
    (hJ : ∀ L Q as x l, Jv L Q → Jv (W0 L as x l).1 (insert x Q))
    (D : Law Δ) (p : Δ → List An → X) (hp : ∀ u as, cls (p u as) = num as.length) (ok : List An → Prop)
    (post : Δ → List An × Option An → Rc) {ε : ℝ}
    (hbad : ∀ Q (T : ℕ) s, Sm cls Q T → ((unif (Sn → Y)).E fun ρ => D.E fun u =>
      acc (fun t as => G1 cls fr W1 ρ t as (p u as)) ok
        (fun as => if fr as.length ∧ p u as ∈ Q then 1 else 0) n s []) ≤ T * ε) :
    Close cls Jv
      (fun s => D.map fun u => (fun r => (post u r.2, r.1)) (loop (fun t as => G0 W0 t as (p u as)) ok n s []))
      (fun s => (unif (Sn → Y)).bind fun ρ => D.map fun u =>
        (fun r => (post u r.2, r.1)) (loop (fun t as => G1 cls fr W1 ρ t as (p u as)) ok n s [])) ε := by
  intro Q g L T F0 F1 b hQ hL f0 f1 b0 hb
  simp only [E_map, E_bind]
  have h : Sn → Y := fun _ => Classical.arbitrary Y
  have a := D.E_mono fun u => inner hnum hW hJ (p u) (hp u) ok Q T hQ (fun r => F0 (post u r.2, r.1))
    (fun r => F1 (post u r.2, r.1)) b (fun _ => f0 _) (fun _ => f1 _) b0
    (fun r Q' g' L' h1 h2 => hb (post u r) Q' g' L' h1 h2) n [] Q g ∅ h L (by simp) (fun x hx => Or.inl hx)
    (fun j => by have := hQ j; omega) (by simp) hL
  simp only [pw_empty, E_add, E_const] at a
  have sw : ∀ Φ : Δ → (Sn → Y) → (X → Y) → ℝ,
      (D.E fun u => (unif (Sn → Y)).E fun ρ => (unif (X → Y)).E fun O => Φ u ρ O)
      = (unif (X → Y)).E fun O => (unif (Sn → Y)).E fun ρ => D.E fun u => Φ u ρ O := fun Φ => by
    rw [E_comm D, E_comm (unif (X → Y))]
    exact E_congr _ fun ρ => E_comm _ _ _
  rw [sw, sw, E_comm D] at a
  have c := (unif (X → Y)).E_le fun O => hbad Q T (pw Q g O, L) hQ
  linarith

omit [Finite Sn] in
theorem Close.bind {cls : X → Sn} {Jv : Λ → Finset X → Prop} (ν : Law Δ)
    {K0 K1 : Δ → (X → Y) × Λ → Law (Rc × (X → Y) × Λ)} {ε : ℝ} (h : ∀ u, Close cls Jv (K0 u) (K1 u) ε) :
    Close cls Jv (fun s => ν.bind fun u => K0 u s) (fun s => ν.bind fun u => K1 u s) ε := by
  intro Q g L T F0 F1 b hQ hL f0 f1 b0 hb
  simp only [E_bind]
  rw [E_comm _ ν, E_comm _ ν]
  exact E_sub_le _ fun u => h u Q g L T F0 F1 b hQ hL f0 f1 b0 hb
end close

variable {W Ω Msg Val Nn Sn St Wd J A V Z Rc τ τ' : Type} [AddCommGroup A] [AddCommGroup V]
  [LinearOrder Nn] (I : Iop W Ω Msg Val Nn Sn St J A V) (K : Hsh Msg Val Nn St Wd J A V Z Rc)

theorem exe_congr (vs : List Val → List Msg) (T d) {sh sh' : List Msg → J → Option V}
    (h : ∀ cs, sh (vs cs) = sh' (vs cs)) (G) (t : τ) : exe I K vs T d sh G t = exe I K vs T d sh' G t := by
  simp only [exe, pt, h]

theorem exe_map (vs : List Val → List Msg) (T d sh) (h : τ → τ') {G G'}
    (hG : ∀ t as (x : St × Wd × Sn), as.length < I.n → x.2.2 = I.num as.length →
      G' (h t) as x = (h (G t as x).1, (G t as x).2)) (t : τ) :
    exe I K vs T d sh G' (h t) = ((exe I K vs T d sh G t).1, h (exe I K vs T d sh G t).2) := by
  have := loop_map (F := fun t as => G t as (pt I K T d sh (vs (as.map Prod.snd)) as))
    (F' := fun t as => G' t as (pt I K T d sh (vs (as.map Prod.snd)) as)) h
    (fun as => I.go (as.map Prod.snd)) I.n (fun t as hl => hG t as _ hl rfl) I.n t [] (by simp)
  simp only [exe, this]

variable [Fintype J] [Fintype A]
def itab (T : V →+ A) (j : J) : Law (Z × (A → V)) :=
  (meanLaw I.salt (K.h j)).bind fun d =>
    (Law.pi fun u => I.salt.cond (fun s => K.h j (u + T s, s)) d).map fun σ => (d, σ)
def zpub : Law ((V →+ A) × (J → Z × (A → V))) :=
  I.key.bind fun T => (Law.pi (itab I K T)).map fun ξ => (T, ξ)
def ish (ξ : J → Z × (A → V)) : List Msg → J → Option V := fun ms j => (I.opens ms j).map (ξ j).2
def Dl (P : Prover Ω Msg Val J A) := (zpub I K).bind fun u => P.mask.map fun ω => (u, ω)
/-- the ideal attempt: digests are drawn apart from the masks -/
def iatt (P : Prover Ω Msg Val J A) (G : τ → List (Nn × Val) → St × Wd × Sn → τ × Option (Nn × Val))
    (t : τ) : Law (Rc × τ) :=
  (Dl I K P).map fun u => exe I K (P.view u.2) u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) G t

omit [Fintype J] [LinearOrder Nn] in
theorem iseal_dv (T : V →+ A) (j : J) (u : A) :
    DV (I.salt.map fun s => (K.h j (u + T s, s), s)) ((itab I K T j).map fun t => (t.1, t.2 u))
    (chi2 (leafLaw I.salt (K.h j) T u) (meanLaw I.salt (K.h j))) := by
  have e : ((itab I K T j).map fun t => (t.1, t.2 u)) = (meanLaw I.salt (K.h j)).bind fun d =>
      (I.salt.cond (fun s => K.h j (u + T s, s)) d).map fun s => (d, s) := by
    refine ext_E fun f => ?_
    simp only [itab, E_map, E_bind]
    exact E_congr _ fun d => E_pi_coord (A := fun _ => V)
      (fun u => I.salt.cond (fun s => K.h j (u + T s, s)) d) u fun s => f (d, s)
  rw [e, disint]
  exact (DV.of_chi2 (leaf_ac _ _ T u)).bindL _

theorem att_dv [Finite Z] {m : ℝ} (hk : Universal I.key) (hm : ∀ s, I.salt.w s ≤ m)
    {P : Prover Ω Msg Val J A} (hP : I.Cols P) (G) (t : τ) :
    DV (attempt I K P G t) (iatt I K P G t) (Fintype.card J * (Nat.card Z * m)) := by
  let post := fun T ω (cell : J → Z × V) => exe I K (P.view ω) T (fun j => (cell j).1)
    (fun ms j => (I.opens ms j).map fun _ => (cell j).2) G t
  have e1 : attempt I K P G t = I.key.bind fun T => P.mask.bind fun ω =>
      (Law.pi fun j => I.salt.map fun s => (K.h j (P.col ω j + T s, s), s)).map (post T ω) := by
    refine ext_E fun f => ?_
    simp only [attempt, pi_map, E_bind, E_map]; rfl
  have e2 : iatt I K P G t = I.key.bind fun T => P.mask.bind fun ω =>
      (Law.pi fun j => (itab I K T j).map fun t => (t.1, t.2 (P.col ω j))).map (post T ω) := by
    refine ext_E fun f => ?_
    simp only [iatt, Dl, zpub, pi_map, E_bind, E_map]
    refine E_congr _ fun T => ?_
    rw [E_comm]
    refine E_congr _ fun ω => E_congr _ fun ξ => congrArg f (exe_congr I K _ _ _ (fun cs => ?_) _ _)
    funext j
    simp only [ish]
    rcases e : I.opens (P.view ω cs) j with _ | a
    · rfl
    · simp [hP.2 ω cs j a e]
  rw [e1, e2]
  refine (DV.bindR _ fun T _ => DV.bindR _ fun ω _ =>
    (DV.pi fun j => iseal_dv I K T j (P.col ω j)).map _).mono ?_
  simp only [E_sum]
  refine (sum_le_card_nsmul _ _ _ fun j _ => le_trans (le_of_eq ?_)
    (leaf_hiding_chi2 hk I.salt (K.h j) hm)).trans (by simp)
  refine E_congr _ fun T => ?_
  rw [← hP.1 j, E_map]

theorem iatt_map (P : Prover Ω Msg Val J A) (h : τ → τ') {G G'}
    (hG : ∀ t as (x : St × Wd × Sn), as.length < I.n → x.2.2 = I.num as.length →
      G' (h t) as x = (h (G t as x).1, (G t as x).2)) (t : τ) :
    iatt I K P G' (h t) = (iatt I K P G t).map fun a => (a.1, h a.2) :=
  ext_E fun f => by simp only [iatt, E_map, exe_map I K _ _ _ _ h hG]

theorem iatt_law (P P' : Prover Ω Msg Val J A) (Inv : List Val → Prop) (h0 : Inv []) (G)
    (hI : ∀ (t : τ) as x a, Inv (as.map Prod.snd) → (G t as x).2 = some a → I.go ((a :: as).map Prod.snd) →
      Inv ((a :: as).map Prod.snd))
    (h : ∀ cs, Inv cs → cs.length ≤ I.n →
      P.mask.map (fun ω => P.view ω cs) = P'.mask.map fun ω => P'.view ω cs) (t : τ) :
    iatt I K P G t = iatt I K P' G t := by
  have key : ∀ P P' : Prover Ω Msg Val J A, (∀ cs, Inv cs → cs.length ≤ I.n →
      P.mask.map (fun ω => P.view ω cs) = P'.mask.map fun ω => P'.view ω cs) →
      ∀ f, (iatt I K P G t).E f ≤ (iatt I K P' G t).E f := fun P P' h f => by
    simp only [iatt, Dl, E_map, E_bind]
    refine E_mono _ fun u => ?_
    exact trace_le P.mask P'.mask (fun ω as => P.view ω (as.map Prod.snd))
      (fun ω as => P'.view ω (as.map Prod.snd)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun t ms as => G t as (pt I K u.1 (fun j => (u.2 j).1) (ish I u.2) ms as))
      (fun as => I.go (as.map Prod.snd)) (fun as => Inv (as.map Prod.snd)) I.n
      (fun t b as a => hI t as _ a)
      (fun as hi hl Gf => by
        have := congrArg (fun μ => μ.E Gf) (h _ hi (by simpa using hl)); simpa only [E_map] using this)
      I.n t [] (fun _ r ms => f (K.out (u.1, fun j => (u.2 j).1, ms, r.2.1, r.2.2, ish I u.2 ms), r.1))
      h0 (by simp)
  exact ext_E fun f => le_antisymm (key P P' h f) (key P' P (fun cs a b => (h cs a b).symm) f)
end MaskedHiding

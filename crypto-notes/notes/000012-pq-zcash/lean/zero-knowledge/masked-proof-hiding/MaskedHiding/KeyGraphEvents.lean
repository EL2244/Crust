import MaskedHiding.ReachedPoints
import MaskedHiding.FineLeafTop
import MaskedHiding.QuantumRealIdealDefs
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

section gen
variable {B X Y Sn Λ An Rc Δ : Type} [Fintype B] [Fintype X] [Fintype Y] [Nonempty Y] [Finite Sn]
  {cls : X → Sn} {num : ℕ → Sn} {n : ℕ} (D : Law Δ) (Wf : Λ → List An → X → Y → Λ × Option An)
  (ok : List An → Prop) (p : Δ → List An → X) (post : Δ → List An × Option An → Rc)

def KG (cls : X → Sn) (n : ℕ) (fr : ℕ → Prop) (s : (X → Y) × Λ) : Law (Rc × (X → Y) × Λ) :=
  (unif (Sn → Y)).bind fun ρ => D.map fun u =>
    (fun r => (post u r.2, r.1)) (loop (fun t as => G1 cls fr Wf ρ t as (p u as)) ok n s [])

omit [Fintype Y] in
theorem E_at [Finite Y] (a : Sn) (F : Y → ℝ) : ((unif (Sn → Y)).E fun ρ => F (ρ a)) = (unif Y).E F := by
  rw [E_upd a]; simp

variable (hnum : ∀ i < n, ∀ j < n, num i = num j → i = j) (hp : ∀ u as, cls (p u as) = num as.length)
include hnum hp
omit [Fintype X] in
theorem KG_one (i : ℕ) (O L F) : (KG D Wf ok p post cls n (fun j => j = i) (O, L)).E F
    = D.E fun u => (unif Y).E fun y => (fun O' => F (post u (loop (FO Wf (p u) O') ok n L []).2, O',
      (loop (FO Wf (p u) O') ok n L []).1)) (up (xi Wf ok (p u) n L i) O y) := by
  simp only [KG, E_bind, E_map]
  rw [E_comm]
  refine E_congr _ fun u => ?_
  rw [← E_at (Y := Y) (num i)]
  refine E_congr _ fun ρ => ?_
  rw [peel Wf ok (p u) hnum (hp u) (fr := fun j => j = i) (fr' := fun _ => False) (i := i) rfl (fun j h => h.ne) (by simp) ρ O n L []
    (by simp) (by simp), G1_none Wf ok (p u) (fun _ => id)]
  rfl

theorem qA {Jv : Λ → Prop} (hJ : ∀ u L as l, Jv L → Jv (Wf L as (p u as) l).1) {i : ℕ} (hi : i < n) {ε : ℝ}
    (h0 : 0 ≤ ε) (hm : ∀ O L x, (D.E fun u => if xi Wf ok (p u) n L i O = some x then 1 else 0) ≤ ε) :
    QClose B cls Jv (KG D Wf ok p post cls n fun _ => False) (KG D Wf ok p post cls n fun j => j = i) ε := by
  have z : ∀ u L O y, up (xi Wf ok (p u) n L n) O y = O := fun u L O y => by rw [up, xi_n]; rfl
  refine qclose_two h0 D (fun u L O => (fun r => (post u r.2, r.1)) (loop (FO Wf (p u) O) ok n L []))
    (fun u L => xi Wf ok (p u) n L n) (fun u L => xi Wf ok (p u) n L i) (num i)
    (fun u L => two_loop Wf ok (p u) hnum (hp u) (fun r => (post u r.2, r.1)) L (Or.inr rfl) hi)
    (fun u L O x h => rch_cls ok (p u) (hp u) h)
    (fun u L O h => zloop_inv ok Jv (fun t as => hJ u t as _) n L [] h)
    (fun O L F _ => ?_) (fun O L F _ => ?_) fun O L x _ => ?_
  · simp only [KG, E_bind, E_map, G1_none Wf ok _ (fr := fun _ => False) (fun _ => id), z, E_const]
  · simp only [KG_one D Wf ok p post hnum hp, z, E_const]
  · simp only [z, E_const]; exact hm O L x

theorem qB {Jv : Λ → Prop} (hJ : ∀ u L as l, Jv L → Jv (Wf L as (p u as) l).1) {i : ℕ} (hi : i + 1 < n) {ε : ℝ}
    (h0 : 0 ≤ ε) (c : X → Y → Prop)
    (hc : ∀ u L as y a, as.length = i → (Wf L as (p u as) y).2 = some a → c (p u (a :: as)) y)
    (hm : ∀ x, (unif Y).Pr (c x) ≤ ε) :
    QClose B cls Jv (KG D Wf ok p post cls n fun j => j = i)
      (KG D Wf ok p post cls n fun j => j = i ∨ j = i + 1) ε := by
  refine qclose_two h0 D (fun u L O => (fun r => (post u r.2, r.1)) (loop (FO Wf (p u) O) ok n L []))
    (fun u L => xi Wf ok (p u) n L i) (fun u L => xi Wf ok (p u) n L (i + 1)) (num (i + 1))
    (fun u L => two_loop Wf ok (p u) hnum (hp u) (fun r => (post u r.2, r.1)) L (Or.inl (by omega)) hi)
    (fun u L O x h => rch_cls ok (p u) (hp u) h)
    (fun u L O h => zloop_inv ok Jv (fun t as => hJ u t as _) n L [] h)
    (fun O L F _ => KG_one D Wf ok p post hnum hp i O L F) (fun O L F _ => ?_) fun O L x _ => ?_
  · simp only [KG, E_bind, E_map]
    rw [E_comm]
    refine E_congr _ fun u => ?_
    rw [E_upd (num i)]
    refine E_congr _ fun y0 => ?_
    rw [← E_at (Y := Y) (num (i + 1))]
    refine E_congr _ fun ρ => ?_
    have ne : num (i + 1) ≠ num i := fun e => by have := hnum _ hi _ (by omega) e; omega
    rw [peel Wf ok (p u) hnum (hp u) (fr := fun j => j = i ∨ j = i + 1) (fr' := fun j => j = i + 1) (i := i) (Or.inl rfl)
      (fun j h => by omega) (fun j => by omega)
      _ O n L [] (by simp) (by simp),
      peel Wf ok (p u) hnum (hp u) (fr := fun j => j = i + 1) (fr' := fun _ => False) (i := i + 1) rfl (fun j h => h.ne) (by simp) _ _ n L []
      (by simp) (by simp), G1_none Wf ok (p u) (fun _ => id), Function.update_self, Function.update_of_ne ne]
    rfl
  · refine E_le _ fun u => le_trans (E_mono _ fun y => ?_) (hm x)
    split_ifs with e e'
    · exact le_rfl
    · obtain ⟨L', l, a, h1, h2, h3, rfl⟩ := rch_succ _ _ _ (by simp) e
      have h4 : xi Wf ok (p u) n L i O = some (p u l) := (xi_up Wf ok (p u) hnum (hp u) L le_rfl O y).symm.trans h1
      refine absurd (hc u L' l y a h2 ?_) e'
      simpa [FO, up, h4] using h3
    · norm_num
    · exact le_rfl

omit hnum hp [Finite Sn] in
theorem QClose.bind {Jv : Λ → Prop} (ν : Law Δ) {K0 K1 : Δ → (X → Y) × Λ → Law (Rc × (X → Y) × Λ)} {ε : ℝ}
    (h : ∀ u, QClose B cls Jv (K0 u) (K1 u) ε) :
    QClose B cls Jv (fun s => ν.bind fun u => K0 u s) (fun s => ν.bind fun u => K1 u s) ε := by
  intro L T F0 F1 α β γ Φ Ψ hL hα z0 z1 hΦ hΨ hb
  simp only [E_bind]
  rw [E_comm _ ν, E_comm _ ν]
  exact E_sub_le _ fun u => h u L T F0 F1 α β γ Φ Ψ hL hα z0 z1 hΦ hΨ hb
omit hnum hp [Finite Sn] in
theorem QClose.left {Jv : Λ → Prop} {K0 K0' K1 : (X → Y) × Λ → Law (Rc × (X → Y) × Λ)} {ε : ℝ}
    (h : QClose B cls Jv K0 K1 ε) (e : ∀ O L, Jv L → K0' (O, L) = K0 (O, L)) : QClose B cls Jv K0' K1 ε := by
  intro L T F0 F1 α β γ Φ Ψ hL hα z0 z1 hΦ hΨ hb
  simp only [e _ _ hL]
  exact h L T F0 F1 α β γ Φ Ψ hL hα z0 z1 hΦ hΨ hb
end gen

variable {B W Ω Msg Val Nn Sn St Wd J A V Z Rc Λ : Type} [AddCommGroup A] [AddCommGroup V] [Fintype B]
  [LinearOrder Nn] (I : Iop W Ω Msg Val Nn Sn St J A V) (K : Hsh Msg Val Nn St Wd J A V Z Rc)
  [Fintype J] [Fintype A] [Finite Nn] [Finite Val] [Nonempty Val] [Finite Sn]
  [Fintype (St × Wd × Sn)] [Fintype (Nn → Val)]

def KI (P : Prover Ω Msg Val J A)
    (Wf : Λ → List (Nn × Val) → St × Wd × Sn → (Nn → Val) → Λ × Option (Nn × Val)) (fr : ℕ → Prop)
    (s : (St × Wd × Sn → Nn → Val) × Λ) :=
  (unif (Sn → Nn → Val)).bind fun ρ => iatt I K P (G1 (fun x => x.2.2) fr Wf ρ) s
abbrev pp (P : Prover Ω Msg Val J A) (u : ((V →+ A) × (J → Z × (A → V))) × Ω) (as : List (Nn × Val)) :=
  pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) (P.view u.2 (as.map Prod.snd)) as

theorem kA {m} (h : I.Hyp m) {i : ℕ} (hi : i < I.n) {δ : ℝ} (h0 : 0 ≤ δ) (hM : Mass I K i δ) {w} (hw : I.R w)
    (P : Prover Ω Msg Val J A) (Inv : List Val → Prop) (i0 : Inv []) (i1 : ∀ cs, Inv cs → I.InP cs)
    (Wf : Λ → List (Nn × Val) → St × Wd × Sn → (Nn → Val) → Λ × Option (Nn × Val))
    (hI : ∀ t as x l a, Inv (as.map Prod.snd) → (Wf t as x l).2 = some a → I.go ((a :: as).map Prod.snd) →
      Inv ((a :: as).map Prod.snd))
    (hl : ∀ cs, Inv cs → cs.length ≤ I.n →
      (I.P w).mask.map (fun ω => (I.P w).view ω cs) = P.mask.map fun ω => P.view ω cs)
    {Jv : Λ → Prop} (hJ : ∀ u L as l, Jv L → Jv (Wf L as (pp I K P u as) l).1) :
    QClose B (fun x => x.2.2) Jv (KI I K P Wf fun _ => False) (KI I K P Wf fun j => j = i) δ := by
  refine qA (Dl I K P) Wf (fun as => I.go (as.map Prod.snd)) (pp I K P)
    (fun u r => K.out (u.1.1, fun j => (u.1.2 j).1, P.view u.2 (r.1.map Prod.snd), r.1, r.2,
      ish I u.1.2 (P.view u.2 (r.1.map Prod.snd)))) h.num (fun _ _ => rfl) hJ hi h0 fun O L x => ?_
  have := bad_mass I K h0 hM hw P Inv i0 i1 (fun L as x => Wf L as x (O x)) (fun t as x a => hI t as x _ a) hl
    {x} 1 (fun j => (card_filter_le _ _).trans (by simp)) L
  rw [Nat.cast_one, one_mul] at this
  refine le_trans (E_mono _ fun u => ?_) this
  split_ifs with e
  · exact rch_acc _ _ _ i x _ (fun as => by split_ifs <;> norm_num)
      (fun as a b => if_pos ⟨a, mem_singleton.mpr b⟩) _ _ _ e
  · exact acc_nonneg _ _ (fun as => by split_ifs <;> norm_num) _ _ _

theorem kB {m} (h : I.Hyp m) {i : ℕ} (hi : i + 1 < I.n) {p : ℝ} (h0 : 0 ≤ p)
    (hp : ∀ cs y, cs.length = i → I.pass cs y) (hx : ∀ st, ((unif Val).Pr fun y => I.nxt y = st) ≤ p)
    (P : Prover Ω Msg Val J A)
    (Wf : Λ → List (Nn × Val) → St × Wd × Sn → (Nn → Val) → Λ × Option (Nn × Val))
    (hW : ∀ L as x l, as.length = i → (Wf L as x l).2 = I.search as l)
    {Jv : Λ → Prop} (hJ : ∀ u L as l, Jv L → Jv (Wf L as (pp I K P u as) l).1) :
    QClose B (fun x => x.2.2) Jv (KI I K P Wf fun j => j = i) (KI I K P Wf fun j => j = i ∨ j = i + 1) p := by
  refine qB (Dl I K P) Wf (fun as => I.go (as.map Prod.snd)) (pp I K P)
    (fun u r => K.out (u.1.1, fun j => (u.1.2 j).1, P.view u.2 (r.1.map Prod.snd), r.1, r.2,
      ish I u.1.2 (P.view u.2 (r.1.map Prod.snd)))) h.num (fun _ _ => rfl) hJ hi h0
    (fun x l => ∃ ν, first (I.cap i) = some ν ∧ I.nxt (l ν) = x.1) (fun u L as l a hl e => ?_) fun x => ?_
  · rw [hW _ _ _ _ hl, Iop.search, hl] at e
    have : (fun ν => I.cap i ν ∧ I.pass (as.map Prod.snd) (l ν)) = I.cap i := by
      funext ν; simp [hp (as.map Prod.snd) _ (by simpa using hl)]
    rw [this] at e
    obtain ⟨ν, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨ν, e', rfl⟩
  · rcases first (I.cap i) with _ | ν
    · simpa [Pr] using h0
    · refine le_trans (le_of_eq ?_) (hx x.1)
      unfold Pr
      rw [← E_at (Y := Val) ν]
      exact E_congr _ fun l => by simp

def JE {S : Type} (Emp : Wd → Prop) (L : St × Wd × Sn → Option S) : Prop := ∀ x, ¬ Emp x.2.1 → L x = none

theorem KR0_eq (w s) : KR0 I K w s = KI I K (I.P w) (WR I) (fun _ => False) s := by
  have : ∀ ρ : Sn → Nn → Val, G1 (fun x : St × Wd × Sn => x.2.2) (fun _ => False) (WR I) ρ = G0 (WR I) :=
    fun ρ => by funext t as x; simp [G1]
  simp only [KI, this, bind_const]; rfl

omit [Fintype J] [Fintype A] [Finite Nn] [Finite Val] [Nonempty Val] [Finite Sn]
  [Fintype (St × Wd × Sn)] [Fintype (Nn → Val)] in
theorem WS_je {X : Type} (E : X → Prop) (fr : ℕ → Prop) (y) (L : X → Option (Nn × Val)) (as x l)
    (hL : ∀ x, ¬ E x → L x = none) (h1 : as.length = I.s → E x) :
    (∀ z, ¬ E z → (WS I fr y L as x l).1 z = none) ∧
    ((fr as.length → as.length ≠ I.s → ¬ E x) → WS I fr y L as x l = I.simG y L as x l) := by
  refine ⟨fun z hz => ?_, fun h2 => ?_⟩
  · unfold WS Iop.simG
    by_cases e : z = x
    · subst e
      rw [if_neg fun c => hz (h1 c)]
      split_ifs <;> simp [hL z hz]
    · split_ifs <;> simp [Function.update_of_ne e, hL z hz]
  · unfold WS; split_ifs with c
    · by_cases e : as.length = I.s
      · simp [Iop.simG, e]
      · rw [← hL x (h2 c e), Function.update_eq_self]
    · rfl

theorem KS0_eq (Emp : Wd → Prop) (fr : ℕ → Prop)
    (h1 : ∀ y u as, as.length = I.s → Emp (pp I K (I.Ps y) u as).2.1)
    (h2 : ∀ y u as, fr as.length → as.length ≠ I.s → ¬ Emp (pp I K (I.Ps y) u as).2.1) (O L) (hL : JE Emp L) :
    KS0 I K (O, L) = I.star.bind fun y => KI I K (I.Ps y) (WS I fr y) (fun _ => False) (O, L) := by
  refine ext_E fun f => ?_
  have : ∀ y (ρ : Sn → Nn → Val), G1 (fun x : St × Wd × Sn => x.2.2) (fun _ => False) (WS I fr y) ρ
      = G0 (WS I fr y) := fun y ρ => by funext t as x; simp [G1]
  simp only [KS0, KI, this, E_bind, E_const, iatt, E_map]
  refine E_congr _ fun y => E_congr _ fun u => congrArg f ?_
  have := loop_congr (F' := fun t as => G0 (I.simG y) t as (pp I K (I.Ps y) u as))
    (F := fun t as => G0 (WS I fr y) t as (pp I K (I.Ps y) u as)) (fun as => I.go (as.map Prod.snd))
    (fun t _ => JE Emp t.2) (fun t as hi => by
      have := WS_je I (fun x : St × Wd × Sn => Emp x.2.1) fr y t.2 as (pp I K (I.Ps y) u as)
        (t.1 (pp I K (I.Ps y) u as)) hi (h1 y u as)
      exact ⟨by simp only [G0, this.2 (h2 y u as)], fun _ => this.1⟩) I.n (O, L) [] hL
  simp only [exe, this]
end MaskedHiding

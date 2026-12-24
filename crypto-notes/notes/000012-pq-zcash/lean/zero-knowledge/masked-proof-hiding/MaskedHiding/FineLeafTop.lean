import MaskedHiding.SearchPassMass
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {W Ω Msg Val Nn Sn St Wd J A V Z Rc τ : Type} [AddCommGroup A] [AddCommGroup V]
  [LinearOrder Nn] (I : Iop W Ω Msg Val Nn Sn St J A V) (K : Hsh Msg Val Nn St Wd J A V Z Rc)

def WR {X : Type} (t : Unit) (as : List (Nn × Val)) (_ : X) (l : Nn → Val) := (t, I.search as l)
def WS {X : Type} (fr : ℕ → Prop) (y : Val) (L : X → Option (Nn × Val)) (as : List (Nn × Val)) (x : X)
    (l : Nn → Val) := I.simG y (if fr as.length then Function.update L x none else L) as x l
def merge {X : Type} (s : (X → Nn → Val) × (X → Option (Nn × Val))) : (X → Nn → Val) × Unit :=
  (fun x => vw (s.2 x) (s.1 x), ())
def JS {X B : Type} (L : X → Option B) (Q : Finset X) : Prop := ∀ x ∉ Q, L x = none

theorem simG_inv {X : Type} (hps : ∀ cs, cs.length = I.s → I.pass cs = I.ps) {y} (hy : I.ps y)
    {L : X → Option (Nn × Val)} {as x l a}
    (hi : I.InP (as.map Prod.snd) ∧ I.Plan y (as.map Prod.snd)) (e : (I.simG y L as x l).2 = some a)
    (g : I.go ((a :: as).map Prod.snd)) :
    I.InP ((a :: as).map Prod.snd) ∧ I.Plan y ((a :: as).map Prod.snd) := by
  unfold Iop.simG at e
  split_ifs at e with c
  · obtain ⟨a', -, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨⟨hi.1, by rw [hps _ (by simpa using c)]; exact hy, g⟩, hi.2, fun _ => rfl⟩
  · exact ⟨⟨hi.1, search_pass I e, g⟩, hi.2, fun h => absurd (by simpa using h) c⟩

theorem WS_eq {X : Type} (fr : ℕ → Prop) (y : Val) (L : X → Option (Nn × Val)) (Q : Finset X) (as x l)
    (hL : JS L Q) (hx : fr as.length → x ∉ Q) : WS I fr y L as x l = I.simG y L as x l := by
  unfold WS; split_ifs with c
  · rw [← hL x (hx c), Function.update_eq_self]
  · rfl
theorem JS_step {X : Type} (y : Val) (L : X → Option (Nn × Val)) (Q : Finset X) (as x l)
    (hL : JS L Q) : JS (I.simG y L as x l).1 (insert x Q) := fun z hz => by
  rw [mem_insert, not_or] at hz
  unfold Iop.simG; split_ifs
  · simp only [Function.update_of_ne hz.1]; exact hL z hz.2
  · exact hL z hz.2

theorem merge_step {X : Type} (cls : X → Sn) (fr : ℕ → Prop) (hfr : fr I.s)
    (hps : ∀ cs, cs.length = I.s → I.pass cs = I.ps) {y} (hy : I.ps y) (ρ : Sn → Nn → Val)
    (t : (X → Nn → Val) × (X → Option (Nn × Val))) (as) (x : X) (hc : cls x = I.num I.s ↔ as.length = I.s) :
    G1 cls fr (WR I) (Function.update ρ (I.num I.s) (patch (I.cap I.s) I.ps y (ρ (I.num I.s)))) (merge t) as x
      = (merge (G1 cls fr (WS I fr y) ρ t as x).1, (G1 cls fr (WS I fr y) ρ t as x).2) := by
  by_cases c : as.length = I.s
  · have hp := hps (as.map Prod.snd) (by simpa using c)
    simp only [G1, G0, WR, WS, merge, Iop.simG, c, if_pos hfr, hc.mpr c, Function.update_self, if_true,
      Function.update_idem, Iop.search, hp, first_patch _ _ hy, Option.map_map]
    refine Prod.ext (Prod.ext (funext fun z => ?_) rfl) ?_
    · by_cases e : z = x
      · subst e; simp only [Function.update_self]; rfl
      · simp only [Function.update_of_ne e]
    · unfold patch
      rcases (first fun ν => I.cap I.s ν ∧ I.ps (ρ (I.num I.s) ν)) with _ | ν <;> simp [vw]
  · have c' : cls x ≠ I.num I.s := fun e => c (hc.mp e)
    by_cases f : fr as.length
    · simp only [G1, G0, WR, WS, merge, Iop.simG, if_neg c, if_pos f, Function.update_self,
        Function.update_of_ne c']
      refine Prod.ext (Prod.ext (funext fun z => ?_) rfl) rfl
      by_cases e : z = x
      · subst e; simp only [Function.update_self]; rfl
      · simp only [Function.update_of_ne e]
    · simp only [G1, G0, WR, WS, merge, Iop.simG, if_neg c, if_neg f]

variable [Fintype J] [Fintype A] [Finite Nn] [Finite Val] [Nonempty Val] [Finite Sn] [Finite St] [Finite Wd]

def KR0 (w : W) (s : (St × Wd × Sn → Nn → Val) × Unit) := iatt I K (I.P w) (G0 (WR I)) s
def KR1 (fr : ℕ → Prop) (w : W) (s : (St × Wd × Sn → Nn → Val) × Unit) :=
  (unif (Sn → Nn → Val)).bind fun ρ => iatt I K (I.P w) (G1 (fun x => x.2.2) fr (WR I) ρ) s
def KS0 (s : (St × Wd × Sn → Nn → Val) × (St × Wd × Sn → Option (Nn × Val))) :=
  I.star.bind fun y => iatt I K (I.Ps y) (G0 (I.simG y)) s
def KS1 (fr : ℕ → Prop) (s : (St × Wd × Sn → Nn → Val) × (St × Wd × Sn → Option (Nn × Val))) :=
  I.star.bind fun y => (unif (Sn → Nn → Val)).bind fun ρ =>
    iatt I K (I.Ps y) (G1 (fun x => x.2.2) fr (WS I fr y) ρ) s

omit [Finite St] [Finite Wd] in
theorem hop_merge {m} (h : I.Hyp m) (fr : ℕ → Prop) (hfr : fr I.s) {w} (hw : I.R w) (s) :
    KR1 I K fr w (merge s) = (KS1 I K fr s).map fun a => (a.1, merge a.2) := by
  refine ext_E fun f => ?_
  haveI : Nonempty {y // I.ps y} := ⟨I.y0⟩
  simp only [KR1, KS1, E_bind, E_map, Iop.star]
  rw [← E_patch (I.cap I.s) I.ps (I.num I.s)]
  refine E_congr _ fun y => E_congr _ fun ρ => ?_
  rw [iatt_map I K (I.P w) merge (G := G1 (fun x => x.2.2) fr (WS I fr y) ρ) fun t as x hl hx =>
    merge_step I _ fr hfr h.ps y.2 ρ t as x
      ⟨fun e => h.num _ hl _ h.lt (hx.symm.trans e), fun e => by rw [hx, e]⟩,
    iatt_law I K (I.P w) (I.Ps y) (fun cs => I.InP cs ∧ I.Plan y cs) ⟨trivial, trivial⟩
      (G1 (fun x => x.2.2) fr (WS I fr y) ρ) (fun t as x a hi e g => simG_inv I h.ps y.2 hi e g)
      (fun cs hi hl => h.law w y cs hw y.2 hi.1 hi.2 hl), E_map]

def ZBad {Λ : Type} (fr : ℕ → Prop) (P : Prover Ω Msg Val J A)
    (Wf : Λ → List (Nn × Val) → St × Wd × Sn → (Nn → Val) → Λ × Option (Nn × Val)) (ε : ℝ) : Prop :=
  ∀ Q (T : ℕ) s, Sm (fun x : St × Wd × Sn => x.2.2) Q T → ((unif (Sn → Nn → Val)).E fun ρ =>
    (Dl I K P).E fun u => acc (fun t as => G1 (fun x => x.2.2) fr Wf ρ t as
        (pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) (P.view u.2 (as.map Prod.snd)) as))
      (fun as => I.go (as.map Prod.snd)) (fun as => if fr as.length ∧
        pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) (P.view u.2 (as.map Prod.snd)) as ∈ Q then 1 else 0)
      I.n s []) ≤ T * ε

theorem closeR {m} (h : I.Hyp m) {fr w ε} (hb : ZBad I K fr (I.P w) (WR I) ε) :
    Close (fun x => x.2.2) (fun _ _ => True) (KR0 I K w) (KR1 I K fr w) ε :=
  close_loop (W0 := WR I) (W1 := WR I) h.num (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => trivial)
    (Dl I K (I.P w)) (fun u as =>
      pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) ((I.P w).view u.2 (as.map Prod.snd)) as)
    (fun _ _ => rfl) (fun as => I.go (as.map Prod.snd))
    (fun u r => K.out (u.1.1, fun j => (u.1.2 j).1, (I.P w).view u.2 (r.1.map Prod.snd), r.1, r.2,
      ish I u.1.2 ((I.P w).view u.2 (r.1.map Prod.snd)))) fun Q T s hQ => by convert hb Q T s hQ

theorem closeS {m} (h : I.Hyp m) {fr ε} (hb : ∀ y, I.ps y → ZBad I K fr (I.Ps y) (WS I fr y) ε) :
    Close (fun x => x.2.2) JS (KS0 I K) (KS1 I K fr) ε :=
  Close.bind I.star fun y => close_loop (W0 := I.simG y) (W1 := WS I fr y) h.num
    (WS_eq I fr y) (JS_step I y)
    (Dl I K (I.Ps y)) (fun u as =>
      pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) ((I.Ps y).view u.2 (as.map Prod.snd)) as)
    (fun _ _ => rfl) (fun as => I.go (as.map Prod.snd))
    (fun u r => K.out (u.1.1, fun j => (u.1.2 j).1, (I.Ps y).view u.2 (r.1.map Prod.snd), r.1, r.2,
      ish I u.1.2 ((I.Ps y).view u.2 (r.1.map Prod.snd)))) fun Q T s hQ => by convert hb y y.2 Q T s hQ

def Fine (ε : ℝ) : Prop := ∃ fr : ℕ → Prop, fr I.s ∧ ∀ w, I.R w →
  ZBad I K fr (I.P w) (WR I) ε ∧ ∀ y, I.ps y → ZBad I K fr (I.Ps y) (WS I fr y) ε

omit [Finite St] [Finite Wd] in
theorem fine_leaf {m δ} (h : I.Hyp m) (h0 : 0 ≤ δ) (hM : Mass I K I.s δ) : Fine I K δ := by
  refine ⟨fun i => i = I.s, rfl, fun w hw => ⟨fun Q T s hQ => E_le _ fun ρ => ?_,
    fun y hy Q T s hQ => E_le _ fun ρ => ?_⟩⟩
  · convert bad_mass I K h0 hM hw (I.P w) I.InP trivial (fun _ => id) (G1 (fun x => x.2.2) (fun i => i = I.s) (WR I) ρ)
      (fun t as x a hi e g => ⟨hi, search_pass I e, g⟩) (fun _ _ _ => rfl) Q T hQ s
  · convert bad_mass I K h0 hM hw (I.Ps y) (fun cs => I.InP cs ∧ I.Plan y cs) ⟨trivial, trivial⟩
      (fun _ => And.left) (G1 (fun x => x.2.2) (fun i => i = I.s) (WS I (fun i => i = I.s) y) ρ) (fun t as x a hi e g => simG_inv I h.ps hy hi e g)
      (fun cs hi hl => h.law w y cs hw hy hi.1 hi.2 hl) Q T hQ s

omit [Finite St] [Finite Wd] in
theorem fine_top {m δ p} (h : I.Hyp m) (h0 : 0 ≤ δ) (hM : MassTop I K δ p) : Fine I K (δ + p) := by
  obtain ⟨i, hi, hM, hp, hx⟩ := hM
  have sp : ∀ (n : ℕ) (c : Prop) {_ : Decidable ((n = i ∨ n = i + 1) ∧ c)} [Decidable c],
      (if (n = i ∨ n = i + 1) ∧ c then (1 : ℝ) else 0)
      = (if n = i ∧ c then 1 else 0) + if n = i + 1 ∧ c then 1 else 0 := fun n c _ _ => by
    by_cases c <;> by_cases a : n = i <;> by_cases b : n = i + 1 <;> simp_all
  refine ⟨fun j => j = i ∨ j = i + 1, Or.inr hi, fun w hw => ⟨fun Q T s hQ => ?_, fun y hy Q T s hQ => ?_⟩⟩
  · simp only [sp, acc_add, E_add, mul_add]
    refine add_le_add (E_le _ fun ρ => ?_) ?_
    · convert bad_mass I K h0 hM hw (I.P w) I.InP trivial (fun _ => id)
        (G1 (fun x => x.2.2) (fun j => j = i ∨ j = i + 1) (WR I) ρ)
        (fun t as x a hi e g => ⟨hi, search_pass I e, g⟩) (fun _ _ _ => rfl) Q T hQ s
    · convert bad_next I hp hx (Dl I K (I.P w)) (G1 (fun x => x.2.2) (fun j => j = i ∨ j = i + 1) (WR I))
        (fun ρ t as x e => by simp [G1, G0, WR, e]) (fun u as =>
          pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) ((I.P w).view u.2 (as.map Prod.snd)) as)
        (fun _ _ _ => rfl) (fun _ _ => rfl) _ Q T hQ s
  · simp only [sp, acc_add, E_add, mul_add]
    refine add_le_add (E_le _ fun ρ => ?_) ?_
    · convert bad_mass I K h0 hM hw (I.Ps y) (fun cs => I.InP cs ∧ I.Plan y cs) ⟨trivial, trivial⟩
        (fun _ => And.left) (G1 (fun x => x.2.2) (fun j => j = i ∨ j = i + 1) (WS I (fun j => j = i ∨ j = i + 1) y) ρ)
        (fun t as x a hi e g => simG_inv I h.ps hy hi e g)
        (fun cs hi hl => h.law w y cs hw hy hi.1 hi.2 hl) Q T hQ s
    · convert bad_next I hp hx (Dl I K (I.Ps y))
        (G1 (fun x => x.2.2) (fun j => j = i ∨ j = i + 1) (WS I (fun j => j = i ∨ j = i + 1) y))
        (fun ρ t as x e => by simp [G1, G0, WS, Iop.simG, e, hi, vw]) (fun u as =>
          pt I K u.1.1 (fun j => (u.1.2 j).1) (ish I u.1.2) ((I.Ps y).view u.2 (as.map Prod.snd)) as)
        (fun _ _ _ => rfl) (fun _ _ => rfl) _ Q T hQ s
end MaskedHiding

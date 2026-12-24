import MaskedHiding.InverseSearchPatch
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

theorem loop_inv2 {τ An : Type} {F : τ → List An → τ × Option An} (ok) (Inv : τ → List An → Prop) (Fin : τ → Prop)
    (h0 : ∀ t as, Inv t as → Fin t)
    (h : ∀ t as, Inv t as → Fin (F t as).1 ∧ ∀ a, Inv (F t as).1 (a :: as)) :
    ∀ k t as, Inv t as → Fin (loop F ok k t as).1
  | 0, _, _, hi => h0 _ _ hi
  | k + 1, t, as, hi => by
    simp only [loop]
    rcases (F t as).2 with _ | a
    · exact (h t as hi).1
    · simp only [Option.elim_some]; split_ifs
      · exact loop_inv2 ok Inv Fin h0 h k _ _ ((h t as hi).2 a)
      · exact (h t as hi).1

variable {B W Ω Msg Val Nn Sn St Wd J A V Z Rc P0 : Type} [AddCommGroup A] [AddCommGroup V] [Fintype B]
  [LinearOrder Nn] (I : Iop W Ω Msg Val Nn Sn St J A V) (K : Hsh Msg Val Nn St Wd J A V Z Rc)

def WL {X : Type} (t : (X → Option (Nn × Val)) × List X) (as : List (Nn × Val)) (x : X) (l : Nn → Val) :
    ((X → Option (Nn × Val)) × List X) × Option (Nn × Val) :=
  if as.length = I.s then ((Function.update t.1 x (I.search as l), x :: t.2), I.search as l)
  else (t, I.search as (vw (t.1 x) l))

section steps
variable {X : Type} (cls : X → Sn) (hps : ∀ cs, cs.length = I.s → I.pass cs = I.ps) (ρ : Sn → Nn → Val)
  (t : Src X Nn Val) (as : List (Nn × Val)) (x : X)
include hps
theorem search_s (c : as.length = I.s) (l) : I.search as l = srch (I.cap I.s) I.ps l := by
  simp only [Iop.search, srch, c, hps (as.map Prod.snd) (by simpa using c)]

theorem WL_s (c : as.length = I.s) : G1 cls (fun j => j = I.s) (WL I) ρ t as x
    = ((Function.update t.1 x (ρ (cls x)), Function.update t.2.1 x (srch (I.cap I.s) I.ps (ρ (cls x))),
      x :: t.2.2), srch (I.cap I.s) I.ps (ρ (cls x))) := by
  simp only [G1, G0, WL, c, if_true, Function.update_self, search_s I hps as c]
omit hps in
theorem WL_n (c : as.length ≠ I.s) : G1 cls (fun j => j = I.s) (WL I) ρ t as x
    = (t, I.search as (vw (t.2.1 x) (t.1 x))) := by
  simp only [G1, G0, WL, c, if_false]

theorem mg_step : G1 cls (fun j => j = I.s) (WR I) ρ (mg t) as x
    = (mg (G1 cls (fun j => j = I.s) (WL I) ρ t as x).1, (G1 cls (fun j => j = I.s) (WL I) ρ t as x).2) := by
  by_cases c : as.length = I.s
  · rw [WL_s I cls hps ρ t as x c]
    simp only [G1, G0, WR, c, if_true, Function.update_self, search_s I hps as c, mg]
    refine Prod.ext (Prod.ext (funext fun z => ?_) rfl) rfl
    by_cases e : z = x
    · subst e; simp only [Function.update_self, vw_srch]
    · simp only [Function.update_of_ne e]
  · rw [WL_n I cls ρ t as x c]
    simp only [G1, G0, WR, c, if_false, mg]

theorem um_step (w : {y // I.ps y}) (h : X → Option Val) (hc : as.length = I.s → cls x = I.num I.s) :
    G1 cls (fun j => j = I.s) (WS I (fun j => j = I.s) (oldv (I.cap I.s) I.ps w (ρ (I.num I.s))))
      (Function.update ρ (I.num I.s) (patch (I.cap I.s) I.ps w (ρ (I.num I.s)))) (um (t, mv t h w)) as x
    = ((fun t => um (t, mv t h w)) (G1 cls (fun j => j = I.s) (WL I) ρ t as x).1,
      (G1 cls (fun j => j = I.s) (WL I) ρ t as x).2) := by
  by_cases c : as.length = I.s
  · rw [WL_s I cls hps ρ t as x c]
    have k : (srch (I.cap I.s) I.ps (patch (I.cap I.s) I.ps w (ρ (I.num I.s)))).map
        (fun a => (a.1, (oldv (I.cap I.s) I.ps w (ρ (I.num I.s))).1)) = srch (I.cap I.s) I.ps (ρ (I.num I.s)) := by
      simp only [srch, first_patch _ _ w.2, oldv]
      cases (first fun ν => I.cap I.s ν ∧ I.ps (ρ (I.num I.s) ν)) <;> rfl
    simp only [G1, G0, WS, Iop.simG, c, if_true, Function.update_self, search_s I hps as c, hc c, k, um,
      Function.update_idem]
    refine Prod.ext (Prod.ext (funext fun z => ?_) rfl) rfl
    by_cases e : z = x
    · subst e
      simp only [Function.update_self, mv, List.mem_cons, true_or, if_true, srch, patch, Option.map_map]; rfl
    · simp only [Function.update_of_ne e, mv, List.mem_cons, e, false_or]
  · rw [WL_n I cls ρ t as x c]
    simp only [G1, G0, WS, Iop.simG, c, if_false, um, vw_vw]

theorem WL_fin (p : List (Nn × Val) → X) (hp : ∀ as, cls (p as) = I.num as.length) (ok n) (G : Src X Nn Val → Prop)
    (g0 : G t) (g1 : ∀ x la, G (Function.update t.1 x (ρ (I.num I.s)),
      Function.update t.2.1 x (srch (I.cap I.s) I.ps (ρ (I.num I.s))), la)) :
    G (loop (fun t as => G1 cls (fun j => j = I.s) (WL I) ρ t as (p as)) ok n t []).1 := by
  refine loop_inv2 ok (fun t' as => (as.length ≤ I.s → t' = t) ∧ G t') G (fun _ _ h => h.2) (fun t' as h => ?_)
    n t [] ⟨fun _ => rfl, g0⟩
  by_cases c : as.length = I.s
  · rw [WL_s I cls hps ρ t' as _ c, hp, c, h.1 c.le]
    exact ⟨g1 _ _, fun a => ⟨fun k => by simp at k; omega, g1 _ _⟩⟩
  · rw [WL_n I cls ρ t' as _ c]
    exact ⟨h.2, fun a => ⟨fun k => h.1 (by simp at k; omega), h.2⟩⟩
end steps

variable [Fintype J] [Fintype A] [Fintype Nn] [Finite Val] [Nonempty Val] [Finite Sn]
def KL (w : W) (s : Src (St × Wd × Sn) Nn Val) : Law (Rc × Src (St × Wd × Sn) Nn Val) :=
  (unif (Sn → Nn → Val)).bind fun ρ =>
    iatt I K (I.P w) (G1 (fun x => x.2.2) (fun j => j = I.s) (WL I) ρ) (s.1, s.2.1, [])

theorem KL_mg {m} (h : I.Hyp m) (w s) :
    KR1 I K (fun j => j = I.s) w (mg s) = (KL I K w s).map fun a => (a.1, mg a.2) := by
  refine ext_E fun f => ?_
  simp only [KR1, KL, E_bind, E_map]
  refine E_congr _ fun ρ => ?_
  rw [show mg s = mg (s.1, s.2.1, []) from rfl, iatt_map I K (I.P w) mg
    (G := G1 (fun x => x.2.2) (fun j => j = I.s) (WL I) ρ) fun t as x _ _ => mg_step I _ h.ps ρ t as x, E_map]

theorem KL_um {m} (h : I.Hyp m) {w} (hw : I.R w) (s hd) : KS1 I K (fun j => j = I.s) (um (s, hd))
    = (KL I K w s).bind fun a => (I.star.map Subtype.val).map fun v => (a.1, um (a.2, mv a.2 hd v)) := by
  refine ext_E fun f => ?_
  haveI : Nonempty {y // I.ps y} := ⟨I.y0⟩
  simp only [KS1, KL, E_bind, E_map, Iop.star]
  rw [← E_patch2 (I.cap I.s) I.ps (I.num I.s), E_comm]
  refine E_congr _ fun ρ => ?_
  rw [E_comm]
  refine E_congr _ fun v => ?_
  have e : um (s, hd) = (fun t => um (t, mv t hd v)) (s.1, s.2.1, []) := by
    simp only [um, mv, List.not_mem_nil, if_false]
  generalize hy : oldv (I.cap I.s) I.ps v (ρ (I.num I.s)) = y
  rw [← iatt_law I K (I.P w) (I.Ps y) (fun cs => I.InP cs ∧ I.Plan y cs) ⟨trivial, trivial⟩
      (G1 (fun x => x.2.2) (fun j => j = I.s) (WS I (fun j => j = I.s) y) _)
      (fun t as x a hi e g => simG_inv I h.ps y.2 hi e g)
      (fun cs hi hl => h.law w y cs hw y.2 hi.1 hi.2 hl), e, ← hy,
    iatt_map I K (I.P w) (fun t => um (t, mv t hd v)) (G := G1 (fun x => x.2.2) (fun j => j = I.s) (WL I) ρ)
      fun t as x _ hx => um_step I _ h.ps ρ t as x v hd fun c => by rw [hx, c], E_map]

theorem KL_good {m} (h : I.Hyp m) (H0 : P0 → Val) (c0 : ℕ) (w s) {r N : ℕ} (hr : r < N) (hg : GoodI H0 I.ps c0 s r) :
    ((KL I K w s).Pr fun a => ¬ GoodI H0 I.ps c0 a.2 (r + 1))
      ≤ (c0 + 2 * N * Fintype.card Nn) * (Nat.card {y // I.ps y} : ℝ)⁻¹ := by
  haveI : Nonempty {y // I.ps y} := ⟨I.y0⟩
  obtain ⟨S, S', h1, h2, hg⟩ := hg
  refine le_trans ?_ ((bad_pr (I.cap I.s) I.ps S S' (I.num I.s)).trans ?_)
  · simp only [Pr, KL, iatt, E_bind, E_map]
    refine E_mono _ fun ρ => E_le _ fun u => ?_
    by_cases c : BadL (I.cap I.s) I.ps S S' (ρ (I.num I.s))
    · rw [if_pos c]; split_ifs <;> norm_num
    · rw [if_neg c, if_neg]
      refine not_not.mpr (WL_fin I (fun x : St × Wd × Sn => x.2.2) h.ps ρ (s.1, s.2.1, []) (pp I K (I.P w) u)
        (fun _ => rfl) _ _ (fun t => GoodI H0 I.ps c0 t (r + 1))
        ⟨S, S', h1.trans (by nlinarith), by omega, hg⟩ fun x la => ⟨_, _, ?_, ?_, good_step _ _ H0 hg x _ la c⟩)
      · refine (card_union_le _ _).trans ((add_le_add h1 card_image_le).trans (le_of_eq ?_))
        rw [card_univ]; ring
      · refine (card_union_le _ _).trans (add_le_add h2 ?_)
        cases srch (I.cap I.s) I.ps (ρ (I.num I.s)) <;> simp
  · have a : (S.card : ℝ) ≤ c0 + r * Fintype.card Nn := by exact_mod_cast h1
    have b : (S'.card : ℝ) ≤ r := by exact_mod_cast h2
    have c : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
    have d : (Nat.card Val : ℝ)⁻¹ ≤ (Nat.card {y // I.ps y} : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Finite.card_subtype_le _)
    have e : (S'.card : ℝ) * (Fintype.card Nn * (Nat.card Val : ℝ)⁻¹)
      ≤ r * (Fintype.card Nn * (Nat.card {y // I.ps y} : ℝ)⁻¹) := by gcongr
    have f := mul_le_mul_of_nonneg_right a (show 0 ≤ (Nat.card {y // I.ps y} : ℝ)⁻¹ by positivity)
    have g0 : 0 ≤ Fintype.card Nn * (Nat.card {y // I.ps y} : ℝ)⁻¹ := by positivity
    have g := mul_le_mul_of_nonneg_right c g0
    linarith

variable [Fintype (St × Wd × Sn)] [Fintype (Nn → Val)]
theorem kIA {Λ : Type} {m} (h : I.Hyp m) {δ : ℝ} (h0 : 0 ≤ δ) (hM : Mass I K I.s δ) {Ws : Wd → Prop}
    (hW : ∀ T d ms o, ms.length = I.s + 1 → Ws (K.ab T d ms o)) {w} (hw : I.R w)
    (P : Prover Ω Msg Val J A) (Inv : List Val → Prop) (i0 : Inv []) (i1 : ∀ cs, Inv cs → I.InP cs)
    (Wf : Λ → List (Nn × Val) → St × Wd × Sn → (Nn → Val) → Λ × Option (Nn × Val))
    (hI : ∀ t as x l a, Inv (as.map Prod.snd) → (Wf t as x l).2 = some a → I.go ((a :: as).map Prod.snd) →
      Inv ((a :: as).map Prod.snd))
    (hl : ∀ cs, Inv cs → cs.length ≤ I.n →
      (I.P w).mask.map (fun ω => (I.P w).view ω cs) = P.mask.map fun ω => P.view ω cs) :
    IClose B (fun x => x.2.2) (fun x => Ws x.2.1) (KI I K P Wf fun _ => False) (KI I K P Wf fun j => j = I.s) δ := by
  refine iA (Dl I K P) Wf (fun as => I.go (as.map Prod.snd)) (pp I K P)
    (fun u r => K.out (u.1.1, fun j => (u.1.2 j).1, P.view u.2 (r.1.map Prod.snd), r.1, r.2,
      ish I u.1.2 (P.view u.2 (r.1.map Prod.snd)))) h.num (fun _ _ => rfl) h.lt
    (fun u as c => hW _ _ _ _ (by simp [Prover.view, fed_len, c])) h0 fun O L x => ?_
  have := bad_mass I K h0 hM hw P Inv i0 i1 (fun L as x => Wf L as x (O x)) (fun t as x a => hI t as x _ a) hl
    {x} 1 (fun j => (card_filter_le _ _).trans (by simp)) L
  rw [Nat.cast_one, one_mul] at this
  refine le_trans (E_mono _ fun u => ?_) this
  split_ifs with e
  · exact rch_acc _ _ _ I.s x _ (fun as => by split_ifs <;> norm_num)
      (fun as a b => if_pos ⟨a, mem_singleton.mpr b⟩) _ _ _ e
  · exact acc_nonneg _ _ (fun as => by split_ifs <;> norm_num) _ _ _

theorem icR {m} (h : I.Hyp m) {δ : ℝ} (h0 : 0 ≤ δ) (hM : Mass I K I.s δ) {Ws : Wd → Prop}
    (hW : ∀ T d ms o, ms.length = I.s + 1 → Ws (K.ab T d ms o)) {w} (hw : I.R w) :
    IClose B (fun x => x.2.2) (fun x => Ws x.2.1) (KR0 I K w) (KR1 I K (fun j => j = I.s) w) δ := by
  rw [show KR0 I K w = _ from funext (KR0_eq I K w)]
  exact kIA I K h h0 hM hW hw _ I.InP trivial (fun _ => id) (WR I)
    (fun t as x l a hi e g => ⟨hi, search_pass _ e, g⟩) fun _ _ _ => rfl

theorem icS {m} (h : I.Hyp m) {δ : ℝ} (h0 : 0 ≤ δ) (hM : Mass I K I.s δ) {Ws : Wd → Prop}
    (hW : ∀ T d ms o, ms.length = I.s + 1 → Ws (K.ab T d ms o)) {w} (hw : I.R w) :
    IClose B (fun x => x.2.2) (fun x => Ws x.2.1) (KS0 I K) (KS1 I K fun j => j = I.s) δ := by
  rw [show KS0 I K = _ from funext fun s => KS0_eq I K (fun _ => True) (fun j => j = I.s) (fun _ _ _ _ => trivial)
    (fun _ _ _ a b => absurd a b) s.1 s.2 fun _ h => absurd trivial h]
  exact IClose.bind I.star fun y => kIA I K h h0 hM hW hw (I.Ps y) (fun cs => I.InP cs ∧ I.Plan y cs)
    ⟨trivial, trivial⟩ (fun _ => And.left) (WS I (fun j => j = I.s) y)
    (fun t as x l a hi e g => simG_inv _ h.ps y.2 hi e g) fun cs hi hl => h.law _ y cs hw y.2 hi.1 hi.2 hl
end MaskedHiding

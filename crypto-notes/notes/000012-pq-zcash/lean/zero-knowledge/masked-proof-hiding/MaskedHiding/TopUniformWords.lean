import MaskedHiding.TopPinnedWords
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]
variable (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)
variable [Finite E] [Finite K] [Finite T] (u : In)

theorem _root_.MaskedHiding.UnifGiven.same {Ω A B : Type} [Finite B] [Nonempty B] {μ : Law Ω} {φ φ' : Ω → A}
    {ψ ψ' : Ω → B} (h : UnifGiven μ φ ψ) (h' : UnifGiven μ φ' ψ') (e : μ.map φ = μ.map φ') :
    μ.map (fun x => (φ x, ψ x)) = μ.map fun x => (φ' x, ψ' x) := by rw [h, h', e]

theorem map_same {Ω A B : Type} {μ : Law Ω} {φ φ' : Ω → A} (e : μ.map φ = μ.map φ') (g : A → B) :
    μ.map (fun x => g (φ x)) = μ.map fun x => g (φ' x) :=
  ext_E fun f => by simpa using congrArg (fun l => Law.E l fun a => f (g a)) e

def Ok (md : Option K) (u : In) : Prop := md.elim (Complete P c u) fun z0 => c.z = z0

theorem md_sim (hR : P.Rd) (h : Pass P c ev) {md} (ho : Ok P c md u) :
    (unif (Mask s E K)).map (fun x => view P c ev u x (cw P c md u x)) = sim c ev := by
  rcases md with _ | z
  · exact real_sim P c ev u hR h ho
  · cases (show c.z = z from ho); exact star_sim P c ev u hR h

def reb4 : (((s.I1 → K) × K × K) × (Fin s.w → K) × K) × (s.I2 → K) ≃ Pub s K × K where
  toFun b := ((b.1.1.1, b.1.1.2, b.1.2.1, b.2), b.1.2.2)
  invFun a := (((a.1.1, a.1.2.1), a.1.2.2.1, a.2), a.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pub_unif (hR : P.Rd) (h1 : T1a P c) (h2 : T2 c) {md} (hm : Md md) :
    (unif (Mask s E K)).map (fun x => (pub P c u x, c0 P c u x, cw P c md u x)) = unif _ := by
  have : Nonempty K := ⟨0⟩
  have a := unif_equiv reb4 ((w2_given P c u).unif (u123 P c u hR h1 h2))
  have a' : (unif (Mask s E K)).map (fun x => (pub P c u x, c0 P c u x)) = unif _ := by
    rw [← a]; exact congrArg _ (funext fun x => rfl)
  have b := unif_equiv (Equiv.prodAssoc _ _ _) ((cw_given P c u h2 hm).unif a')
  rw [← b]; exact congrArg _ (funext fun x => rfl)

theorem words_unif (hR : P.Rd) (h1 : T1a P c) (h2 : T2 c) (h4 : T4 c ev) {md} (hm : Md md) :
    (unif (Mask s E K)).map (fun x => (((pub P c u x, c0 P c u x, cw P c md u x), pins P c u x),
      d1 P c u x)) = unif _ :=
  ((d1_given P c ev u h4 hm).comp fun a => (a.1, pinWords c a.2)).unif
    ((pins_given P c ev u h4 hm).unif (pub_unif P c u hR h1 h2 hm))

theorem cut_same (hR : P.Rd) (k : ℕ) (h : Test P k c ev) (u' : In) {md md'} (hm : Md md) (hm' : Md md')
    (ho : 5 ≤ k → Ok P c md u) (ho' : 5 ≤ k → Ok P c md' u') :
    (unif (Mask s E K)).map (fun x => cut k (view P c ev u x (cw P c md u x)))
      = (unif (Mask s E K)).map fun x => cut k (view P c ev u' x (cw P c md' u' x)) := by
  obtain ⟨h4, h1, hX, h2, hz⟩ := h
  have : Nonempty K := ⟨0⟩
  have low : 1 ≤ k → ∀ g : Pub s K × K × K → Pub s K × K × K,
      ((unif (Mask s E K)).map (fun x => g (pub P c u x, c0 P c u x, cw P c md u x))
        = (unif (Mask s E K)).map fun x => g (pub P c u' x, c0 P c u' x, cw P c md' u' x)) → _ :=
    fun hk g e => map_same (((low_given P c ev u (h4 hk) hm).comp g).same
      ((low_given P c ev u' (h4 hk) hm').comp g) e)
      fun a => (((a.1.1, a.1.2.1, 0, a.2.1), (a.2.2, a.1.2.2), 0) : Vw s E K T)
  have w2s : ∀ g : ((s.I1 → K) × K × K) × (Fin s.w → K) × K → ((s.I1 → K) × K × K) × (Fin s.w → K),
      ((unif (Mask s E K)).map (fun x => g ((w1 P c u x, ab P c u x), Sv P c (tab P u x), c0 P c u x))
        = (unif (Mask s E K)).map fun x =>
          g ((w1 P c u' x, ab P c u' x), Sv P c (tab P u' x), c0 P c u' x)) → _ :=
    fun g e => map_same (((w2_given P c u).comp g).same ((w2_given P c u').comp g) e)
      fun a => (((a.1.1.1, a.1.1.2, a.1.2, a.2), 0, 0) : Pub s K × K × K)
  match k with
  | 0 => rfl
  | 1 =>
    refine low le_rfl (fun a => ((a.1.1, 0, 0, a.1.2.2.2), 0, 0)) (w2s (fun a => ((a.1.1, 0), 0)) ?_)
    exact map_same ((unif_of_shift _ (mv1 P c u)).trans (unif_of_shift _ (mv1 P c u')).symm)
      fun a => ((a, 0), 0)
  | 2 =>
    refine low (by omega) (fun a => ((a.1.1, a.1.2.1, 0, a.1.2.2.2), 0, 0)) (w2s (fun a => (a.1, 0)) ?_)
    exact map_same ((u12 P c u hR (h1 le_rfl)).trans (u12 P c u' hR (h1 le_rfl)).symm) fun a => (a, 0)
  | 3 =>
    refine low (by omega) (fun a => (a.1, 0, 0)) (w2s (fun a => (a.1, a.2.1)) ?_)
    exact (u12S P c u hR (h1 (by omega)) (hX le_rfl)).trans
      (u12S P c u' hR (h1 (by omega)) (hX le_rfl)).symm
  | 4 =>
    exact low (by omega) (fun a => a) ((pub_unif P c u hR (h1 (by omega)) (h2 le_rfl).1 hm).trans
      (pub_unif P c u' hR (h1 (by omega)) (h2 le_rfl).1 hm').symm)
  | k + 5 =>
    have hp : Pass P c ev := ⟨h1 (by omega), hz (by omega), (h2 (by omega)).1, (h2 (by omega)).2,
      h4 (by omega)⟩
    exact (md_sim P c ev u hR hp (ho (by omega))).trans (md_sim P c ev u' hR hp (ho' (by omega))).symm

theorem early_fed {C Msg : Type} (Y : Early P C Msg) (hR : P.Rd) (u' : In) {md md'} (hm : Md md)
    (hm' : Md md') (cs : List C) (hc : Y.Ps cs) (ho : 5 ≤ Y.stage cs → Ok P (Y.co cs) md u)
    (ho' : 5 ≤ Y.stage cs → Ok P (Y.co cs) md' u') :
    (unif (Mask s E K)).map (fun x => msgs (Y.msg md u x) cs)
      = (unif (Mask s E K)).map fun x => msgs (Y.msg md' u' x) cs := by
  have := Y.fin cs
  simp only [Y.reads _ _ _ _ hc]
  exact map_same (cut_same P _ _ u hR _ (Y.tests cs hc) u' hm hm' ho ho') _
end Top

section
variable {Msg Msg' C : Type}
theorem trace_congr {Ps Ps' : List C → Prop} (P : List C → Msg) (Γ : List Msg → C)
    (h : ∀ m, Ps (chal Γ m) ↔ Ps' (chal Γ m)) (n : ℕ) :
    trace Ps P Γ n = trace Ps' P Γ n ∧ chal Γ (trace Ps P Γ n).1 = (trace Ps P Γ n).2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have e := h (trace Ps P Γ n).1
    rw [ih.2] at e
    simp only [trace, ← ih.1, ← e]
    refine ⟨trivial, ?_⟩
    split_ifs
    · simp [chal, ih.2]
    · exact ih.2
end
end MaskedHiding

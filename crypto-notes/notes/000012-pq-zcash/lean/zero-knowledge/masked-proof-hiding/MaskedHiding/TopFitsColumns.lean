import MaskedHiding.TopUpperLevels
import MaskedHiding.EarlyTopProtocolDefs
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] [IsScalarTower (ZMod 2) E K]
variable (P : Prog s E K In) (c : Coins s E K In) {T : Type} (ev : T → Pl s → E)
variable [Finite E] [Finite K]
  {Msg Val Nn Sn St Wd J A V Z Rc D : Type} [AddCommGroup A] [AddCommGroup V] [Finite A] [LinearOrder Nn]

theorem col_unif (u : In) (evJ : J → Pl s → E) (p0 : s.Lo) (j : J) (h : evJ j (.inl p0) = 1) :
    (unif (Mask s E K)).map (fun x => (fun ρ => opn evJ (tab P u x) ρ j, opnK evJ (piR x) j)) = unif _ := by
  refine unif_of_shift _ fun τ => ⟨sh (fun ρ => Pi.single p0 (τ.1 ρ)) 0 0 (Pi.single (.inl p0) τ.2),
    fun x => Prod.ext (funext fun ρ => ?_) ?_⟩
  · simp [tab_sh, opn_add]
    simp [opn, t0, Fintype.sum_sum_type, Pi.single_apply, h]
  · simp [piR_sh, opnK, sum_add_distrib, Pi.single_apply, h]

variable {Y : Early P Val Msg} {I : Iop In (Mask s E K) Msg Val Nn Sn St J A V}

theorem Fits.cols (F : Fits P Y I) (md u) : I.Cols (prover P Y F.evJ F.pack md u) := by
  have : Nonempty K := ⟨0⟩
  have : Nonempty E := ⟨0⟩
  exact ⟨fun j => unif_equiv F.pack (col_unif P u F.evJ F.p0 j (F.X0 j)), F.opens md u⟩

theorem Fits.hypWI (F : Fits P Y I) (hR : P.Rd) {m : ℝ} (hk : Universal I.key) (hs : ∀ s, I.salt.w s ≤ m) :
    I.HypWI m where
  key := hk
  salt := hs
  cols w _ := F.real w ▸ F.cols P _ _
  law w w' cs h h' a b := by
    rw [F.real, F.real]
    exact early_fed P w Y hR w' (by simp [Md]) (by simp [Md]) cs (F.early cs a b)
      (fun _ => F.valid _ _ h) fun _ => F.valid _ _ h'

theorem Fits.hyp (F : Fits P Y I) (hR : P.Rd) {m : ℝ} (hk : Universal I.key) (hs : ∀ s, I.salt.w s ≤ m)
    (lt : I.s < I.n) (num : ∀ i < I.n, ∀ j < I.n, I.num i = I.num j → i = j)
    (ps : ∀ cs, cs.length = I.s → I.pass cs = I.ps) : I.Hyp m where
  key := hk
  salt := hs
  cols w _ := F.real w ▸ F.cols P _ _
  cols' y _ := F.star y ▸ F.cols P _ _
  lt := lt
  num := num
  ps := ps
  law w y cs h _ a p b := by
    rw [F.real, F.star]
    refine early_fed P w Y hR F.u0 (by simp [Md]) ?_ cs (F.early cs a b) (fun _ => F.valid _ _ h) fun k => ?_
    · rintro z ⟨⟩
      split_ifs with k
      exacts [k, F.hz1]
    · have t := (Y.tests cs (F.early cs a b)).2.2.2.2 k
      have e := F.coin y cs b p k
      show _ = _
      rw [if_pos (e ▸ t), e]

theorem d1_part [Finite T] [Finite D] (u : In) (h4 : T4 c ev) (e : D ↪ s.Jn) : UnifGiven (unif (Mask s E K))
    (fun x => ((((pub P c u x, c0 P c u x, c2 P c u x), pins P c u x),
      fun j => if j ∈ Set.range e then 0 else d1 P c u x j) : Words s K)) fun x j => d1 P c u x (e j) := by
  have a := (d1_given P c ev u h4 (md := none) (by simp [Md])).comp fun a => (a.1, pinWords c a.2)
  have b : UnifGiven (unif (s.Jn → K)) (fun d j => if j ∈ Set.range e then 0 else d j) fun d j => d (e j) :=
    given_of_shift _ _ fun τ => ⟨Function.extend e τ 0, fun d => ⟨funext fun j => by
      split_ifs with k
      · rfl
      · rw [Pi.add_apply, Function.extend_apply' _ _ _ k]; simp, funext fun j => by
      simp [e.injective.extend_apply]⟩⟩
  refine ext_E fun f => ?_
  simp only [E_map, E_bind]
  have a1 := a.E fun w d => f ((w, fun j => if j ∈ Set.range e then 0 else d j), fun j => d (e j))
  have a2 := a.E fun w d => (unif (D → K)).E fun t => f ((w, fun j => if j ∈ Set.range e then 0 else d j), t)
  refine a1.trans (Eq.trans ?_ a2.symm)
  exact E_congr _ fun x => b.E fun d t => f ((_, d), t)

theorem Fits.mass [Finite D] [Fintype J] (F : Fits P Y I) (H : Hsh Msg Val Nn St Wd J A V Z Rc) (i : ℕ)
    (hi : i ≤ I.n) (e : D ↪ s.Jn) (h : Absorbs P Y H i e) : Mass I H i (Nat.card (D → K) : ℝ)⁻¹ := by
  obtain ⟨wd, pk, h1, h2⟩ := h
  refine ⟨wd, h1, fun w cs ms t _ a b => ?_⟩
  have hp := F.early cs a (b ▸ hi)
  obtain ⟨k, g, hg⟩ := h2 cs hp b
  have := Y.fin cs
  have q := (d1_part P (Y.co cs) (Y.ev cs) w ((Y.tests cs hp).1 k) e).E
    fun a d => if g a = ms ∧ pk d = t then 1 else 0
  rw [F.real]
  simp only [prover, Pr, (hg w _).1, (hg w _).2]
  refine (le_of_eq (by convert q)).trans ?_
  rw [← E_mul]
  refine E_mono _ fun x => ?_
  split_ifs with k
  · simp only [k, true_and, mul_one]
    by_cases n : ∃ d, pk d = t
    · obtain ⟨d, rfl⟩ := n
      simp only [pk.injective.eq_iff]
      rw [← w_unif d, w_eq]
    · push Not at n; simp [n]
  · simp only [k, false_and, if_false, E_const, mul_zero, le_refl]
end Top
end MaskedHiding

import DeterministicCore
import Odometer
import RankMaps
/-! The compiler joined to the hidden counter, for Theorem 2(c): a statement y+ = (y, sig) carries a counter state sig. -/
set_option linter.deprecated false
namespace RankedRecords.CounterCompiler
open RankedRecords.RankedCompiler
variable {τ : Ty} {q : ℕ} [NeZero q] {Z X : Type}

/-- s is the compiler for y+ = (y, sig): Bad+ = Bad and not Lat, P = the rank map of S, sig free at Base,
Inc from the J-child in Mrg (Inc = the semantic effect of Cp and Ev under the binding keys of S). -/
structure Plus (s : Sys τ) (k : Key τ) (S : HiddenCounter.Sys q Z) (X : Type) where
  x : τ.Y → X
  sig : τ.Y → HiddenCounter.Bits
  Bad0 : X → Prop
  le0 : X → X → Prop
  Base0 : X → τ.W → Prop
  Mrg0 : X → (τ.Ch → X) → τ.W → Prop
  J0 : X → (τ.Ch → X) → τ.W → τ.Ch
  J_eq : ∀ y ys w, s.J k.td y ys w = J0 (x y) (fun j => x (ys j)) w
  L_eq : s.L = 4 * S.L0 + 1
  P_eq : ∀ y, s.P k.td y = S.P (sig y)
  bad : ∀ y, s.Bad k.td y ↔ Bad0 (x y) ∧ ¬ S.Lat (sig y)
  le : ∀ a b, s.le k.td a b ↔ le0 (x a) (x b)
  base : ∀ y w, s.Base y w ↔ Base0 (x y) w
  mrg : ∀ y ys w, s.Mrg y ys w → Mrg0 (x y) (fun j => x (ys j)) w ∧
    (sig (ys (s.J k.td y ys w))).length = S.len 0 ∧
    ∃ N, S.Inc (sig (ys (s.J k.td y ys w))) N ∧ sig y = N 0

variable {s : Sys τ} {k : Key τ} {S : HiddenCounter.Sys q Z}
/-- the rank fields of WF hold on every string -/
theorem rank_ok (p : Plus s k S X) (w : S.WF) (y : τ.Y) :
    (s.P k.td y).Nonempty ∧ ∀ n ∈ s.P k.td y, 1 ≤ n ∧ n ≤ s.L := by
  rw [p.P_eq, p.L_eq]; exact HiddenCounter.Sys.P_ok w _
/-- failure of the order condition in the original system -/
def OrderErr (p : Plus s k S X) (y : τ.Y) (t : Wit τ) : Prop :=
  p.Mrg0 (p.x y) (fun j => p.x (t.ys j)) t.w ∧ p.Bad0 (p.x y) ∧
  ¬ (p.Bad0 (p.x (t.ys (p.J0 (p.x y) (fun j => p.x (t.ys j)) t.w))) ∧
    p.le0 (p.x (t.ys (p.J0 (p.x y) (fun j => p.x (t.ys j)) t.w))) (p.x y))
/-- the descent conditions hold with the same e_C -/
theorem same_eC (p : Plus s k S X) (w : S.WF) {y t} (h : s.ClosErr k.td y t) : OrderErr p y t := by
  obtain ⟨hm, hb, hn⟩ := h
  obtain ⟨m0, hl, N, hi, hs⟩ := p.mrg _ _ _ hm
  have hb' := (p.bad y).1 hb
  refine ⟨m0, hb'.1, fun hd => hn ?_⟩
  rw [← p.J_eq] at hd
  have c := HiddenCounter.Sys.descent_closure w hl hi p.Bad0 p.le0 (p.x y) _ (fun _ => hd) ⟨hb'.1, hs ▸ hb'.2⟩
  have hle : IsLeast (S.P (N 0)) (s.rk k.td y) := by
    rw [← hs, ← p.P_eq]
    exact ⟨Nat.sInf_mem (rank_ok p w y).1, fun n hn => Nat.sInf_le hn⟩
  have d := c.2 _ hle
  refine ⟨⟨(p.bad _).2 c.1.1, (p.le _ _).2 c.1.2⟩, ?_, ?_⟩
  · rw [p.P_eq]; exact d.1
  · intro n hn hlt
    rw [p.P_eq] at hn
    rw [p.P_eq, hs]
    exact d.2 n hn hlt
/-- local soundness core for the extended system -/
theorem ext_soundness_break (p : Plus s k S X) (w : S.WF) (wf : s.WF k) (e1 : s.DecCorrect k) {y h t} {nu : Nu τ}
    (hC : s.C y h nu.g t) (hb : s.Bad k.td y) (hv : s.Viol k s.dg y h nu) :
    s.CollD t nu ∨ s.CollH (h (s.rk k.td y)) (s.rk k.td y) t nu ∨ OrderErr p y t :=
  (Sys.c_break wf e1 hC hb hv).imp_right (Or.imp_right (same_eC p w))
omit [NeZero q] in
/-- extraction core for the extended system: a base witness, a break, or sig holds a preimage of y_f (read by the keys of S) -/
theorem ext_soundness_ext (p : Plus s k S X) (wf : s.WF k) {HT path}
    (hT : ∀ D u, s.opens (HT D) u (D u) (path D u)) {y h pi D} (hc : s.Check HT y h pi D)
    (hb : p.Bad0 (p.x y)) :
    (∃ y0 w0, s.Ext k path y h pi D = .base y0 w0 ∧ p.Base0 (p.x y0) w0 ∧ p.Bad0 (p.x y0) ∧
      p.le0 (p.x y0) (p.x y)) ∨
    (∃ y' h' pi' nu, s.Ext k path y h pi D = .brk y' h' pi' nu ∧ s.Break k y' h' pi' nu) ∨
    (∃ j ≤ S.L0, ∃ u, S.Holds j (S.St (p.sig y) j) u ∧ u < 2 ^ S.L0 ∧ S.f u = S.f S.us) := by
  by_cases hl : S.Lat (p.sig y)
  · refine Or.inr (Or.inr ?_)
    rcases hl with ⟨j, hj, u, hu⟩ | ⟨⟨u, hu⟩, _⟩
    · exact ⟨j, hj.le, u, hu, hu.1, hu.2.1⟩
    · exact ⟨_, le_rfl, u, hu, hu.1, hu.2.1⟩
  rcases Sys.extract_or_break wf hT hc ((p.bad y).2 ⟨hb, hl⟩) with ⟨y0, w0, e, a, b, c⟩ | h
  · exact Or.inl ⟨y0, w0, e, (p.base _ _).1 a, ((p.bad _).1 b).1, (p.le _ _).1 c⟩
  · exact Or.inr (Or.inl h)

/-- the public-level Adm (ranks 0..L-1) is the rank part of DescentConds (ranks 1..L) -/
theorem adm_iff_dRank {td y yJ} {A B : Finset ℕ} (hA : A.Nonempty)
    (h1 : s.P td y = (· + 1) '' (A : Set ℕ)) (h2 : s.P td yJ = (· + 1) '' (B : Set ℕ)) :
    RankDescent.Adm A B ↔ (s.rk td y ∉ s.P td yJ ∧ ∀ n ∈ s.P td yJ, s.rk td y < n → n ∈ s.P td y) := by
  have hr : s.rk td y = A.min' hA + 1 := by
    apply le_antisymm
    · exact Nat.sInf_le (by rw [h1]; exact ⟨_, A.min'_mem hA, rfl⟩)
    · have : s.rk td y ∈ s.P td y := Nat.sInf_mem (by rw [h1]; exact ⟨_, _, A.min'_mem hA, rfl⟩)
      rw [h1] at this
      obtain ⟨a, ha, e⟩ := this
      have := A.min'_le a ha
      simp only at e
      omega
  rw [RankDescent.adm_iff hA, hr, h1, h2]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc, e⟩
      have : c = A.min' hA := by simpa using e
      exact a (this ▸ hc)
    · rintro n ⟨c, hc, rfl⟩ hlt
      exact ⟨c, b (Finset.mem_filter.2 ⟨hc, by simpa using hlt⟩), rfl⟩
  · rintro ⟨a, b⟩
    refine ⟨fun hc => a ⟨_, hc, rfl⟩, fun c hc => ?_⟩
    obtain ⟨d, hd, e⟩ := b (c + 1) ⟨c, (Finset.mem_filter.1 hc).1, rfl⟩
      (by simpa using (Finset.mem_filter.1 hc).2)
    have : d = c := by simpa using e
    exact this ▸ hd

/-- local soundness core for the extended system on the key-free circuit -/
theorem ext_soundness_cc (p : Plus s k S X) (w : S.WF) (wf : s.WF k) (hL : DeterministicCore.Loc s) {ε : DeterministicCore.Ev τ} {lk : ε.Lk}
    (hE : DeterministicCore.DecCorrectEv s ε k lk) {y h t sc co} {nu : Nu τ} (hlen : (ε.addr nu.g).length = ε.del)
    (hC : DeterministicCore.CC s ε y h nu.g t sc co) (hb : s.Bad k.td y) (hv : s.Viol k s.dg y h nu) :
    s.CollD t nu ∨ s.CollH (h (s.rk k.td y)) (s.rk k.td y) t nu ∨ OrderErr p y t :=
  (DeterministicCore.cc_break wf hL hE hlen hC hb hv).imp_right (Or.imp_right (same_eC p w))
/-- union bound for the extended system: Pr[Check, Bad(y), Ext fails] <= e_S + eLat, with e_C the OrderErr error of the ORIGINAL system.
eLat bounds "Cur or Old"; the bound L e_F + e_OWF + 2^-L0 for it needs an adversary without S_i, u*, Ext. -/
theorem ext_soundness_prob {Ω : Type} [Fintype τ.Pos] (Γ : DeterministicCore.Game τ Ω) (wd : DeterministicCore.World Γ) (S : Ω → HiddenCounter.Sys q Z)
    (w : ∀ ω, (S ω).WF) (p : ∀ ω, Plus (Γ.s ω) (Γ.k ω) (S ω) X) {eZ eI eE eH eC eLat : ℝ}
    (hc : Γ.Crypto DeterministicCore.coll (fun _ _ _ _ => False) eZ eI eE eH eC)
    (hD : ∀ g, (Γ.μ g).m {ω | OrderErr (p ω) (Γ.y ω) (Γ.wit g ω)} ≤ eC)
    (HT : Ω → (τ.Pos → τ.Cell) → τ.Root) (pth : Ω → (τ.Pos → τ.Cell) → τ.Pos → τ.Path)
    (hT : ∀ ω D u, (Γ.s ω).opens (HT ω D) u (D u) (pth ω D u))
    (yA : Ω → τ.Y) (hA : Ω → ℕ → τ.Root) (piA : Ω → τ.Pi) (DA : Ω → ℕ → τ.Pos → τ.Cell)
    (hB : ∀ ω y h pi nu, (Γ.s ω).Ext (Γ.k ω) (pth ω) (yA ω) (hA ω) (piA ω) (DA ω) = .brk y h pi nu →
      Γ.y ω = y ∧ Γ.h ω = h ∧ Γ.pi ω = pi ∧ Γ.nu ω = nu)
    (hL : Γ.μ0.m {ω | (S ω).Cur ((p ω).sig (yA ω)) ∨ (S ω).Old ((p ω).sig (yA ω))} ≤ eLat) :
    Γ.μ0.m {ω | (Γ.s ω).Check (HT ω) (yA ω) (hA ω) (piA ω) (DA ω) ∧ (p ω).Bad0 ((p ω).x (yA ω)) ∧
      ¬ ∃ y0 w0, (Γ.s ω).Ext (Γ.k ω) (pth ω) (yA ω) (hA ω) (piA ω) (DA ω) = .base y0 w0 ∧
        (p ω).Base0 ((p ω).x y0) w0 ∧ (p ω).Bad0 ((p ω).x y0) ∧ (p ω).le0 ((p ω).x y0) ((p ω).x (yA ω))}
      ≤ eZ + Fintype.card τ.Pos * (eI + eE + eH + eC) + eLat := by
  have hc' : Γ.Crypto DeterministicCore.coll DeterministicCore.clos eZ eI eE eH eC := ⟨hc.hZ, hc.hI, hc.hE, hc.hH, fun g =>
    le_trans ((Γ.μ g).mono fun ω hω => same_eC (p ω) (w ω) hω) (hD g)⟩
  refine le_trans (Γ.μ0.mono ?_) (le_trans (Γ.μ0.union _ _) (add_le_add (DeterministicCore.break_bound Γ wd hc') hL))
  rintro ω ⟨a, b, c⟩
  by_cases hl : (S ω).Lat ((p ω).sig (yA ω))
  · exact Or.inr (hl.imp id And.left)
  left
  rcases Sys.extract_or_break (wd.wf ω) (hT ω) a (((p ω).bad _).2 ⟨b, hl⟩) with
    ⟨y0, w0, e, h1, h2, h3⟩ | ⟨y', h', pi', nu, e, h1⟩
  · exact absurd ⟨y0, w0, e, ((p ω).base _ _).1 h1, (((p ω).bad _).1 h2).1, ((p ω).le _ _).1 h3⟩ c
  · obtain ⟨e1, e2, e3, e4⟩ := hB ω _ _ _ _ e
    show (Γ.s ω).Break (Γ.k ω) (Γ.y ω) (Γ.h ω) (Γ.pi ω) (Γ.nu ω)
    rw [e1, e2, e3, e4]
    exact h1

/-! Non-vacuity: K = 2, y = (bit, sig), an order system with L0 = 2, L = 9, and the generic word-level compiler -/
namespace CounterNonvacuity
def D : DescentGeneric.DS where
  Y := Bool × HiddenCounter.Bits
  W := Bool
  Td := Unit
  Ch := Bool
  y0 := (false, [])
  w0 := false
  c1 := false
  L := 9
  Base := fun y w => y.1 = w
  Mrg := fun y ys _ => y.1 = ((ys false).1 || (ys true).1) ∧
    (ys (!(ys false).1)).2.length = HiddenCounter.OdometerExamples.S.len 0 ∧ ∃ N, HiddenCounter.OdometerExamples.S.Inc (ys (!(ys false).1)).2 N ∧ y.2 = N 0
  Bad := fun _ y => y.1 = true ∧ ¬ HiddenCounter.OdometerExamples.S.Lat y.2
  J := fun _ _ ys _ => !(ys false).1
  le := fun _ _ _ => True
  P := fun _ y => HiddenCounter.OdometerExamples.S.P y.2
  td := ()
def plus : Plus (DescentGeneric.s D) (DescentGeneric.k0 D) HiddenCounter.OdometerExamples.S Bool where
  x := fun y => y.1
  sig := fun y => y.2
  Bad0 := fun x => x = true
  le0 := fun _ _ => True
  Base0 := fun x w => x = w
  Mrg0 := fun x xs _ => x = (xs false || xs true)
  J0 := fun _ xs _ => !xs false
  J_eq := fun _ _ _ => rfl
  L_eq := rfl
  P_eq := fun _ => rfl
  bad := fun _ => Iff.rfl
  le := fun _ _ => Iff.rfl
  base := fun _ _ => Iff.rfl
  mrg := fun _ _ _ h => h
theorem ok : D.OK := ⟨fun y => (rank_ok plus HiddenCounter.OdometerExamples.wf y).1, fun y => (rank_ok plus HiddenCounter.OdometerExamples.wf y).2,
  fun _ => trivial, fun _ _ _ _ _ => trivial⟩
/-- OrderErr never holds here -/
theorem ordered (y t) : ¬ OrderErr plus y t := fun ⟨hm, hb, hn⟩ => by
  apply hn
  refine ⟨?_, trivial⟩
  have hm' : y.1 = ((t.ys false).1 || (t.ys true).1) := hm
  have hb' : y.1 = true := hb
  show (t.ys (!(t.ys false).1)).1 = true
  cases h0 : (t.ys false).1
  · rw [hb', h0] at hm'; simpa using hm'.symm
  · simpa using h0
/-- so e_C = 0 for the compiled system -/
theorem closed (y t) : ¬ (DescentGeneric.s D).ClosErr () y t := fun h =>
  ordered y t (same_eC plus HiddenCounter.OdometerExamples.wf (k := DescentGeneric.k0 D) h)
theorem nonvac (g : Fin 3) : (DescentGeneric.s D).WF (DescentGeneric.k0 D) ∧ (DescentGeneric.s D).DecCorrect (DescentGeneric.k0 D) ∧
    (∃ y h t, (DescentGeneric.s D).C y h g t ∧ t.b = false ∧ t.tb = (DescentGeneric.s D).Wir ∧ (DescentGeneric.s D).Bad () y) ∧
    (∀ A u, (DescentGeneric.s D).opens A u (A u) ()) ∧
    ∃ y h pi A, (DescentGeneric.s D).Check id y h pi A ∧ plus.Bad0 (plus.x y) ∧ ¬ HiddenCounter.OdometerExamples.S.Lat (plus.sig y) := by
  have st := HiddenCounter.OdometerExamples.nonvac_step
  refine ⟨DescentGeneric.wf ok, DescentGeneric.e1, ?_, fun _ _ => rfl, (true, HiddenCounter.OdometerExamples.N2 0), fun _ _ => .zero, true,
    fun _ _ => .zero, ⟨fun i _ hi => ⟨rfl, fun _ => ?_⟩, rfl, rfl⟩, rfl, st.2.2.2.1⟩
  · obtain ⟨h, t, a, b, -, -, c⟩ := DescentGeneric.C_ex (D := D) (true, HiddenCounter.OdometerExamples.N2 0) g false
      (fun j => (j, HiddenCounter.OdometerExamples.o2)) ⟨rfl, st.1, _, st.2.1, rfl⟩
    exact ⟨_, h, t, a, b, c, rfl, st.2.2.2.1⟩
  · have : i ≤ 9 := hi
    show 0 + i ≤ 9 + 1
    omega
/-- an honest base object at the state N2 0 (rank 5) -/
def y1 : D.Y := (true, HiddenCounter.OdometerExamples.N2 0)
def a1 : DescentGeneric.Wd D.Y D.W := ⟨true, y1, fun _ _ => .zero, true, false, 0, 0, fun _ => .zero, true, true⟩
def x1 : Plain (DescentGeneric.τ D) := ⟨a1, (DescentGeneric.s D).zrho, (), .zero⟩
def A1 : ℕ → Fin 3 → DescentGeneric.Ce D := fun i _ => DescentGeneric.encP D i x1
theorem bad1 : (DescentGeneric.s D).Bad () y1 := ⟨rfl, HiddenCounter.OdometerExamples.nonvac_step.2.2.2.1⟩
theorem fit1 (i : ℕ) (hi : i ≤ 9) (u : Fin 3) : (DescentGeneric.s D).fits i (A1 i u) := by
  have e : DescentGeneric.cutc D (i + 1) DescentGeneric.Cell.zero = DescentGeneric.Cell.zero := by unfold DescentGeneric.cutc; split <;> rfl
  show DescentGeneric.depth (DescentGeneric.encP D i x1) + i ≤ 9 + 1
  unfold DescentGeneric.encP
  rw [show x1.d = DescentGeneric.Cell.zero from rfl, e]
  simp only [DescentGeneric.depth]
  omega
theorem check1 : (DescentGeneric.s D).Check id y1 A1 true A1 := ⟨fun i _ hi => ⟨rfl, fit1 i hi⟩, rfl, rfl⟩
theorem ext1 : (DescentGeneric.s D).Ext (DescentGeneric.k0 D) (fun _ _ => ()) y1 A1 true A1 = .base y1 true := by
  have wf := DescentGeneric.wf ok
  have hr : (DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1 ≤ 9 := (Sys.rk_rng wf y1).2
  have hd : (DescentGeneric.s D).decA (DescentGeneric.k0 D) ((DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1)
      (fun u => ⟨(DescentGeneric.s D).zero.a, (DescentGeneric.s D).zrho, (), A1 ((DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1) u⟩) = fun _ => x1 := by
    funext u
    show (DescentGeneric.s D).Dec _ _ ((DescentGeneric.s D).cut _ (A1 _ u)) = x1
    rw [wf.cut_id _ _ (fit1 _ hr u)]
    exact DescentGeneric.dec_enc _ x1 (by show 0 + (_ + 1) ≤ 9 + 1; omega)
  show (DescentGeneric.s D).ext (DescentGeneric.k0 D) (8 + 1) y1 A1 true _ = _
  rw [Sys.ext, dif_neg, hd]
  · rfl
  · rintro ⟨g, hg⟩
    apply hg
    unfold Sys.ConAt
    rw [hd]
    refine ⟨⟨fun _ => ?_, fun _ => rfl, fun _ => Or.inl rfl⟩, fun j => ⟨rfl, wf.zc_fits, rfl⟩⟩
    rw [← DescentGeneric.clBad_fixpoint ok _ rfl]
    exact ⟨bad1, Or.inl ⟨rfl, rfl, trivial⟩⟩
/-- with check1, ext1 (so hB is empty): the hypotheses of ext_soundness_prob hold with mass 1 and every error 0;
in this toy game the adversary B outputs no accepted proof, so the bounds in Crypto hold trivially. For toy games in which a break does occur,
see nonvac_forged_tag_world, nonvac_closure_world and nonvac_extract_break. -/
theorem nonvac_prob : ∃ Γ : DeterministicCore.Game (DescentGeneric.τ D) Unit, Γ.s = (fun _ => DescentGeneric.s D) ∧ Γ.k = (fun _ => DescentGeneric.k0 D) ∧
    Nonempty (DeterministicCore.World Γ) ∧ Γ.μ0.m Set.univ = 1 ∧ Γ.Crypto DeterministicCore.coll (fun _ _ _ _ => False) 0 0 0 0 0 ∧
    (∀ g, ¬ OrderErr plus (Γ.y ()) (Γ.wit g ())) ∧
    ¬ (HiddenCounter.OdometerExamples.S.Cur (plus.sig y1) ∨ HiddenCounter.OdometerExamples.S.Old (plus.sig y1)) := by
  have z : ∀ A : Set Unit, () ∉ A → (DeterministicCore.SubP.point () 1 zero_le_one).m A ≤ 0 := fun A a => by
    simp [DeterministicCore.SubP.point, a]
  let ev := DeterministicCore.idealEv (DescentGeneric.s D) (DescentGeneric.k0 D) (DescentGeneric.encP D) 2 DeterministicCore.CoreInstances.addr DeterministicCore.CoreInstances.pos
  let t : Wit (DescentGeneric.τ D) := DescentGeneric.wit0 true true (fun _ => y1) (fun _ _ _ => .zero) (fun _ _ => [])
  refine ⟨⟨fun _ => DescentGeneric.s D, fun _ => DescentGeneric.k0 D, fun _ => y1, fun _ => A1, fun _ => false,
    fun _ => (DescentGeneric.s D).aux0.nu, fun _ => False, fun _ _ => t,
    fun g _ => DeterministicCore.CC (DescentGeneric.s D) ev y1 A1 g t (fun _ _ => []) (fun _ _ => ()),
    DeterministicCore.SubP.point () 1 zero_le_one, fun _ => DeterministicCore.SubP.point () 1 zero_le_one⟩, rfl, rfl,
    ⟨⟨fun _ => ev, fun _ => (), fun _ _ _ _ => [], fun _ _ _ _ => (), fun _ => DescentGeneric.wf ok, fun _ => DescentGeneric.loc ok,
      fun _ => DescentGeneric.decEv_ok D _ _ _, fun _ g => (DeterministicCore.CoreInstances.addr_ok g).2, fun _ _ => Iff.rfl⟩⟩,
    by simp [DeterministicCore.SubP.point],
    ⟨z _ (fun a => Bool.false_ne_true a.1.2), fun g => by simp, fun g => z _ (fun a => a.1),
      fun g => z _ ?_, fun g => z _ (fun a => a)⟩, fun g h => h.2.2 ⟨rfl, trivial⟩, ?_⟩
  · rintro ((⟨g', _, _, _, a⟩ | ⟨a, _, b⟩) | ⟨j, a, b, c⟩)
    · exact a rfl
    · exact b a.2
    · exact c (Eq.trans (Eq.symm a) b)
  · show ¬ (HiddenCounter.OdometerExamples.S.Cur (HiddenCounter.OdometerExamples.N2 0) ∨ HiddenCounter.OdometerExamples.S.Old (HiddenCounter.OdometerExamples.N2 0))
    unfold HiddenCounter.Sys.Cur HiddenCounter.Sys.Old; decide +kernel
/-- the key-free circuit holds at every g for a Bad+ merge whose J-child is incremented -/
theorem nonvac_cc (g : Fin 3) : ∃ (ε : DeterministicCore.Ev (DescentGeneric.τ D)) (lk : ε.Lk), ∃ h t sc co,
    DeterministicCore.DecCorrectEv (DescentGeneric.s D) ε (DescentGeneric.k0 D) lk ∧ DeterministicCore.Loc (DescentGeneric.s D) ∧ (ε.addr g).length = ε.del ∧
    DeterministicCore.CC (DescentGeneric.s D) ε y1 h g t sc co ∧ t.b = false ∧ (DescentGeneric.s D).Bad () y1 := by
  have st := HiddenCounter.OdometerExamples.nonvac_step
  refine ⟨DeterministicCore.idealEv (DescentGeneric.s D) (DescentGeneric.k0 D) (DescentGeneric.encP D) 2 DeterministicCore.CoreInstances.addr DeterministicCore.CoreInstances.pos, (), _, _, _, fun _ _ => (),
    DescentGeneric.decEv_ok D _ _ _, DescentGeneric.loc ok, (DeterministicCore.CoreInstances.addr_ok g).2,
    DeterministicCore.completeness_all (DescentGeneric.s D) _ id (fun _ _ => ()) (fun _ _ => rfl) DeterministicCore.CoreInstances.addr_ok y1
      (DescentGeneric.wit0 false false (fun j => (j, HiddenCounter.OdometerExamples.o2)) (fun _ _ _ => .zero) (fun _ _ => []))
      ⟨fun h => absurd h Bool.false_ne_true, fun _ => ⟨rfl, st.1, _, st.2.1, rfl⟩, fun _ => ⟨rfl, rfl⟩,
        fun _ _ r _ _ b => ⟨?_, rfl⟩, fun _ => rfl,
        fun _ hg _ => ⟨DescentGeneric.k0 D, y1, (DescentGeneric.s D).zrho, fun h0 => absurd (List.mem_singleton.2 h0) hg,
          fun _ => rfl, fun _ => Or.inr ⟨rfl, rfl⟩⟩⟩ _ g, rfl, bad1⟩
  have : r ≤ 9 := b
  show 0 + r ≤ 9 + 1
  omega
end CounterNonvacuity
/-! a system in which OrderErr can hold (Mrg0 = True): all hypotheses of same_eC and ext_soundness_break hold -/
namespace CounterBreaks
def D : DescentGeneric.DS where
  Y := Bool × HiddenCounter.Bits
  W := Bool
  Td := Unit
  Ch := Bool
  y0 := (false, [])
  w0 := false
  c1 := false
  L := 9
  Base := fun y w => y.1 = w
  Mrg := fun y ys _ => True ∧
    (ys (!(ys false).1)).2.length = HiddenCounter.OdometerExamples.S.len 0 ∧ ∃ N, HiddenCounter.OdometerExamples.S.Inc (ys (!(ys false).1)).2 N ∧ y.2 = N 0
  Bad := fun _ y => y.1 = true ∧ ¬ HiddenCounter.OdometerExamples.S.Lat y.2
  J := fun _ _ ys _ => !(ys false).1
  le := fun _ _ _ => True
  P := fun _ y => HiddenCounter.OdometerExamples.S.P y.2
  td := ()
def plus : Plus (DescentGeneric.s D) (DescentGeneric.k0 D) HiddenCounter.OdometerExamples.S Bool where
  x := fun y => y.1
  sig := fun y => y.2
  Bad0 := fun x => x = true
  le0 := fun _ _ => True
  Base0 := fun x w => x = w
  Mrg0 := fun _ _ _ => True
  J0 := fun _ xs _ => !xs false
  J_eq := fun _ _ _ => rfl
  L_eq := rfl
  P_eq := fun _ => rfl
  bad := fun _ => Iff.rfl
  le := fun _ _ => Iff.rfl
  base := fun _ _ => Iff.rfl
  mrg := fun _ _ _ h => h
theorem ok : D.OK := ⟨fun y => (rank_ok plus HiddenCounter.OdometerExamples.wf y).1, fun y => (rank_ok plus HiddenCounter.OdometerExamples.wf y).2,
  fun _ => trivial, fun _ _ _ _ _ => trivial⟩
theorem cut0 (r : ℕ) : DescentGeneric.cutc D r DescentGeneric.Cell.zero = DescentGeneric.Cell.zero := by unfold DescentGeneric.cutc; split <;> rfl
theorem bit1 (k y a x rho) : (DescentGeneric.s D).bit k y a x rho (1 : Fin 3) = a (1 : Fin 3) :=
  if_neg (by show (1 : Fin 3) ∉ [(0 : Fin 3)]; decide)
theorem inv (k i N y0) : ∀ f m (A : Arr (DescentGeneric.τ D)) y h, (A 1).a.y.1 = false → (A 1).d = .zero →
    ((DescentGeneric.s D).outOf k i y0 ((DescentGeneric.s D).unroll k i N f m A y h) 1).a.y.1 = false := by
  intro f
  induction f with
  | zero => intro m A y h _ _; rfl
  | succ f ih =>
    intro m A y h h1 h2
    have hd : (DescentGeneric.s D).decA k ((DescentGeneric.s D).rk k.td y) A 1 = DescentGeneric.gp D := by
      show DescentGeneric.dec D _ (DescentGeneric.cutc D _ (A 1).d) = _
      rw [h2, cut0]; rfl
    rw [Sys.unroll]
    split_ifs
    · simp only [Sys.outOf]
      split
      · rw [bit1]; exact h1
      · rfl
    · simp only [Sys.outOf, Sys.flat]; rw [bit1]; exact h1
    · simp only [Sys.outOf, Sys.flat]; rw [bit1]; unfold bits; rw [hd]; rfl
    · exact ih _ _ _ _ (by rw [hd]; rfl) (by rw [hd]; rfl)
def y1 : D.Y := (true, HiddenCounter.OdometerExamples.N2 0)
def t0 : Wit (DescentGeneric.τ D) := DescentGeneric.wit0 false false (fun _ => (false, HiddenCounter.OdometerExamples.o2)) (fun _ _ _ => .zero) (fun _ _ => [])
theorem nonvac_break : ∃ h t, ∃ nu : Nu (DescentGeneric.τ D), (DescentGeneric.s D).WF (DescentGeneric.k0 D) ∧ (DescentGeneric.s D).C y1 h nu.g t ∧
    (DescentGeneric.s D).Bad () y1 ∧ (DescentGeneric.s D).Viol (DescentGeneric.k0 D) (DescentGeneric.s D).dg y1 h nu ∧ (DescentGeneric.s D).ClosErr () y1 t := by
  have st := HiddenCounter.OdometerExamples.nonvac_step
  have wf := DescentGeneric.wf ok
  have hr : (DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1 ≤ 9 := (Sys.rk_rng wf y1).2
  have hm : D.Mrg y1 (fun _ => (false, HiddenCounter.OdometerExamples.o2)) false := ⟨trivial, st.1, _, st.2.1, rfl⟩
  have hb : (DescentGeneric.s D).Bad () y1 := ⟨rfl, st.2.2.2.1⟩
  have hf := fun u => Sys.out_fits wf (y := y1) (g := (0 : Fin 3)) (t := t0)
    (k1 := (DescentGeneric.s D).trunc ((DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1) (DescentGeneric.k0 D)) (u := u) hr
  refine ⟨DescentGeneric.hOf y1 0 t0, _, ⟨(0 : Fin 3), (0 : Fin 3), (), fun j => DescentGeneric.hOf y1 0 t0
      ((DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1) ((DescentGeneric.s D).pp (0 : Fin 3) (0 : Fin 3) j), fun _ => ()⟩, wf,
    DescentGeneric.C_mk y1 0 false false _ (fun _ _ _ => .zero) (fun _ _ => []) (fun h => absurd h Bool.false_ne_true)
      (fun _ => hm) (fun _ r _ h => by show 0 + r ≤ D.L + 1; omega), hb,
    ⟨⟨rfl, rfl⟩, fun j => ⟨?_, rfl⟩, fun hc => ?_⟩, hm, hb, fun h => Bool.false_ne_true h.1.1.1⟩
  · have a := hf ((DescentGeneric.s D).pp (0 : Fin 3) (0 : Fin 3) j)
    have b : DescentGeneric.cutc D _ _ = _ := wf.cut_id _ _ a
    have a' : DescentGeneric.depth _ + (_ + 1) ≤ 9 + 1 := a
    show DescentGeneric.depth (DescentGeneric.cutc D _ _) + 1 + _ ≤ 9 + 1
    rw [b]; omega
  · have c := hc.1.1 rfl
    rw [← DescentGeneric.clBad_fixpoint ok _ rfl] at c
    have c1 : (DescentGeneric.dec D true (DescentGeneric.encP D ((DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1) ((DescentGeneric.s D).out y1 (0 : Fin 3) t0
      ((DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1) ((DescentGeneric.s D).trunc ((DescentGeneric.s D).rk (DescentGeneric.k0 D).td y1) (DescentGeneric.k0 D)) (1 : Fin 3)))).a.y.1 = true := c.1.1
    rw [DescentGeneric.dec_enc _ _ (hf (1 : Fin 3))] at c1
    unfold Sys.out at c1
    rw [if_neg (show ¬ t0.b = true from Bool.false_ne_true), inv _ _ _ _ _ _ _ _ _ rfl rfl] at c1
    cases c1
end CounterBreaks
end RankedRecords.CounterCompiler
#print axioms RankedRecords.CounterCompiler.rank_ok
#print axioms RankedRecords.CounterCompiler.same_eC
#print axioms RankedRecords.CounterCompiler.ext_soundness_break
#print axioms RankedRecords.CounterCompiler.ext_soundness_ext
#print axioms RankedRecords.CounterCompiler.adm_iff_dRank
#print axioms RankedRecords.CounterCompiler.CounterNonvacuity.ordered
#print axioms RankedRecords.CounterCompiler.CounterNonvacuity.closed
#print axioms RankedRecords.CounterCompiler.CounterNonvacuity.nonvac
#print axioms RankedRecords.CounterCompiler.ext_soundness_cc
#print axioms RankedRecords.CounterCompiler.ext_soundness_prob
#print axioms RankedRecords.CounterCompiler.CounterNonvacuity.check1
#print axioms RankedRecords.CounterCompiler.CounterNonvacuity.ext1
#print axioms RankedRecords.CounterCompiler.CounterNonvacuity.nonvac_prob
#print axioms RankedRecords.CounterCompiler.CounterNonvacuity.nonvac_cc
#print axioms RankedRecords.CounterCompiler.CounterBreaks.nonvac_break

import Vrf.Lattice.Proof.Secrecy.Sum
import Vrf.Lattice.Proof.Secrecy.Mixed
import Vrf.Lattice.Proof.Walk.Main
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Lattice.Proof.Lifts.Main
import Vrf.Lattice.Proof.Claims
import Vrf.Aborts.Main
import Vrf.Core.Main
import Vrf.Qrom.Played
/-! # The seven rows, and the two forms of Theorem 4 -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Vrf.Core Quantum Qrom Claims

theorem ok : Sets Ok :=
  have l := Streams.Main.sets.1
  ⟨⟨allSized.1, l _ (by simp), by unfold Claims.Fits; decide, by decide, by decide⟩,
    ⟨allSized.2.1, l _ (by simp), by unfold Claims.Fits; decide, by decide, by decide⟩,
    ⟨allSized.2.2.1, l _ (by simp), by unfold Claims.Fits; decide, by decide, by decide⟩,
    allSized.2.2.2, l _ (by simp), by unfold Claims.Fits; decide, by decide, by decide⟩
theorem room : Room ⟨cat1, 144, 11180⟩ 135 99 134 103 1020 149 0.17 0.1 0.71 ∧ Room ⟨cat1, 132, 10830⟩ 135 90 134 103 1020 149 0.17 0.1 0.71 ∧
    Room ⟨cat3, 140, 15390⟩ 199 98 128 102 1530 212 0.17 0.1 0.71 ∧ Room ⟨cat3, 128, 14900⟩ 199 93 128 102 1530 212 0.17 0.1 0.71 ∧
    Room ⟨cat5, 148, 20480⟩ 255 98 128 102 2040 276 0.17 0.71 0.1 ∧ Room ⟨cat5, 136, 19860⟩ 255 93 128 102 2040 276 0.17 0.71 0.1 ∧
    Room ⟨tight, 172, 13220⟩ 135 129 134 135 1020 149 0.15 0.1 0.71 := by decide +kernel
/-- The rates of Theorem 3. -/
def Rates : Prop := Succeeds cat1 0.17 ∧ Succeeds cat3 0.17 ∧ Succeeds cat5 0.17 ∧ Succeeds tight 0.15
/-- What a row needs of its set. -/
def Row (P : Params) (a b c : ℕ) (r : ℚ) : Prop := ∀ (logD E : ℕ) [NeZero P.q] {ψ root last lucky twice t t'},
  Step6.Bears ⟨P, logD, E⟩ ψ lucky twice → Room ⟨P, logD, E⟩ root last a b c lucky r t t' → ReachedWith ⟨P, logD, E⟩ ψ root last
theorem sets (hops : Hops) (tags : Lemma7) (rates : Rates) : Row cat1 134 103 1020 0.17 ∧ Row cat3 128 102 1530 0.17 ∧
    Row cat5 128 102 2040 0.17 ∧ Row tight 134 135 1020 0.15 := by
  obtain ⟨s1, s3, s5, s9⟩ := Walk.Main.shortWhole
  obtain ⟨w1, w3, w5, w9⟩ := Walk.Main.ready
  obtain ⟨⟨-, t1⟩, ⟨-, t3⟩, ⟨-, t5⟩, -, t9⟩ := tags
  obtain ⟨a1, a3, a5, a9⟩ := rates
  obtain ⟨o1, o3, o5, o9⟩ := ok
  have c1 : ((0.17 : ℚ) : ℝ) = 0.17 := by norm_num
  have c2 : ((0.15 : ℚ) : ℝ) = 0.15 := by norm_num
  have c3 : ((134 : ℕ) : ℝ) = 134 := rfl
  have c4 : ((128 : ℕ) : ℝ) = 128 := rfl
  rw [← c1] at a1 a3 a5; rw [← c2] at a9; rw [← c3] at s1 s9; rw [← c4] at s3 s5
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ => reached hops Aborts.claim ⟨_, _, _⟩ o1 s1 w1 (by norm_num) t1 a1,
    fun _ _ _ _ _ _ _ _ _ _ => reached hops Aborts.claim ⟨_, _, _⟩ o3 s3 w3 (by norm_num) t3 a3,
    fun _ _ _ _ _ _ _ _ _ _ => reached hops Aborts.claim ⟨_, _, _⟩ o5 s5 w5 (by norm_num) t5 a5,
    fun _ _ _ _ _ _ _ _ _ _ => reached hops Aborts.claim ⟨_, _, _⟩ o9 s9 w9 (by norm_num) t9 a9⟩
theorem rows (hops : Hops) (tags : Lemma7) (rates : Rates) : Moduli fun S _ root last => Reached S root last :=
  have ⟨s1, s3, s5, s9⟩ := sets hops tags rates
  have ⟨n1, n2, n3, n4, n5, n6, n7, _⟩ := numbers
  have ⟨r1, r2, r3, r4, r5, r6, r7⟩ := room
  ⟨s1 _ _ n1.bears r1, s1 _ _ n2.bears r2, s3 _ _ n3.bears r3, s3 _ _ n4.bears r4, s5 _ _ n5.bears r5, s5 _ _ n6.bears r6, s9 _ _ n7.bears r7⟩
/-- The numbers of a row with Gaussian noise. -/
def WideRow (S : Step6) (root last a b c lucky k : ℕ) (r t t' : ℚ) : Prop :=
  S.Checks 5.1216 lucky 0 k ∧ 64 * S.E ≤ 5 * S.M ∧ Room S root last a b c lucky r t t'
instance (S root last a b c lucky k r t t') : Decidable (WideRow S root last a b c lucky k r t t') := by unfold WideRow; infer_instance
theorem Row.wide {P a b c r} (s : Row P a b c r) [NeZero P.q] {logD E root last} (lucky k t t')
    (h : WideRow ⟨P, logD, E⟩ root last a b c lucky k r t t') : ReachedWith ⟨P, logD, E⟩ (gauss 3.2) root last :=
  s _ _ (h.1.bears h.2.1) h.2.2
theorem wideRows (hops : Hops) (tags : Lemma7) (rates : Rates) : WideModuli fun S _ root last => ReachedWith S (gauss 3.2) root last :=
  have ⟨s1, s3, s5, s9⟩ := sets hops tags rates
  ⟨s1.wide 149 3 0.1 0.71 (by decide +kernel), s1.wide 149 3 0.1 0.71 (by decide +kernel), s3.wide 212 4 0.1 0.71 (by decide +kernel),
    s3.wide 212 4 0.1 0.71 (by decide +kernel), s5.wide 276 4 0.71 0.1 (by decide +kernel), s5.wide 276 4 0.71 0.1 (by decide +kernel),
    s9.wide 149 3 0.1 0.71 (by decide +kernel)⟩

variable {S : Step6} [NeZero S.P.q] {ψ : PMF ℤ} {root last : ℕ}
theorem fair {P : Params} {A : Attacker _ _ (Reply P) Prop} {q d h N : ℕ} (c : A.Caps Sum.isLeft 1 q d h) (n : Sends Sum.isLeft A.shadow N) :
    Fair P A.shadow q d h N := ⟨(plays _ _ _ _ _ _ _ _ _ _).1 A _ c (fun _ => id) fun _ => id, n⟩
theorem Fair.same {P : Params} {D D' : Player P Prop} {q d h N : ℕ} (F : Fair P D q d h N) (e : ∀ z, Same (D' z) (D z)) : Fair P D' q d h N :=
  ⟨((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ F.1).2.1 _ id _ e, fun z => calls_same (fun σ h s => (e z σ h s).symm) (F.2 z)⟩
theorem ReachedWith.secrecy (r : ReachedWith S ψ root last) : S.SecrecyWith ψ root last := fun rule p =>
  ⟨Lifts.still _ _ _, fun _ q d h N c n l => (r rule p _ q d h N (fair c n) l).2⟩
theorem ReachedWith.pseudorandom (r : ReachedWith S ψ root last) (t : Step6.TestLifts S.P) : S.PseudorandomWith ψ root last := by
  intro rule p U μ A q d h N c n l
  have one (b) := let ⟨c', n', e⟩ := t rule b A q d h N c n; (r rule p _ q d h N ((fair c' n').same e) l).2
  refine ((Core.deltaHides _ _ U μ).1 (simulator S.P rule) _ _).trans ((add_le_add (one true) (one false)).trans_eq ?_)
  ring
theorem Reached.all (r : Reached S root last) : S.Secrecy root last ∧ S.Pseudorandom root last ∧ S.Lifts ∧ Step6.TestLifts S.P :=
  ⟨(claims_tern S).1 ▸ r.secrecy, (claims_tern S).2.1 ▸ r.pseudorandom (Lifts.testLifts _), Lifts.lifts _, Lifts.testLifts _⟩
theorem theorem4_of (r : Moduli fun S _ root last => Reached S root last) : Theorem4 :=
  let ⟨a, b, c, d, e, f, g⟩ := r; ⟨a.all, b.all, c.all, d.all, e.all, f.all, g.all⟩
end Vrf.Lattice.Secrecy

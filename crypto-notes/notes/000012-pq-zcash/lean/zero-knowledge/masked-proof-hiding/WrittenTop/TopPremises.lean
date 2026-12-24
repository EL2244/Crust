import WrittenTop.FrontLaw
/-! The written-out top meets the premises of the main theorems. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {P : Slot K} {Z : MkG K Cell P} {N : Core K Msg Cell S} {dX : S → T3 K} {pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))} {Rel : S → (ℕ → T2 K) → Prop} {Y : Pre K Cell} {x : S} {enc : List K → Msg}
  {Fq : Subfield K} {Mc Ac Rc : ℕ → Prop} {JR : Finset ℕ} {p0 : ℕ} {η : N.L0.H} {f p f' p' : ℕ → K} (z : Z.TZ N Y Fq Mc Ac Rc JR p0) {cs : ℕ → Cell} {X1 X2 W1 W2 o1 b1 b1' o2 F F'}
variable [Nonempty Cell] {U : Up N} {Nn Sn St V : Type} [AddCommGroup V] [LinearOrder Nn]
  {ε : ℝ} (h : Z.OK N pre Rel ε ∧ Z.PreOK pre Rel Y x enc) (hd : ∀ m, N.dK (enc m) = (m.getD · 0)) (H : ∀ g U, AL enc g (Y.q U) (pre x))
include z h hd H
/-- HypWI feeds wi_true_coins; Hyp and MassTop (mass q^-4) feed sim_bound_true_top, seeded_wi_top -/
theorem premises (m0 : Mc 0) (g0 : ∀ a : Fin N.L0.c.n, N.L0.c.gen a 0 = 1) (n4 : 4 ≤ N.L0.np) {D0} (B0 : Z.BdA N dX Y x Fq p0 D0) {z1 : K} (g1 : z1 ≠ 0 ∧ z1 ≠ 1)
    {I : MaskedHiding.Iop _ _ _ Cell Nn Sn St _ _ V} (R : Z.Runs N dX pre Rel Y x enc Fq Mc Ac Rc JR p0 U D0 z1 I) {m' : ℝ} (hk : Reproofs.Universal I.key) (hs : ∀ s, I.salt.w s ≤ m') :
    I.HypWI m' ∧ (I.s < I.n → (∀ i < I.n, ∀ j < I.n, I.num i = I.num j → i = j) → (∀ cs, cs.length = I.s → I.pass cs = I.ps) → I.Hyp m' ∧
      ∀ {Wd Dg Rc' : Type} (Hs : MaskedHiding.Hsh _ Cell Nn St Wd _ _ V Dg Rc') (wd : List K → Wd) (p' : ℝ), (Function.Injective fun v : Fin 4 → K => wd (List.ofFn v)) → 1 < U.n0 →
        (∀ T d a ms o, ms.length + 1 = U.n0 → Hs.ab T d (a :: ms) o = wd a.1) → (∀ cs y, cs.length + 1 = U.n0 → I.pass cs y) →
        (∀ st, ((Reproofs.Law.unif Cell).Pr fun y => I.nxt y = st) ≤ p') → MaskedHiding.MassTop I Hs ((Nat.card K : ℝ) ^ 4)⁻¹ p') := by
  have al : ∀ l, I.InP l → l ≠ [] → Z.Alive N dX pre Y x enc Fq Mc JR p0 U l := fun l a n => by
    cases l with | nil => exact (n rfl).elim | cons u l => exact R.go _ a.2.2
  have gz : ∀ l, I.InP l → U.n0 < l.length → zAt N U l ≠ 0 ∧ zAt N U l ≠ 1 := fun l a n => by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, k, -⟩ := al l a (by rintro rfl; cases n); exact k n
  have cl : ∀ md D, Z.BdA N dX Y x Fq p0 D → I.Cols (Z.prv N dX pre Y x enc Fq Mc Ac Rc U md D) := fun md D B =>
    ⟨col_unif z m0 g0 B, fun ω cs j a e => opens_ok md j a cs (R.opens _ _ ▸ e)⟩
  have cw : ∀ D, I.R D → I.Cols (I.P D) := fun D r => R.real D ▸ cl _ _ (let B := R.valid D r; ⟨B.mem, B.fix, B.pad, B.rab⟩)
  refine ⟨⟨hk, hs, cw, fun D D' l r r' a _ => ?_⟩, fun lt num ps => ⟨⟨hk, hs, cw, fun y _ => R.star y ▸ cl _ _ B0, lt, num, ps, fun D y l r _ a pl _ => ?_⟩,
    fun Hs wd p' inj n1 ab pa nx => ⟨U.n0 - 1, by rw [R.step]; omega, ⟨fun a => wd a.1, fun T d a ms o e => ab T d a ms o (by omega), fun D l ms u r a e => ?_⟩, fun cs y e => pa cs y (by omega), nx⟩⟩⟩
  · have k := fun D (r : I.R D) => fed_law z h hd H (R.valid D r) B0 (al l a) (y := if U.n0 < l.length then zAt N U l else z1) (by split_ifs with k; exacts [gz l a k, g1]) fun k => (if_pos k).symm
    rw [R.real, R.real]; exact (k D r).trans (k D' r').symm
  · have pz : ∀ l, I.Plan y l → U.n0 < l.length → cfn l (U.n0 + 1) = y := fun l => by
      induction l with
      | nil => exact fun _ n => by cases n
      | cons u l ih =>
        intro b n
        by_cases k : l.length = U.n0
        · rw [← k, (cfn_cons u l).2]; exact b.2 (k.trans R.step.symm)
        · simp only [List.length_cons] at n; rw [(cfn_cons u l).1 _ (by omega)]; exact ih b.1 (by omega)
    rw [R.real, R.star]
    refine fed_law z h hd H (R.valid D r) B0 (al l a) (by split_ifs with k; exacts [k, g1]) fun k => ?_
    have := gz l a k
    rw [zAt, pz l pl k] at this ⊢; exact (if_pos this).symm
  · obtain ⟨ψ, k1, k2⟩ := mass4 z h hd H (R.valid D r) n4 (al l a (by rintro rfl; simp at e; omega)) (by omega)
    have q := k2.E fun a d => if a = ms ∧ wd (List.ofFn d) = u then 1 else 0
    rw [R.real]
    simp only [prv, Reproofs.Law.Pr, k1]
    refine (le_of_eq (by convert q)).trans ?_
    rw [← Reproofs.Law.E_mul]
    refine Reproofs.Law.E_mono _ fun ω => ?_
    split_ifs with k
    · simp only [k, true_and, mul_one]
      by_cases n : ∃ d : Fin 4 → K, wd (List.ofFn d) = u
      · obtain ⟨d, rfl⟩ := n
        have : ∀ a : Fin 4 → K, wd (List.ofFn a) = wd (List.ofFn d) ↔ a = d := fun a => inj.eq_iff
        simp only [this]
        have w := Reproofs.Law.w_unif d
        rw [Reproofs.Law.w_eq] at w
        exact le_of_eq (by convert w; simp [Nat.card_fun])
      · push Not at n; simp only [n, if_false, Reproofs.Law.E_const]; positivity
    · simp only [k, false_and, if_false, Reproofs.Law.E_const, mul_zero, le_refl]
end MkG
end TowerProofs

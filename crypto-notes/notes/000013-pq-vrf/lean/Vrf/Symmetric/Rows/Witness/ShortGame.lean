import Vrf.Symmetric.Rows.ShortGame
import Vrf.Symmetric.Rows.Top
import Vrf.Symmetric.Rows.Proof.EndingRows
import Vrf.Symmetric.Rows.Witness.Digests
import Vrf.Symmetric.Quantum.Witness.Figures
import Vrf.Symmetric.Quantum.Witness.Budgets
/-! # The 128-bit form: the two quantum theorems joined at the page's circuit -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Ascon128
open Common hiding beside right put
open Nizk (rom)
open AsconVrf (Calling)
open Quantum.Witness (Within turning)
set_option exponentiation.threshold 600
/-- Within the work 2^100, δ is at most the error of hiding, 2^-128, 2^-110 and the advantage at Ascon's
permutation, which is at most 2^-11 at an ideal one, and at most the split bound, with the player's calls of P counted. One query on P in superposition is admitted. -/
theorem short_joined (In : Type) (Γ c z co sa H dg n₀ one ε) (hq : ((short In).form Γ (shortCircuit In Γ.K) 9 c z co sa).QHides H dg n₀ one ε)
    (Y : Type) (μ : PMF Y) : let D := (short In).told Γ (shortCircuit In Γ.K) 9 c z co sa H dg n₀ 0
    let ρ := Env.random fun _ : Hash In => unif Block; let M := shortBeside In (Pt.Ans (R := (shortCircuit In Γ.K).rel) (X := ((short In).form Γ _ 9 c z co sa).X))
    (turning (D.outputs Y)).Meets 1 1 0 0 ∧ Within (2 ^ 32) (2 ^ 32) (2 ^ 64) (2 ^ 64) ∧
    ∀ (A : Calling (D.outputs Y)) q d h n, A.Meets q d h n → Within q d h n → let B := inMode (passedOn D μ A)
      (D.simulator Y (unif _) (unif _)).delta (Normal.world (rom ρ Pt.law) _ μ) (fun _ => μ) A.real ≤
        ε D.M.stuck (work q d h) n (work q d (h + n + 1)) + 1 / 2 ^ 128 +
        M.keyed.telling (Core.beside (rom ρ Pt.law) (.fixed (both Ascon.P))) (unif _) (unif _) B + 1 / 2 ^ 110 ∧
      Ideal.Mode.Budget B q d h q d (h + 2 * n + 1) n ∧
      M.keyed.telling (M.world (fun _ => unif _) (.random Pt.law)) (unif _) (unif _) B ≤
        min (1 / 2 ^ 11) (Ideal.split q d h n (2 / 2 ^ 128) (1 / 2 ^ 128) + 1 / 2 ^ 64) := by
  intro D ρ M
  have ex : (short In).Exact (shortCircuit In Γ.K) (Size.dm 9 + 1) := short_exact In
  refine ⟨(Quantum.Witness.budgets.2 _ _ _).1, Quantum.Witness.counts, fun A q d h n u w => ?_⟩
  obtain ⟨m, l⟩ := Top.shortGame In Γ _ 9 c z co sa H dg n₀ 0 ex Y μ A q d h n u
  have s := (Top.quantum _ _ _ (short In) Γ _ 9 c z co sa H dg n₀ 0 ρ one ε (unif _) (unif _) _ ex (short_opens In)
    (Quantum.Lifting.tabled_random _ _) (by positivity) AsconVrf.spread_block hq Y μ A.real q d h n m.1 m.2).2
  have z₀ : (short In).zero ρ ≤ 1 / 2 ^ 128 := (steady_of_tabled (Quantum.Lifting.tabled_random _ all)).one fun g => by
    rw [Math.fixed_pr]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((short_meets (In := In)).zero g)
  have n0 := n.cast_nonneg (α := ℝ)
  have r := Quantum.Witness.root 110 (x := work q d h * (1 / 2 ^ 320))
    ((mul_le_mul_of_nonneg_right (w.work (c := h) (by linarith)) (by positivity)).trans (by norm_num))
  refine ⟨s.trans (add_le_add (add_le_add (add_le_add le_rfl z₀) l.1.le) r), l.2.1,
    le_min ((l.2.2.2 (2 ^ 100) w.1 (le_trans ?_ w.2.1) (w.work (by push_cast; linarith)) (by norm_num)).trans ?_)
      (l.2.2.1.trans (add_le_add (min_le_left ..) ?_))⟩
  · unfold Core.work; push_cast; gcongr; linarith
  · have := Quantum.Witness.root 12 (x := 16 * (2 : ℝ) ^ 100 / 2 ^ 128) (by norm_num)
    generalize √(16 * (2 : ℝ) ^ 100 / 2 ^ 128) = x at this ⊢
    norm_num at this ⊢; linarith
  · have c := AsconVrf.choose_le w.1
    have y := w.work (c := (h + 2 * n + 3 : ℕ)) (by push_cast; linarith)
    have y0 : 0 ≤ work q d (h + 2 * n + 3 : ℕ) := sq_nonneg _
    have a := pow_le_pow_left₀ y0 y 2
    have b := pow_le_pow_left₀ y0 y 3
    have := w.few
    linarith
/-- The premise on hiding holds at both sets of the table for hashed trees, with digests, a hashed salt and keyed coins. -/
theorem short_hides (In : Type) [Finite In] (κ : Cipher.Dg) : ∀ x ∈ [(12, 118), (9, 114)], ∀ Γ, Γ = Crt.even x.1 x.2 →
    let L := (short In).form Γ (shortCircuit In Γ.K) 9 17 { keyedSizes x.2 9 with covers := true } (.keyed () κ) .hashed
    L.QHides (digests (S := L.S) L.R L.X) id rfl true fun t W n W' => salted (2 ^ 128) (L.spread 128) (L.fibre 128) L.co.load t W n
      (meet L.sa L.co n W') + chained (L.R.more + 3) (Fintype.card L.z.D) W n := by
  rintro ⟨τ, b⟩ hx Γ hΓ L
  have v : Even Γ τ b := even (by revert hx; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> decide) hΓ
  let R := short In
  have := (short_meets (In := In)).finite.1
  have fs : Finite R.St := Finite.of_injective (β := R.In × R.PK × R.Val × R.D × R.H) (fun s => (s.x, s.pk, s.y, s.d, s.h))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl
  have hH : Fintype.card L.Head = 128 := Fintype.card_fin _
  have fin : Finite (Pt (S := L.S) L.R L.X) := @Normal.Trees.Witness.finite_pt L.S L.R L.X fs (inferInstanceAs (Finite Unit))
    (inferInstanceAs (Finite Unit)) inferInstance inferInstance
  have ex : (short In).Exact (shortCircuit In Γ.K) (Size.dm 9 + 1) := short_exact In
  have := (leanSalted L 128 ⟨v.exact, Circuit.graded _ ex.graded, fin, trivial⟩ rfl (by rw [hH]; simp [L, ZMod.card])).2
  simpa only [hH] using this
/-- The mode's key and values are those of the row, at Ascon's permutation; a test gets the key only at the key. -/
theorem shortBeside_pin (In Z : Type) (V : Z → Type) : let M := (shortBeside In V).keyed; let C := ((short In).frame V).keyed
    M.keygen.via (Ideal.drop (both Ascon.P)) = C.keygen ∧ (∀ pk k x, (M.value pk k x).via (Ideal.drop (both Ascon.P)) = C.value pk k x) ∧
    (∀ k, M.offset k = k) ∧ ∀ z, (shortBeside In V).counts z := ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- A call of the permutation reaches the oracle of the mode, and the reduction is that of the 136-bit form. -/
theorem inMode_pin (In Z : Type) (V : Z → Type) : (∀ a (f : Ascon128.Block → Prop) pk, inMode (In := In) (V := V) (fun _ => .ask (.inr a) fun y => .ret (f y)) pk =
      .ask (.inl (.inr a)) fun y => .ret (f y)) ∧
    ∀ (D : Told (AsconVrf.Ans AsconVrf.direct In) V) (Y : Type) (μ : PMF Y) A, passedOn D μ A = AsconVrf.passed D μ A :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
end Vrf.Symmetric.Rows

import Vrf.Symmetric.Rows.Proof.SumFigure
/-! # The premises of the figures hold at each set -/
noncomputable section
namespace Vrf.Symmetric.Rows.QFig
open Classical Vrf.Core Vole Qrom Fintype
open Common hiding beside right
theorem sizes_exist {S : Shape} (R : Rel S.K S.Wit S.Pad) [Finite R.St] (f : Finite (Script R (Option R.St))) (b d : ℕ) : ∃ z : Sizes, Grinds z b d ∧
    Nonempty (R.St × z.Sent ↪ z.Salt) ∧ Nonempty (Script R z.Salt ↪ z.D) :=
  ⟨{ Salt := Option R.St, Sent := Unit, D := Option (Script R (Option R.St)), Key := Cipher.Dg, counters := 2 ^ 32, num := 2 ^ (b - 64) / d, den := 2 ^ 64,
      covers := false, binds := false, finSalt := .ofFinite _, finD := .ofFinite _ },
    ⟨rfl, rfl, rfl, card_dg⟩, ⟨⟨fun s => some s.1, fun _ _ e => Prod.ext (Option.some.inj e) rfl⟩⟩, ⟨.some⟩⟩
theorem two_calls {I Q M : Type} {A : Q → Type} {RM : M → Type} {x : Q} {m : M} {f : RM m → Prop} (i : I) (r : A x) (q d) :
    let p : I → Prog _ (Two A RM) Prop := fun _ => left (call x) >>= fun _ => f <$> right (call (R := RM) m)
    Played Sum.isLeft Sum.isLeft 1 q d 1 p ∧ Sends Sum.isLeft p 1 ∧ ¬ Sends Sum.isLeft p 0 :=
  ⟨(playing.1 ..).2.2.1 _ fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun u => nomatch ((u i).2 r).1⟩
/-- At each set of SumFigure there are sizes, a salt and points for transcripts. A player that calls an oracle and asks for a proof
has the counts, and 2^80 queries in 2^10 layers with 2^64 requests are within the work 2^100. -/
theorem sumFigure_met : let In := Bits (Fin 256)
    (∀ x ∈ [(17, 121, 18), (9, 115, 17)], ∀ Γ, Γ = Crt.even x.1 x.2.1 → ∃ z r κ i e, Grinds z x.2.1 15 ∧
      let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K; let co := Coins.keyed r κ; let sa := Salting.direct i
      let L := R.form Γ C 15 x.2.2 z co sa; let D := R.told Γ C 15 x.2.2 z co sa (running (S := L.S) L.R L.X e) e rfl (0 : Blk)
      let A : (D.outputs Cipher.Dg).Player Prop := fun _ => left (call (.inl (.inl (.inl 0)))) >>= fun _ =>
        (·.1.isSome) <$> right (call (R := (D.outputs _).Reply) (.act (.prove 0 0 ())))
      Played Sum.isLeft Sum.isLeft 1 (2 ^ 80) (2 ^ 10) 1 A ∧ Sends Sum.isLeft A 1 ∧ ¬ Sends Sum.isLeft A 0) ∧
    Core.work (2 ^ 80) (2 ^ 10) (2 ^ 90 + 3 * 2 ^ 64 + 1) ≤ 2 ^ 100 := by
  intro In
  refine ⟨fun x hx Γ hΓ => ?_, ?_⟩
  · clear hΓ
    let R := Aes.aesSum In
    have := (sum_meets (In := In)).finite.1
    have fs : Finite R.St := Finite.of_injective (β := In × R.PK × R.Val × R.D × R.H) (fun s => (s.x, s.pk, s.y, s.d, s.h))
      fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl
    let S := Γ.lean (Fin 128) (Fin 1728) Empty (Bits (Fin (8 * x.2.2))) (Size.dm 15) 4
    have : Finite S.First := inferInstance
    have : Finite (R.St × Option R.St × S.First × Unit) := inferInstance
    have : Finite ((Fin 4 → Γ.K) × (Fin 4 → Γ.K) × Unit) := inferInstance
    have : Finite ((Fin (Size.dm 15) → Γ.K) × Γ.K) := inferInstance
    obtain ⟨z, g, ⟨i⟩, ⟨e⟩⟩ := @sizes_exist S (Aes.aesSumCircuit (In := In) Γ.K).rel fs (@Finite.instProd _ _ ‹_› (inferInstanceAs
      (Finite (Option ((Fin 4 → Γ.K) × (Fin 4 → Γ.K) × Unit) × (Fin 1 → Option Unit) × Option ((Fin (Size.dm 15) → Γ.K) × Γ.K))))) x.2.1 15
    refine ⟨z, Classical.arbitrary _, Classical.arbitrary _, i, e, g, ?_⟩
    intro R C co sa L D A
    exact two_calls (fun _ => by exact 0) (by exact (0 : Blk)) ..
  · have a : √((2 : ℝ) ^ 90 + 3 * 2 ^ 64 + 1) ≤ 2 ^ 46 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have b : √((2 : ℝ) ^ 80 * 2 ^ 10) ≤ 2 ^ 45 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    exact (pow_le_pow_left₀ (by positivity) (add_le_add a (mul_le_mul_of_nonneg_left b zero_le_two)) 2).trans (by norm_num)
end Vrf.Symmetric.Rows.QFig

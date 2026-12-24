import OneKey.Definitions
import Shared.Cryptography.Ideal.Distinguishing

/-!
# First properties of the advantage
-/

namespace OneKey
open Cryptography Equiv

variable {ι X K K' : Type} [Finite ι] [DecidableEq ι] [Finite X]
  {key : Law K} {cipher : K → (ι → Perm X) → Perm X} {qe qp : ℕ} {ε : ℝ}

/-- The supremum in the definition of `Adv` is a true one: a bound on it is a bound for every distinguisher. -/
theorem Adv_le_iff :
    Adv key cipher qe qp ≤ ε ↔ ∀ D, IsDistinguisher qe qp D → D.advantage (realWorld key cipher) idealWorld ≤ ε := by
  have : Nonempty {D : QueryAlg (Query ι X) X Bool // IsDistinguisher qe qp D} := ⟨⟨.ret true, trivial, fun _ => trivial⟩⟩
  rw [Adv, ciSup_le_iff ⟨1, by rintro _ ⟨D, rfl⟩; exact D.val.advantage_le_one _ _⟩, Subtype.forall]

theorem advantage_le_Adv {D : QueryAlg (Query ι X) X Bool} (hD : IsDistinguisher qe qp D) :
    D.advantage (realWorld key cipher) idealWorld ≤ Adv key cipher qe qp := Adv_le_iff.1 le_rfl D hD

theorem Adv_le_one : Adv key cipher qe qp ≤ 1 := Adv_le_iff.2 fun D _ => D.advantage_le_one _ _

theorem Adv_nonneg : 0 ≤ Adv key cipher qe qp :=
  (abs_nonneg _).trans (advantage_le_Adv (D := .ret true) ⟨trivial, fun _ => trivial⟩)

theorem Adv_mono {qe' qp' : ℕ} (he : qe ≤ qe') (hp : qp ≤ qp') : Adv key cipher qe qp ≤ Adv key cipher qe' qp' :=
  Adv_le_iff.2 fun _ hD => advantage_le_Adv ⟨hD.1.mono he, fun i => (hD.2 i).mono hp⟩

/-- In proving a bound on the advantage, we may assume that it is less than 1. -/
theorem Adv_le_of_lt_one (h : ε < 1 → Adv key cipher qe qp ≤ ε) : Adv key cipher qe qp ≤ ε :=
  (lt_or_ge ε 1).elim h Adv_le_one.trans

/-- A key schedule can be counted as part of the key or as part of the cipher. -/
theorem Adv_map (key : Law K') (schedule : K' → K) :
    Adv (key.map schedule) cipher qe qp = Adv key (fun k => cipher (schedule k)) qe qp := rfl

/-- It can only help the distinguisher to be told something about the key. -/
theorem Adv_bind_le (hint : Law K') (key : K' → Law K) :
    Adv (hint.bind key) cipher qe qp ≤ hint.ex fun a => Adv (key a) cipher qe qp := by
  refine Adv_le_iff.2 fun D hD => le_trans (le_of_eq ?_) (hint.abs_ex_sub_le fun a => advantage_le_Adv hD)
  rw [Law.ex_const]
  rfl

/-- Coins do not help the distinguisher. -/
theorem randomized_le_Adv (D : Law (QueryAlg (Query ι X) X Bool)) (hD : ∀ d ∈ D.support, IsDistinguisher qe qp d) :
    |(D.ex fun d => (realWorld key cipher).pr (d.run · = true)) - D.ex fun d => idealWorld.pr (d.run · = true)| ≤
      Adv key cipher qe qp := by
  rw [← Law.ex_sub]
  exact (D.abs_ex_le _).trans (D.ex_le_const_support fun d hd => advantage_le_Adv (hD d hd))

end OneKey

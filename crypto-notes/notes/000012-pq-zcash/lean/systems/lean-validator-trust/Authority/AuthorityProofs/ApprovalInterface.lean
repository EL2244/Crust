import Authority.AuthorityProofs.ApprovalAlgebra
import Authority.ApprovalTables.AesTable
import Authority.ApprovalTables.RoundPoints
import Validator.Spec
/-! What the approval gives to the join (proved as ByteValidator.apV : ApV). -/
namespace ByteValidator
open _root_.ByteValidator.Core
noncomputable def mA : ℝ := 9 / 2 ^ 129
/-- chk co rt m2 m3 and keep co m2 m3 place column read the first two coins co. Each round errs with chance at most mA. -/
structure ApI (T : ApTab) (hm : Str) where
  chk : Str → Str → Str → Str → Prop
  keep : Str → Str → Str → ℕ → Str → Prop
  know : ∀ (rt : Str) (f : ℕ → Str), 112 ≤ rt.length → Core.Safe (8 * mA) (fun _ _ => True) (fun (ms : List Str) as => let co := acoin 0 as[0]! ++ acoin 1 as[1]!
    chk co rt ms[0]! ms[1]! → mA < (U Ans).P (fun a => ∀ p ∈ apPlaces (acoin 2 a), keep co ms[0]! ms[1]! p (f p)) →
    ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ sl rt 0 112 = lk hm k (vk z)) 2 [] []
  words : ∀ (as m : Str) g (ac : Str), as.length = 180 → m.length = 32 → ac.length = 1454 → let W := T.words as m g ac; let pl := ((apPlaces (ac.drop 1232)).getD · 0)
    ApLow (W.a2[·]!) as m g pl ∧ ∀ rt m2 m3 col, ApAlg (W.a2[·]!) W.p5 rt m2 m3 col →
      chk (ac.take 1232) rt m2 m3 ∧ ∀ q < 37, keep (ac.take 1232) m2 m3 (pl q) (col q)
def ApV : Prop := ∀ (T : ApTab) hm, T.test hm → Nonempty (ApI T hm)
end ByteValidator

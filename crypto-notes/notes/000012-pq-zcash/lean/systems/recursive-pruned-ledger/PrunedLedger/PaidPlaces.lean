import PrunedLedger.SupplyLocality
import PrunedLedger.PruneChecks
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {ch : WChain}
theorem Wd.place {b b' : List WForm} {rest : WChain} (W : Wd T H (ch ++ (b ++ b') :: rest)) : Wd T H (ch ++ [b]) := by
  have s : (forms (ch ++ [b])).Sublist (forms (ch ++ (b ++ b') :: rest)) := by simp [forms, List.zipIdx_append]
  have s' : (forms (WChain.pub (ch ++ [b]))).Sublist (forms (WChain.pub (ch ++ (b ++ b') :: rest))) := by
    rw [forms_pub, forms_pub]; exact s.map _
  refine ⟨W.1.sublist (sub_flat _ s'), W.2.1.sublist s', fun x hx => (W.2.2 x (s.subset hx)).imp_right
    (.imp_right fun C j hj => ?_)⟩
  obtain ⟨ℓ, q, v, a⟩ := C j hj
  have l : ℓ ≤ ch.pub.length := by have := forms_lt hx; simp at this ⊢; omega
  refine ⟨ℓ, q, ?_, fun s hs f hf hb m => a s hs f hf hb ((((sub_flat _ s').filter _).map _).subset m)⟩
  rw [WChain.pub, List.map_append, ← WChain.pub, (an_app _ l).1, (an_app _ l).2] at v ⊢; exact v
end PrunedLedger.M

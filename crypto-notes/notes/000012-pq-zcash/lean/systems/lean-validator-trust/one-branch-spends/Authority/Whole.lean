import Validator.Whole
import Authority.SerialReads
import Authority.AuthorityProofs.RealCalls
import Authority.AuthorityProofs.SpendSupply
/-! Reals, Given, Calls, Serial, Whole for theW. -/
open Classical
namespace ByteValidator
theorem ownTags {g p} (o : RoleCalls.Own g p) : RealCalls.Own g p := o.imp_left (mt fun h => by
  unfold SetUp at h; unfold SetUpTags
  split_ifs at h ⊢
  exacts [h.imp_right fun m => List.map_subset _ (by decide) m, h])
variable {X : Type} (M : Mods X) (hm : Files X → Str) (dev : Files X → Device)
theorem realsW : Reals (mkW M hm dev).1 := fun c fl r _ _ bs A => (RoleCalls.allW (fun p j o => A p j (ownTags o).1) M hm dev c fl r bs).1
open TapeTheorems ByteValidator.Core SealLevels CallFormat Finset in
theorem givenW : Given (mkW M hm dev).1 := fun c fl g0 A T N h => by
  have one : ∀ S : Finset Str, (U Ans).P (lab · ∈ S) ≤ #S * (1 / 2 ^ 256) := fun S => (Law.P_mono _ fun a x => ⟨_, x, rfl⟩).trans
    ((Law.P_exists _ S fun k a => lab a = k).trans ((sum_le_card_nsmul _ _ _ fun k _ => (P_unif _).trans_le (lab_law k)).trans (by rw [nsmul_eq_mul])))
  have two := (one (g0.map fun z => (z.1.drop 8).take 32).toFinset).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((List.toFinset_card_le _).trans_eq (List.length_map _))) (by positivity))
  have all := union (T := T) (fun _ _ => _) (fun _ _ _ _ => rfl) fun _ _ => two
  rw [chance, Pr, mean_pair]
  refine Law.E_le _ fun r => (E_pair _).trans_le ((Law.E_mono _ fun ω => Law.E_le _ fun _ => ind_mono fun n => by_contra fun x =>
    n (RoleCalls.allW (fun p j o _ => ?_) M hm dev _ _ _ _).1.symm).trans (all.trans_eq (by rw [sum_const, card_fin, nsmul_eq_mul]; ring)))
  cases e : g0.lookup p with
  | none => rfl
  | some y =>
    obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 e
    have m : (p, y) ∈ g0 := m ▸ List.mem_append_right _ (.head _)
    obtain ⟨q, a, u, v⟩ := ((h _ m).resolve_left (ownTags o).1).elim o.2
    obtain ⟨i, -, -, rfl, -⟩ := tab_src (G_eq ω T ▸ u :)
    exact (x ⟨i, List.mem_toFinset.2 (List.mem_map.2 ⟨_, m, v⟩)⟩).elim
theorem extraW : Reals theW.1 ∧ Given theW.1 ∧ Calls theW.1 ∧ Serial theW.1 ∧ Whole theW.1 :=
  ⟨realsW _ _ _, givenW _ _ _, calls apart (realsW _ _ _), serialW, whole_of supplyW (realsW _ _ _) (givenW _ _ _)⟩
end ByteValidator
#print axioms ByteValidator.extraW

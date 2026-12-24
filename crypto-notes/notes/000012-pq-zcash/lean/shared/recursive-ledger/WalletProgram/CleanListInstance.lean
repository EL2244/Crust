import WalletProgram.IssuedCards
import PaymentPages.StandardRowPage
/-! A clean list exists: the calls of two accounts that one device issues. Cubing modulo 2^255 - 19 stands in for the hashes and for key generation, and the KEM is a toy. -/
namespace LedgerRules.HushGames.OnceLinks.CleanList
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
def mix (t : Nat) (l : List W4) : W4 := .ofNat ((.z :: l).foldl (fun a x => (a + x.toNat + 2 ^ 100) ^ 3 % (2 ^ 255 - 19)) t)
def kem : PS W4 := ⟨0, 0, 0, 0, fun _ => [], fun _ => true, fun _ m => ([], m), fun k _ => k.1, fun x _ => x, fun _ => 0, fun _ _ => true⟩
def prim : Prim := { id := 1, H := fun t => mix (512 + t), keygen := fun s p => Codec.toLE 32 (mix 1024 [.ofNat (Codec.ofLE s), .ofNat (Codec.ofLE p)]).toNat }
def S : Setup := let G := hQuad .stdEight false true 1 1 1
  ⟨prim, ⟨mix, numW, W4.lt⟩, ⟨[rowB kem .z], ps1 kem, 8⟩, rowB kem .z, [], G, fun _ => (G, fun _ _ => true), {}, cfNet prim 1 [], fun s => mix 1025 [s], fun s => (mix 1026 [s], mix 1027 [s]),
    fun _ _ _ _ => none, .z, (·.par), fun _ _ => true, fun _ => 1, 1, 24, 16, fun _ => mix 1028, fun _ => true⟩
/-- single account number i of the seed 7 -/
def acct (i : Nat) : Ac := let l := S.o.num i; let k := KL S (ChainCircuits.sub S.o (sd S (.ofNat 7)) 0 [l])
  ⟨.ofNat 7, ⟨true, l, 1, 1, 0, root S.o DomainTagNumber.kn 4 [S.o.H DomainTagNumber.kl [k.1, k.2]], .z, k.1, .z⟩, [k], [], [TransparentLane.pkOf prim 7 (lab prim l [1, 1, 0, 0, 1])]⟩
def calls : Cs := .join [(acct 0).calls S, (acct 1).calls S]
/-- the length of the longest chain of listed calls below a call -/
def rank (x : Call) : Nat := let d := [1, 2, 2, 3, 0, 5, 10, 9, 3, 9, 5, 6, 7, 8, 4, 8, 7, 6, 5]; let e := [0, 3, 0, 1, 1, 0, 1, 4, 5, 0]; (d ++ d ++ e ++ e).getD (calls.list.idxOf x) 0
theorem good : Good S calls := by
  have s : ∀ x ∈ calls.list, ∀ y ∈ calls.list, x.meet y = true → x.val S = y.val S → x = y := by decide +kernel
  have r : ∀ x ∈ calls.list, ∀ y ∈ calls.list, (y.val S).any x.ins.contains = true → rank y < rank x := by decide +kernel
  refine ⟨fun x u y v _ m p q => s x u y v m (p.trans q.symm), by decide +kernel, by decide +kernel, fun l u h => eq_nil_iff_forall_not_mem.2 fun x m => ?_,
    ⟨by decide +kernel, by decide +kernel⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩⟩
  induction e : rank x using Nat.strongRecOn generalizing x with
  | _ n ih => have ⟨y, v, f⟩ := h x m; exact ih _ (e ▸ r x (u m) y (u v) f) y v rfl
theorem pre : Pre S := ⟨fun _ _ a b e => num_inj 0 .z a b e, by decide, fun _ _ => Nat.lt_of_lt_of_eq (Codec.ofLE_lt (Codec.toLE 32 _)) (by rw [Codec.length_toLE])⟩
theorem ok (i) (h : i < 8) : (acct i).Ok S :=
  ⟨rfl, rfl, by show 1 ≤ 1 ∧ 1 ≤ 16; omega, rfl, rfl, fun _ => ⟨rfl, by simp [acct], fun u m => mem_singleton.1 m ▸ pre.pk .., rfl⟩, fun _ => ⟨rfl, rfl, by simp [acct], i, h, rfl⟩, nofun⟩
/-- the hypotheses of tag_eq and lam_au, on a list that holds two accounts with different keys -/
theorem met : Good S calls ∧ Pre S ∧ (∀ i < 2, ((acct i).calls S).Sub calls ∧ cardC S (acct i).s (acct i).c ⊆ calls.D ∧ (acct i).Ok S ∧ (acct i).zk ≠ []) ∧
    ((acct 0).key S).au ≠ ((acct 1).key S).au := by
  refine ⟨good, pre, fun i h => ?_, by decide +kernel⟩
  have p : ((acct i).calls S).Sub calls := Cs.Sub.rfl.of_join (by obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
                                                                  all_goals simp)
  exact ⟨p, inC p, ok i (by omega), by simp [acct]⟩
#print axioms met
end LedgerRules.HushGames.OnceLinks.CleanList

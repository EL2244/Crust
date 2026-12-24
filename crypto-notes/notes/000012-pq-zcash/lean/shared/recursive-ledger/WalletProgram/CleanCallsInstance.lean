import WalletProgram.StandardPrimitives
import WalletProgram.DeviceLinkLaw
/-! With toy hashes and toy key generation on the row of the scanning wallet, the calls of three accounts are clean:
both members of a 2-of-2 account with transparent keys, and a single account of the first member. -/
namespace LedgerRules.HushGames.OnceLinks.Toy
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe WalletNet WalletNet.PlanLaws WalletNet.Standard
set_option maxRecDepth 100000
attribute [local instance] prims
/-- the calls that take the value of a call in l -/
def fed (S : Setup) (l : List Call) : List Call := l.filter fun x => l.any fun y => (y.val S).any x.ins.contains
theorem acyc_of {S : Setup} : ∀ (n : Nat) (a : List Call), n.repeat (fed S) a = [] → ∀ l ⊆ a, (∀ x ∈ l, ∃ y ∈ l, (y.val S).any x.ins.contains) → l = []
  | n, a, e, l, s, c => subset_nil.1 (e ▸ (by
    clear e; induction n with
    | zero => exact s
    | succ n i => exact fun x m => mem_filter.2 ⟨i m, let ⟨y, u, v⟩ := c x m; any_eq_true.2 ⟨y, i u, v⟩⟩ : l ⊆ n.repeat (fed S) a))
/-- a toy hash: fifth powers modulo 2^254 - 245 -/
def mix (t : Nat) (xs : List Nat) : Nat := xs.foldl (fun a x => (a * 7 + x + 11) ^ 5 % (2 ^ 254 - 245)) ((t + 12345678901234567) ^ 5 % (2 ^ 254 - 245))
def hT (t : Nat) (l : List W4) : W4 := .ofNat (mix t (l.map W4.toNat))
def cf := confOf (dial Standard.rowB) Standard.rowB 0
def S : Setup := { setup cf (xOf cf ⟨{ cf.d.P with off := fun _ => false }, .sc, 3, 3, false, false, [], .z, 1, 4, 2, 1024, fun _ => rfl⟩) with
  o := ⟨hT, numW, W4.lt⟩
  net := { FixedLane.prim with H := fun t => hT (1000 + t), keygen := fun a b => Codec.toLE 32 (mix 2000 [Codec.ofLE a, Codec.ofLE b]) }
  KG := fun s => hT 2001 [s], ask := fun s => (hT 2002 [s], hT 2003 [s]) }
def seed (i : Nat) : W4 := hT 3000 [.ofNat i]
def label : W4 := .ofNat 257
def text : Text := ⟨1, 2, 0, 0, [0, 1].map fun i => laneKey S.net (seed i).toNat .z label [1, 2, 0, 0, 2]⟩
def roster : Roster W4 := let R : Roster W4 := ⟨label, text.lz S.net, 2, [0, 1].map fun i => myLeaf S.o (KL S) (sd S (seed i)) label, []⟩
  { R with cs := [0, 1].map fun i => myShare S.o (sd S (seed i)) R }
def member (i : Nat) : Ac := acN S (seed i) roster (some text)
def accounts : List Ac := [member 0, member 1, ac1 S (seed 0) 0]
def calls : Cs := .join (accounts.map (·.calls S))
instance {H z} {D : List (Safe.Call W4)} : Decidable (NC H z D) := decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
instance (x : Ac) : Decidable (x.Ok S) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩⟩
theorem pre : Pre S := ⟨fun a b x y e => by
    have k : ∀ a : Nat, a < 2 ^ 256 → (numW a).toNat = a := fun a l => by
      have : ((a : Int) % 2 ^ 256).toNat = a := by omega
      rw [numW, this, W4.toNat_ofNat l]
    rw [← k a x, ← k b y]; exact congrArg W4.toNat e, by decide +kernel,
  fun _ _ => Nat.lt_of_lt_of_eq (Codec.ofLE_lt _) (by rw [show ∀ a b, (S.net.keygen a b).length = 32 from fun _ _ => Codec.length_toLE ..])⟩
theorem oks : ∀ x ∈ accounts, x.Ok S ∧ x.zk ≠ [] := by decide +kernel
theorem good : Good S calls :=
  have s : ∀ x ∈ calls.list, ∀ y ∈ calls.list, x.val S = y.val S → x = y := by decide +kernel
  ⟨fun x u y v _ _ p q => s x u y v (p.trans q.symm), by decide +kernel, by decide +kernel, acyc_of 16 _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem sub : ∀ x ∈ accounts, (x.calls S).Sub calls := fun _ m => Cs.Sub.rfl.of_join (mem_map_of_mem m)
/-- The hypotheses of lam_au, tag_eq and key_eq hold together. The two members share one key and differ in their transparent keys; the single account has another key and another tag. -/
theorem clean : Good S calls ∧ Pre S ∧ (∀ x ∈ accounts, x.Ok S ∧ x.zk ≠ [] ∧ (x.calls S).Sub calls ∧ cardC S x.s x.c ⊆ calls.D ∧ x.c.n < 2 ^ 256 ∧ x.c.place < 2 ^ 256) ∧
    ((member 0).key S).au = ((member 1).key S).au ∧ (member 0).lk S ≠ (member 1).lk S ∧ ((member 0).key S).au ≠ ((ac1 S (seed 0) 0).key S).au ∧
    (member 0).c.tag S.o S.b0.d (sd S (seed 0)) ≠ (ac1 S (seed 0) 0).c.tag S.o S.b0.d (sd S (seed 0)) :=
  ⟨good, pre, fun x m => ⟨(oks x m).1, (oks x m).2, sub x m, inC (sub x m), by have := small pre (oks x m).1; omega⟩, by decide +kernel⟩
end LedgerRules.HushGames.OnceLinks.Toy
#print axioms LedgerRules.HushGames.OnceLinks.Toy.clean

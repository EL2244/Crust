import WalletProgram.GameEnds
import WalletProgram.HeaderCodec
import WalletProgram.KeyLength
import PaymentPages.StandardRowPage
/-! The standard configuration: stdEight, one recursive row (r = tmax = 16), fin 100; any history dials h. Set holds up to one test on KEM keys. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable (h : Nat × Nat × Nat) (pin : W) (as : List String)
def dB : Dial := { dialQuad (fun _ => .stdEight) (fun _ => h) 0 0 ⟨[(1, [(vsDf (psN 8 2), true)])], psN 8 2, 8⟩ with up := none, lim := { two := true, ev := 2 ^ 21 } }
/-- the one-time authority under the solo signer -/
def auB : Auth := { ChainCircuits.box with au := fun o s => (solo o s (o.H 300 [s])).au o 4 }
def cfB : Conf := { confOf (dB h) as 0 with tb := ⟨[rowB (psN 8 2) pin], ps1 (psN 8 2), 8⟩, dq := 4, fin := 100, au := auB }
abbrev xB := xOf (cfB h pin as) (rowB (psN 8 2) pin)
/-- KEM keys of 49 words that pass their test -/
structure Ports : Prop where (ek : ∀ s, ((psN 8 2).ek s).length = 49 ∧ (psN 8 2).ok ((psN 8 2).ek s) = true)
variable (p : Ports)
attribute [local irreducible] psN Par.chid opsQuadK FixedLane.start
theorem builtB : Built (cfB h pin as) (xB h pin as) (Par.stdEight.chid 1) fun _ => h := by
  have b n : br (setup (cfB h pin as) (xB h pin as)) n = rowB (psN 8 2) pin := rfl
  have s c : ((cfB h pin as).d.sel c).P = .stdEight := rfl
  have o : (cfB h pin as).d.o = opsQuadK 1 _ _ p12C := rfl
  have u : (cfB h pin as).d.up = none := rfl
  refine ⟨⟨rfl, ?_, fun c => ?_, fun n => ?_, ?_⟩, o, ⟨rfl, (by decide : 32 - 12 ≤ 24)⟩, ?_, fun c => ?_, fun n => ?_⟩
  · rw [o]; exact opsQuad_num _ _ _ _
  · rw [s]; exact stdEight_ok
  · rw [b, s]; rfl
  · rw [s]; rfl
  · exact fun _ m => absurd (u.symm.trans m) (Option.some_ne_none _).symm
  · rw [s]; rfl
  · rw [b]; exact ⟨(by decide : 16 < 2 ^ 32), rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
theorem allB : DefaultFormat.all (cfB h pin as).tb.tab = [vsDf (psN 8 2)] := rfl
theorem readyB : Ready (cfB h pin as) (xB h pin as) (Par.stdEight.chid 1) fun _ => h :=
  ⟨builtB h pin as, okB _ pin, rfl, rfl, rfl, (by decide : 4 ≤ 6), rfl, fun _ => rfl, by rw [allB]; exact fun _ m => mem_singleton.1 m ▸ .head _, key_lt⟩
include p
theorem setB : Set (cfB h pin as) (xB h pin as) (Par.stdEight.chid 1) fun _ => h :=
  ⟨readyB h pin as, rfl, rfl, fun _ _ e => bne_iff_ne.1 (Bool.and_eq_true_iff.1 e).1, by rw [allB]; exact forall_mem_singleton.2 ⟨(by decide : 0 < 49), p.ek⟩⟩
/-- The ends on the standard configuration, full (st = false) and streaming -/
theorem ends_B (st) : ∀ g ∈ [Game.loss, .show, .keys, .consent, .once, .told], Meets (linkK (cfB h pin as) (xB h pin as) st).prog ((setB h pin as p).calls st) g := by
  simp only [forall_mem_cons]; exact ⟨loss_end _ st, show_end _ st, keys_end _ st, consent_end _ st, once_end _ st, told_end _ st, nofun⟩
omit p in
theorem oneB (z : h.1 ≠ 0 ∧ 0 < h.2.1 ∧ 1024 ≤ h.2.2) (m : 0 < kn as "feem" 1 ∧ kn as "feem" 1 ≤ 10 ^ 4) : OneRow (cfB h pin as) (rowB (psN 8 2) pin) h :=
  ⟨⟨_, rfl⟩, rfl, okB _ pin, by simp [cfB, Table.live, rowB, vsDf, Vs.s, psN, psB, PS.wide]; decide, rfl, rfl, (by decide : 4 ≤ 6), m, rfl, z, by decide⟩
/-- standard history dials (13, 8, R) with 1024 ≤ R, 0 < feem ≤ 10^4, branch 1 on every lane and KEM keys that pass their test: the net is Ok, Real, and the games are met -/
theorem std_games {R} (r : 1024 ≤ R) (m : 0 < kn as "feem" 1 ∧ kn as "feem" 1 ≤ 10 ^ 4) (b : ∀ y, FixedLane.br y = 1) (st) : let cf := cfB (13, 8, R) pin as; let X := xB (13, 8, R) pin as
    (setup cf X).Ok ∧ (setup cf X).Real 1 (fun r => b3 ⟨r.toArray⟩) hh X.KG X.ask X.RX ∧ ∀ g ∈ [Game.loss, .show, .keys, .consent, .once, .told], Meets (linkK cf X st).prog ((setB _ pin as p).calls st) g :=
  have o := oneB (13, 8, R) pin as ⟨nofun, Nat.succ_pos _, r⟩ m; ⟨setup_ok o b codH, setup_real' o b, ends_B _ pin as p st⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.std_games
#print axioms WalletNet.PlanLaws.oneB
#print axioms WalletNet.PlanLaws.ends_B

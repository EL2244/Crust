import WalletProgram.PlanSourceLaws
import WalletProgram.EqualPicksHost
import WalletProgram.LinkEnds
/-! LawQ and LawPk on linkK. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool} {F : Fam (setup cf X).o (setup cf X).b0.par (setup cf X).Hs} {sp} (t : FitH cf X F sp) (t' : FitP cf X F sp) {U : Univ (linkK cf X st).prog} {Y} (i : U.In Y) {a : OnceLinks.Cs}
  (s1 : (heldC cf X st F sp Y).Sub a) (s2 : (planC cf X st F sp Y).Sub a) (gd : OnceLinks.Good (setup cf X) a) {G : HushGames.Env (netW cf X)}
include t t' i s1 s2 gd in
theorem lawQ (O : OnceLinks.DOk F) (off : ∀ k, cf.d.P.off k = false) (sb : (OnceLinks.callsK (specK off) F G Y).Sub a) (sn : (nameC cf X st Y).Sub a) : ConsentProgram.LawQ (linkK cf X st) (readK cf X st) U G :=
  ⟨law_src, fun _ => law_most, law_ends t' O off i s2 sb sn gd, fun _ => law_ownQ t t' i s1 s2 gd⟩
include t t' i s1 s2 gd in
theorem lawPk {V : OnceLinks.DSpec (linkK cf X st).prog} (O : OnceLinks.DOk F) (sb : (OnceLinks.callsK V F G Y).Sub a) : ConsentProgram.LawPk (readK cf X st) U G :=
  ⟨fun _ _ _ _ _ => nofun, fun h => ⟨by simp only [actK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h; rfl, mem_map.1 (lawS_src h)⟩,
    OnceLinks.law_lab O i gd sb, fun h _ u B p _ => law_spent t t' i s1 s2 gd h u B p⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.lawQ
#print axioms WalletNet.PlanLaws.lawPk

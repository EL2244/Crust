import WalletProgram.ProgramOnNet
import WalletProgram.CallList
/-! LawW.salt on the recursive design, under two premises on the run's forms: evidence reads back as written or not at all; the digest of two facts does not collide. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames List
variable (cf : Conf) (X : Xt) (st : Bool)
def coinK (a : AK) (co : W) (z : Fact W × Wit W) : List W := [key cf.d.o a.vr 8 0, co, b3 (enc z)]
def callsS (_ : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs :=
  { X := Y.st.flatMap fun t => t.2.out.flatMap fun | .send _ f => Y.st.flatMap fun s => s.2.s.core.toList.flatMap fun c => c.k.flatMap fun a => Y.word.flatMap fun co => f.tb.map fun z => .host "leaf" (coinK cf a co z) | _ => [] }
variable {cf X st}
/-- a form that left a host of U, made by a host of U under a coin of U -/
def SaltOwn (U : Univ (linkK cf X st).prog) (f : OnceLinks.Form) : Prop := (∃ t s, U.st t ∧ .send s f ∈ t.2.out) ∧ ∃ g k w q a y b co, U.host g k ∧ f = formK cf w ∧ U.word co ∧ makeK cf X a k q y b co = some w
def SaltPre (U : Univ (linkK cf X st).prog) : Prop := (∀ w (e e' : Evd), SaltOwn U (formK cf (.inl w)) → w.ev = enc e → dec (enc e) = some e' → e' = e) ∧
  ∀ f f', SaltOwn U f → SaltOwn U f' → ∀ z ∈ f.tb, ∀ z' ∈ f'.tb, b3 (enc z) = b3 (enc z') → z.1.item cf.d.o = z'.1.item cf.d.o
theorem gives_salt : OnceLinks.Gives (callsS cf X st) fun _ U => SaltPre U → ∀ f f', SaltOwn U f → SaltOwn U f' → ∀ x ∈ (netW cf X).salt f, ∀ y ∈ (netW cf X).salt f', x.1 = y.1 → x.2 = y.2 := by
  refine ⟨fun G Y => ⟨nofun, nofun, nofun, forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun o _ => ?_⟩, fun G ms a _ s k pre => ?_⟩
  · cases o <;> simp only [forall_mem_flatMap, forall_mem_map, not_mem_nil, false_imp_iff, implies_true]; intros; rfl
  have I := of_in G ms
  have z {f} (so : SaltOwn (.of G ms) f) : ∀ x ∈ (netW cf X).salt f, ∃ l, OnceLinks.Call.host "leaf" l ∈ a.list ∧ hh "leaf" l = x.1 ∧ ∃ z ∈ f.tb, l[2]? = some (b3 (enc z)) ∧ x.2 = z.1.item cf.d.o := fun x mx => by
    have ⟨⟨t, n, p, o⟩, g, ks, w, q, b, y, d, co, ⟨h, u, ⟨c, v, e⟩, _⟩, ef, cw, m⟩ := so
    unfold makeK at m; split at m
    · rename_i ak _ _ ha; dsimp only at m; split at m; rotate_left; cases m
      have r : f.co = f.tb.map (hh "leaf" <| coinK cf ak co ·) := by cases (Option.filter_eq_some_iff.1 m).1; have pr := fun e' => pre.1 _ _ e' (ef ▸ so) rfl; rw [ef]; simp only [formK, Fm.wire]; cases t : (dec (enc (_ : Evd)) : Option Evd); rfl; cases pr _ t; rfl
      have mx : x ∈ f.co.zip (f.tb.map (·.1.item cf.d.o)) := mx; rw [r, zip_map'] at mx; obtain ⟨j, mj, rfl⟩ := mem_map.1 mx
      exact ⟨_, mem_append_right _ (s.X (mem_flatMap.2 ⟨_, I.st p, mem_flatMap.2 ⟨_, o, mem_flatMap.2 ⟨_, I.st u, mem_flatMap.2 ⟨c, Option.mem_toList.2 v, mem_flatMap.2 ⟨ak, e ▸ mem_of_getElem? ha, mem_flatMap.2 ⟨co, I.word cw, mem_map_of_mem mj⟩⟩⟩⟩⟩⟩)), rfl, j, mj, rfl, rfl⟩
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; subst ef; cases mx
  intro f f' p q x mx y my e; obtain ⟨l, a1, a2, _, a4, a3, a5⟩ := z p x mx; obtain ⟨l', b1, b2, _, b4, b3, b5⟩ := z q y my
  cases (OnceLinks.Call.host.inj (k.same _ a1 _ b1 _ rfl (congrArg some a2) (congrArg some (b2.trans e.symm)))).2; rw [a5, b5]; exact pre.2 _ _ p q _ a4 _ b4 (Option.some.inj (a3.symm.trans b3))
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.gives_salt

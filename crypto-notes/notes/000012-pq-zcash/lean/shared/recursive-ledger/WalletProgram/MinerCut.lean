import WalletProgram.LiveScreenEnd
/-! The cut on miners, in plain terms: each pack's evidence is one word of 32 bytes, and byte strings are below 2^56. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable {cf : Conf} {X : Xt} {st : Bool} {U : Univ (linkK cf X st).prog}
variable (cf) in
def Words (a : List OnceLinks.Blk) : Prop := ∀ b c, b :: c <:+ a → (b.2.1.length < 2 ^ 56 ∧ b.2.2.length < 2 ^ 56) ∧ ∀ e ∈ evs (cf.d.sel (cf.d.hi c.length)).P b.2.1, e.length = 32
theorem rd_b {l : Bytes} (h : l.length < 2 ^ 56) : Rds getB (nB l.length ++ l) ⟨l.toArray⟩ := fun p s => by
  unfold getB; rw [append_assoc, rd_n 8 _ h (by decide) p]; dsimp only; rw [if_pos (by simp [ByteArray.size]; omega), length_append, Nat.add_assoc]; congr 2
  split; (cases l; rfl; contradiction)
  refine ByteArray.ext ?_; rw [WalletNet.cut, ByteArray.data_extract, Nat.min_eq_left (by simp [ByteArray.size]), Nat.min_eq_left (by simp [ByteArray.size]), ← append_assoc, ← Nat.add_assoc, ← length_append]; simp [-length_append, -append_assoc]
theorem dec_raw {b : OnceLinks.Blk} (h : b.2.1.length < 2 ^ 56 ∧ b.2.2.length < 2 ^ 56) : dec (rawOf b) = some ((⟨b.2.1.toArray⟩, ⟨b.2.2.toArray⟩) : ByteArray × ByteArray) := by
  have e : rawOf b = ⟨([] ++ ((nB b.2.1.length ++ b.2.1 ++ (nB b.2.2.length ++ b.2.2 ++ [])) ++ [])).toArray⟩ := ByteArray.ext (Array.toList_inj.1 (by
    simp only [rawOf, enc, Cod.put, ByteArray.data_append, Array.toList_append, bl_n]; simp [ByteArray.size, bl_n]))
  have := (rd_b h.1).bind (f := fun a => getB >>= fun b => pure (a, b)) ((rd_b h.2).bind (m := []) fun _ _ => rfl) [] []
  rw [dec, e, show Cod.get _ 0 = _ from this]; simp [ByteArray.size]
theorem check_ev {P o Hs L Ln k s x r} (p : ChainCircuits.checkBytes P o Hs L Ln (fun _ _ => true) s x = .ok r) (d : ∀ a, ∀ e ∈ ChainCircuits.evs P x, k a e = true) : ChainCircuits.checkBytes P o Hs L Ln k s x = .ok r := by
  unfold ChainCircuits.evs at d; unfold ChainCircuits.checkBytes at p ⊢; split at p; cases p; rename_i e; rw [e] at d; split at p; cases p; rename_i g; split at p; rotate_left; cases p
  rw [if_pos ‹_›]; split at p; cases p; rw [if_pos]; simpa using p
  exact all_eq_true.2 fun y m => d _ _ (by rw [mapM_res g]; exact mem_map.2 ⟨_, mem_map_of_mem m, rfl⟩)
theorem reads_word (F : Fit cf X) {a} (ua : U.ch a) (w : Words cf a) : Reads cf X a
  | [], _ => rfl
  | b :: c, s => by
    obtain ⟨z, ev⟩ := w b c s; have u := ch_sfx ua s; have T := (took F u).2.2 _ _ rfl; obtain ⟨i, n, -⟩ := took F u.2; have hx := T.hd.2.2
    have s : (netK cf.d).stOf (nodeK cf X c) = (OnceLinks.state (setup cf X) c).1 := by show (archM _ _).st = _; rw [archM_eq]; exact i.arch.1
    have ln : (OnceLinks.state (setup cf X) c).1.n = c.length := by simpa [n] using (LedgerRules.HostCore.idx_le (fun t => F.ok _) i).1
    have w : (netK cf.d).laneW ⟨b.2.2.toArray⟩ = (unhxK b.1).laneH := (if_pos F.builtLane).trans (by rw [ba_list, T.word.1]; exact (congrArg (·.lane) hx).symm)
    have hw : ((unhxK b.1).anc, (unhxK b.1).wtx) = (b.1.anc, b.1.wtx) := congrArg (fun h => (h.anc, h.wtx)) hx
    have nz : 0 < ByteArray.size ⟨b.2.2.toArray⟩ := Nat.pos_of_ne_zero fun e => by have := T.word.2; rw [show b.2.2 = [] from length_eq_zero_iff.1 e] at this; cases this
    have pl := T.pool; rw [← ln] at pl ev; rw [reads, dec_raw z, spv, show (netK cf.d).builtLane.isSome = true from F.builtLane, dec_raw z, s]; generalize (OnceLinks.state (setup cf X) c).1 = t at *
    simp only [ite_true, Option.filter_some, w, beq_self_eq_true, Option.isSome_some, Bool.true_and, Option.bind_eq_bind, Option.bind_some, hw]
    rw [show (netK cf.d).checkB _ none t _ _ _ = (netK0 (cf.d.sel (cf.d.hi t.n))).checkB (fun _ _ => true) none t ⟨b.2.1.toArray⟩ (some (b.1.anc, b.1.wtx)) ⟨b.2.2.toArray⟩ by
      show cond (cf.d.hi t.n) ((netK0 (cf.d.sel true)).checkB _ _ _ _ _ _) ((netK0 (cf.d.sel false)).checkB _ _ _ _ _ _) = _; cases cf.d.hi t.n <;> rfl]
    have d (e) (m : e ∈ evs (cf.d.sel (cf.d.hi t.n)).P b.2.1) : (dec (α := W) ⟨e.toArray⟩).any (fun _ => true) = true := by simp [dec, Cod.get, getW, ByteArray.size, ev e m]
    simp only [netK0, ba_list]; split
    · simp only [checkTop, pl, Except.bind]; rw [if_pos]; simp [Except.mapError, nz, Except.toOption, pure, Except.pure]; rfl
      exact all_eq_true.2 (forall_mem_map.2 fun y m => d _ (of_mem_zip m).2)
    · obtain ⟨p, q⟩ := (checkBlock_ok ..).1 pl; rw [(checkBlock_ok ..).2 ⟨?_, q⟩]; simp [Except.mapError, Except.bind, nz, Except.toOption, pure, Except.pure]; rfl
      exact check_ev p fun _ => d
theorem leads_word {pk h} (r : Set cf X pk h) {G ms w} (f : G.wf) (u : run (P := (linkK cf X st).prog) G ms = some w) (c : Leads w (Words cf)) : Leads w (Reads cf X) := fun l a t e k =>
  reads_word r.toFit (((play_of (ms := ms) ms.reverse (by simp) (by simpa using u)).winv f).ch a (by simp [e])) (c l a t e k)
/-- screen_end with that cut -/
theorem screen_word {pk h} (r : Set cf X pk h) (fin : cf.fin ≤ 127) {G ms w} (f : G.wf) (sg : G.grps = []) (u : run (P := (linkK cf X true).prog) G ms = some w) (c : Leads w (Words cf))
    (n : ¬(netW cf X).clash (r.liveC G (.of G ms)).list) : ∀ x ∈ w.hosts, x.ln.edit = false → liveS G w x ∧ ∀ a ∈ x.armed, w.pay a.id = none → liveD G w x a := screen_end r fin f sg u (leads_word r f u c) n
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.screen_word
#print axioms WalletNet.PlanLaws.leads_word

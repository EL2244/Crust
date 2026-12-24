import Proof.MessageBounds
import Validator.OuterHashes
set_option maxRecDepth 20000
set_option linter.deprecated false
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables List
attribute [-instance] shpBuilt
attribute [local instance] shpR
attribute [local simp] tsn DomainTagNumber.it DomainTagNumber.nf
variable {F : Fl} {A : Adv} {i n : ℕ} {w : Asg}
theorem base_bd {s} (b : Bd n (s.calls I0R.o ++ unitG h0 s)) : Bd n (stM h0 (.baseStep s)) := by simpa [Cfg.stM, StStep.own, StStep.base] using b
theorem inp_bd {v} : let x := (cutQuad (dial c0).P false true 13 8 16384).inp v; Bd 300 (stM h0 (.baseStep (.v x.1 x.2))) := by
  have s := (VIn.shape_iff _ _ ((cutQuad (dial c0).P false true 13 8 16384).inp v)).2 (Tr.vin.unit_ofVars _ _)
  simp only [VIn.shape, VWit.shape, Bool.and_eq_true, beq_iff_eq, all_eq_true] at s
  exact base_bd (v_bd (N := ((F1 h0).N 0).sc) s.1 ⟨s.2.1.1, fun q m => (s.2.1.2 q m).1⟩ rfl fun _ _ => Bd.nil.cons (by simp))
theorem rows_bd {v k x y} (l : List ℕ) : Bd (5 + l.length * 5) (stM h0 (.g (gw v 4 k x l) y)) := by
  have : Bd _ (coreC I0R.o (dial c0).d 1 (gw v 4 k x l)) := core_bd
  simp only [Cfg.stM, StStep.own, StStep.base, flatMap_nil]; bd; all_goals simp [Gw.out, gTop, okC]
  omega
theorem n_bd {g : LedgerRules.RecursiveRows.Cfg} {w : LedgerRules.RecursiveRows.Wit W4} {rs} (u : g.un = 0 ∧ g.k ≤ 32 ∧ w.kids.length ≤ g.k) (k : ∀ q ∈ w.kids, q.un = [] ∧ q.p.length ≤ 14) (s : ∀ x ∈ w.slots, x.p.length ≤ 17)
    (e : 2 + 49 * g.k + 19 * w.slots.length + 2 * w.walk.length ≤ n) : Bd n ((Step.n g rs w).calls I0R.o ++ unitG h0 (.n g rs w)) := (wit_bd u k s).le e
variable {P : Par} (x : P.lgE = 12)
include x in
theorem k1_bd {v d n rs} : Bd 51 ((Step.n k1 rs (rlW P v d n).w).calls I0R.o ++ unitG h0 (.n k1 rs (rlW P v d n).w)) := n_bd ⟨rfl, by decide, le_rfl⟩ (by simp [rlW, kidW, pth, x]) nofun le_rfl
theorem rl_bd {v k y} : Bd 30000 (stM h0 (.r k (rlW (dial c0).P v 4 16) y)) := by
  have := k1_bd (P := (dial c0).P) (v := v) (d := 4) (n := 16) (rs := [k]) rfl; have : Bd 7 (coreC I0R.o (dial c0).d 1 (rlW (dial c0).P v 4 16).g) := core_bd (os := [8])
  have : Bd (16 * 10) (((rlW (dial c0).P v 4 16).lv.filter (·.e)).flatMap fun x => (Step.s x.y x.w).calls I0R.o ++ unitG h0 (.s x.y x.w)) := (Bd.flat fun x m => by
    obtain ⟨j, -, rfl⟩ := mem_map.1 (mem_filter.1 m).1
    exact s_bd (N := ((F1 h0).N 0).sc.core) (beq_iff_eq.1 (Bool.and_eq_true_iff.1 ((SIn.shape_iff _ _ _).2 (Tr.sin.unit_ofVars _ _))).1)).le (Nat.mul_le_mul_right _ (length_filter_le ..))
  simp only [Cfg.stM, StStep.own, StStep.base, flatMap_cons, flatMap_map, Rl.inn, Rl.out]; bd
  all_goals simp [Lf.dl, rlW, slW]
include x in
theorem w_bd {k m r u vk vs vt vf} (h : k ≤ 32 ∧ m ≤ 8) : Bd 30000 ((wSt I0R.o P k m 128 17 r u vk vs vt vf).flatMap (stM h0)) := by
  rw [wSt, flatMap_cons, flatMap_map]
  exact ((base_bd (n_bd (n := 25000) ⟨rfl, h.1, by simp⟩ (by simp only [forall_mem_map]; simp [x]) (by simp only [forall_mem_flatMap, forall_mem_map]; simp [slW2]) (by simp [sls]; omega))).app (.flat fun _ _ => base_bd (k1_bd x))).le (by simp; omega)
attribute [local irreducible] Bd Cfg.stM wit wSt in
theorem msgs_bd : Bd 40000 (msgsN F A i w) := by
  have x : (dial c0).P.lgE = 12 := rfl
  have o : (os (dial c0) i).length ≤ 2 := by unfold os; split_ifs <;> simp
  refine Bd.app (n := 30000) (m := 10000) ?_ ?_
  · unfold DerivationTables.stp stP; dsimp only; split_ifs <;> try rw [flatMap_singleton]
    exacts [inp_bd.le (by decide), inp_bd.le (by decide), base_bd (n_bd ⟨rfl, by decide, le_rfl⟩ (by simp [mgW, kidW, pth, x]) nofun (show 100 ≤ _ by decide)),
      base_bd (n_bd ⟨rfl, by decide, le_rfl⟩ (by simp [mvW, kidW, pth, x]) (by simp [mvW]) (by simp [mvW, mv, LedgerRules.RecursiveRows.sl, Shp.mw])), rl_bd, (rows_bd _).le (by omega), (rows_bd _).le (by omega),
      w_bd x (by rcases ‹_ ∨ _› with rfl | rfl <;> decide), Bd.nil.le (by decide)]
  · have := (cac_bd (o := I0R.x.o) (v := wit (A.e.g 1).2 decW w) (E := cE (dial c0)) (s := false) (k := 65) x).2.2.2
    unfold cal0 calP; dsimp only; split_ifs
    · bd; all_goals simp [opnL, pws, CompiledCircuits.wordsQuad, gq, Function.comp_def]
    · exact Bd.nil.le (by decide)
    · exact (calC_bd x ⟨rfl, rfl, rfl⟩ ‹_›).le (by decide)
    · bd; all_goals simp
      omega
theorem run_len (m : Msg) : (m.run c0).1.length = (m.2.length + 1) / 2 + 1 := by
  have : ∀ j n f k l, (chunk real 0 10 0 j n f k l).1.length = j + 1 := fun j => by induction j <;> simp [chunk, *]
  exact this ..
theorem heads_n : ∀ x ∈ headsN F A i w, x.1 = 145 ∨ x.1 = 175 := by
  have e : ∀ i, hn i = 145 ∨ hn i = 175 := fun i => by unfold hn; split; exacts [.inl rfl, .inr rfl]
  refine forall_mem_append.2 ⟨forall_mem_cons.2 ⟨e _, forall_mem_map.2 (forall_mem_map.2 fun j m => ?_)⟩, nofun⟩
  have m : j < (kids i).length := by simpa [DerivationTables.ob, DerivationTables.fr, FrameRows.Cfg.kids] using m
  simp only [FrameRows.ln, kn, show (1000 * j + 1000) / 1000 - 1 = j by omega, getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem m]; exact e _
theorem len_flat {α β} {f : α → List β} {l : List α} (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  rw [length_flatMap]; simpa using sum_le_card_nsmul (l.map fun x => (f x).length) n (by simpa)
theorem more_len {pk v} (m : i ∈ ids) : (moreN pk F A i v).length ≤ 256 * capR i := by
  have a := msgs_bd (F := F) (A := A) (i := i) (w := NodeTexts.nar A i (tabA i v)); unfold moreN spellX spell; dsimp only; generalize NodeTexts.nar A i _ = w at *
  have b : (headsN F A i w).length ≤ 33 := by simpa [headsN, FrameRows.heads2, DerivationTables.ob, DerivationTables.fr, FrameRows.Cfg.ks, FrameRows.Cfg.kids] using (by decide : ∀ i ∈ ids, (kids i).length < 33) i m
  have c : ∀ a j k m, (RecursiveGate.chn (cf real) k m a j).2.length = j := fun a j => by induction j <;> simp [RecursiveGate.chn, *]
  have d := len_flat (n := 40) (f := fun x => hdC x.1 x.2) (l := headsN F A i w) fun x m => by obtain e | e := heads_n x m <;> simp [hdC, RecursiveGate.top, RecursiveGate.tr, c, e]
  have e := len_flat (n := 16) (f := fun a => (Msg.run c0 (a.1, a.2.map ofW)).1) (l := (msgsN F A i w).filter (fun a => !decide (64 ≤ a.1 ∧ a.1 ≤ 66))) fun x m => by have := (a.2 x (mem_filter.1 m).1).1; rw [run_len]; simp; omega
  have := (by decide : ∀ i ∈ ids, 3264 ≤ capR i) i m
  have g := fun p => (length_filter_le p (msgsN F A i w)).trans a.1
  rw [length_append, length_append, length_map]; exact (Nat.add_le_add (Nat.add_le_add (e.trans (Nat.mul_le_mul_right _ (g _))) (g _)) d).trans (by omega)
end ReadStatement

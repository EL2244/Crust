import FeeChannel.NodeKernel
import FeeChannel.FatPayments
/-! The payer's side on the byte node's chain (kernel): all premises of bytes_firm and bytes_heads hold, no event occurs, and the deposit's fee note is in the record. -/
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
section
variable (o : Ops W4) (F : Fam o P0 H0)
def D2 := D1 o F sc ++ readC o P0 (X o) (au o) (vr o) H0 (F.N 0).nfC (sc.bl.length / P0.E + 1) (rows sc.bl) []
/-- every card has the account's view root; one mined approval is funded from the pool and leaves a fee note of 7 -/
def dep : Bool := sc.lg.all (fun l => l.2.1.c.view o l.2.1.sd == vr o) && sc.lg.any fun l => !l.1 && (pr o F false l.2.1 l.2.2.1).any fun r => (rows sc.bl).any fun b =>
  l.2.1.q.hd.m o P0 == b.2.m o P0 && b.2.coin != 0 && b.1 == 0 && r.1.1.1.chg.any fun n => (atFee n b.2.fee.toNat).v == 7
end
def tab2 : BT W4 := eval% tabOf oQ.H (D2 oQ FF)
theorem calls2 : clean oM oM.H tab2 (D2 oM FM) = true := by decide +kernel
theorem dep_ok : dep oM FM = true := by decide +kernel
theorem payer_ex : (∀ x ys ss r, (false, x, ys, ss) ∈ sc.lg → pr oQ FF false x ys = some r → ∀ b ∈ rows sc.bl, x.q.hd.m oQ P0 = b.2.m oQ P0 →
      Firm oQ P0 H0 (X oQ) 1 (au oQ) (vr oQ) (rows sc.bl) [] b r.1.1.1 r.1.1.2.1 [aB oQ] ∧
      MineH oQ P0 H0 (X oQ) 1 (au oQ) (vr oQ) (rows sc.bl) [] (logAt oQ 2 (Lg oQ sc) (au oQ)) b r.1.1.1 r.1.1.2.1) ∧
    ∃ t y, RcH oQ P0 H0 (X oQ) (au oQ) (vr oQ) 1 (rows sc.bl) [] (.hld t y) ∧ y.2.v = 7 := by
  have g : ∀ H e, clean (oH H) (oH H).H tab2 (D2 _ (FK H e)) = true ∧ dep _ (FK H e) = true → clean oQ oQ.H tab2 (D2 oQ FF) = true ∧ dep oQ FF = true := fun _ e => by subst e; exact id
  obtain ⟨n1, dp⟩ := g _ tb_ok ⟨calls2, dep_ok⟩
  have h := node_ex.1
  simp only [okN, Bool.and_eq_true, all_cons, all_nil, and_true, all_eq_true, Option.any_eq_true, beq_iff_eq, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨r, -, n2⟩, tk⟩, tr⟩, lg⟩ := h
  simp only [dep, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at dp
  obtain ⟨vw, ⟨n, y, ys, ss⟩, ml, rfl, r0, p0, b0, mb0, ⟨⟨e0, c0⟩, t0⟩, x0, mx0, v0⟩ := dp
  have n1 := clean_nc n1; have n2 := clean_nc n2
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have an : AcceptedN _ _ _ _ _ _ _ _ sc.ch _ := runQ_ok r
  have al : AllTrue FF (Ver sc.acc) (UQ sc.acc) := fun i e m y q => by
    obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
    exact (tr x mx).1.imp fun _ v => ⟨v.1, fun y m => of_decide_eq_true (v.2 y m)⟩
  have kn : Knows oQ (FF).at' LQ (chkQ oQ sc.acc) (prtQ oQ FF sc.acc) sc.ch (Ans oQ (UQ sc.acc) LQ) := fun ⟨i, _, _⟩ _ k y m => by
    obtain ⟨x, mx, q⟩ := any_eq_true.1 (all_eq_true.1 k y m)
    simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨rfl, q⟩ := q
    exact ⟨.inr x.2, mem_map_of_mem mx, rfl, q, fun _ _ e => by simpa [e] using (tr x mx).2⟩
  have fr : Fresh sc.ch := (lane1_fresh P0_ok.on an.split.2).2.1
  have wd := PS.wd_bytes (o := oQ) rfl (K := (kem oQ)) (q := fun _ => 4)
  have law : PS.Law oQ (X oQ).toPS := let l := PS.law_bytes (o := oQ) (g := 1) (t := 0) (K := (kem oQ)) rfl Nat.one_pos; ⟨l.1, l.2, l.3, by decide⟩
  have sub {B C} (k : B ⊆ more oQ FF sc) (k' : C ⊆ readC oQ P0 (X oQ) (au oQ) (vr oQ) H0 ((FF).N 0).nfC (sc.bl.length / P0.E + 1) (rows sc.bl) []) :
      clear1 FF sc.ch ++ (stmtC (o := oQ) (FF).at' LQ sc.ch ++ ([] ++ (B ++ C))) ++ (UQ sc.acc).flatMap (cl1 2 FF) ⊆ D2 oQ FF := fun _ m => by
    simp only [D2, D1, nil_append, mem_append] at m ⊢
    rcases m with (m | m | m | m) | m
    exacts [.inl (.inl (.inl m)), .inl (.inl (.inr (.inl m))), .inl (.inl (.inr (.inr (k m)))), .inr (k' m), .inl (.inr m)]
  have pv {n x ys r} (e : pr oQ FF n x ys = some r) := (pressN_inv _ _ _ _ _ ((FF).ok x.t).on (pressL_inv _ _ _ _ _ (((FF).ok x.t).on _) e).1).1
  have m1 := append_subset.1 (append_subset.1 (Subset.refl (more oQ FF sc))).1
  have hd := brk (brk (bytes_heads okF al (B := []) nofun an law (ms := []) nofun (d := 2) (n := 1) (au oQ) (vr oQ) (Lg := Lg oQ sc) (forall_mem_map.2 fun l u => by
      obtain ⟨⟨y, e, q⟩, _⟩ := lg l u
      refine ⟨⟨_, _, y.1.1.1, y.1.1.2.1, (pv e).trans (by rw [← q]), runs _ _ _⟩, ?_⟩
      obtain ⟨n, x, ys, ss⟩ := l
      cases n
      · refine .inr ⟨rfl, ?_⟩
        rintro _ ⟨⟩
        obtain ⟨_, _, ck, _⟩ := press_inv (pv e)
        exact lead_one ((FF).ok _).on ⟨⟨wd.1.1, wd.1.2, wd.1.3, by decide⟩, wd.2, wd.3⟩ rfl ck
      · exact .inl (par_ne (X := (ver oQ true).toPS) (X' := (X oQ).toPS) (opsQuad_num _ _ _ _) (by decide) (by decide) (by decide))) (pol oQ)
    (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1 (sub m1.1 (Subset.refl _))
  have all x ys ss r (m : (false, x, ys, ss) ∈ sc.lg) (e : pr oQ FF false x ys = some r) b (mb : b ∈ rows sc.bl) (t : x.q.hd.m oQ P0 = b.2.m oQ P0) :
      Firm oQ P0 H0 (X oQ) 1 (au oQ) (vr oQ) (rows sc.bl) [] b r.1.1.1 r.1.1.2.1 [aB oQ] ∧
      MineH oQ P0 H0 (X oQ) 1 (au oQ) (vr oQ) (rows sc.bl) [] (logAt oQ 2 (Lg oQ sc) (au oQ)) b r.1.1.1 r.1.1.2.1 := by
    obtain ⟨⟨z, ez, q⟩, ea⟩ := lg _ m
    cases e.symm.trans ez
    have ev := vw _ m
    dsimp only at ea ev q
    refine ⟨?_, (hd.2.2 x ys ss (mem_map_of_mem m) ea ev rfl _ none _ _ (runs false _ ys) ((pv e).trans (by rw [← q])) b mb t).resolve_right fun ⟨_, _, _, _, l, _, ne, _, k⟩ => ?_⟩
    · have := brk (brk (bytes_firm okF al (B := []) nofun an law (ms := []) nofun (runs false _ ys) e mb t [aB oQ] 1 (fun _ _ => fr) fun _ => kn) n2 (Subset.refl _)) n1
        (sub (append_subset.2 ⟨fun _ v => (append_subset.1 m1.1).1 (mem_flatMap.2 ⟨_, mem_map_of_mem m, v⟩), fun _ v => m1.2 (by simpa using v)⟩) (by dsimp only; rw [ea, ev]))
      rwa [ea, ev] at this
    · obtain ⟨i, mi⟩ := exists_mem_of_ne_nil _ ne
      obtain ⟨y, p, v | ⟨_, u, v⟩, no⟩ := k i mi
      · exact tk (mem_map.2 ⟨y, mem_of_getElem? p, v⟩)
      · obtain ⟨l, ml, rfl⟩ := mem_map.1 u; exact no _ (mem_map_of_mem (mem_map_of_mem ml)) v
  refine ⟨all, ?_⟩
  obtain ⟨y, q⟩ | ⟨_, _, _, _, _, _, _, q, _⟩ := ((all y ys ss r0 ml p0 b0 mb0 e0).2 (.inl c0)).2.1 x0 mx0
  · exact ⟨_, _, q, v0⟩
  · omega
end LedgerRules.Safe.Node
#print axioms LedgerRules.Safe.Node.payer_ex

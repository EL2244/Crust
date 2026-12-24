import FeeChannel.TagScenes
import FeeChannel.ListsMatchRecord
import FeeChannel.ListWitness
import FeeChannel.SignaturePremise
/-! Non-vacuity of tag_any, exactT, balT_exact (kernel): a deposit, a gift, a fat payment from the gift alone, a thin one; a liar first hides the lists of the fat payment's block. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def sG := (gifted true).getD {}
def prT (l : SReq Nat × List (PyF Nat)) := press kF.o kF.P 1 1 (fo.chk kF.o kF.P l.2) (cd 1) ((cd 1).tag kF.o 1 1) none l.1
def pfT (l : SReq Nat × List (PyF Nat)) : Pf Nat := (⟨0, 1, cd 1, (cd 1).tag kF.o 1 1, l.1⟩, .inl l.2, ((prT l).map (·.2.2)).getD [])
def LgT := (sG.lg.filter fun l => (prT l).isSome).map pfT
def VerT (y : Nat × Nat) : Prop := y.1 ≠ (cd 1).key ∨ ∃ x ∈ LgT, y ∈ x.2.2
def zT (_ : SReq Nat) := sG.lg.flatMap (evs ·.2)
def moreT := LgT.flatMap (fun x => x.calls fo FF 1 ++ zC kF.o kF.P fo (au 1) (vr 1) zT x.1.q) ++ polQ kF.o 1 1 pA ++
  (readC kF.o kF.P fo (au 1) (vr 1) (HS kF) (NS kF).nfC (sG.ch.length / kF.P.E + 1) (rows sG.ch) [] ++ keysC kF.o kF.P (HS kF) fo (au 1) (vr 1) (rows sG.ch) [])
def DT := calls kF moreT sG.toScn
def tT : BT Nat := eval% BT.of kF DT
local notation "vG" => FeePay.indexH kF.o kF.P fo 1 dgM 2 4 (rows sG.ch) []
def hide2 (bs : List (Rwf Nat)) : SrvH Nat := let v := fo.indexH kF.o kF.P 1 dgM 2 4 bs []; { v with lst := fun w => if w = 2 then some ([], []) else v.lst w }
theorem sess_hide (bs) : SessT kF.o kF.P fo 2 1 bs 4 (hide2 bs) :=
  have S := sess_index (o := kF.o) (P := kF.P) (X := fo) (k := 2) (G := 1) (dg := dgM) (cap := fun _ => 0) (bs := bs) (ms := []) (tip := 4) (tr := 4) (lazy := fun _ _ => false)
    (up := fun _ => 4 / kF.P.E + 1) (h := 0) nofun fun x t a b => show t / 2 < 3 by cases e : x.rx; cases b e; have := a e; omega
  ⟨S.ent, S.at0, nofun, S.cel, S.own, nofun, nofun, S.lz, S.up⟩
def lieG := fo.syncT kF.o kF.P (HS kF) (au 1) (vr 1) 1 dgM false (hide2 (rows sG.ch)) {}
theorem tagK : LgT.length = 3 ∧ (heads (lieG.getD {})).length = 1 ∧ ∃ w, fo.syncT kF.o kF.P (HS kF) (au 1) (vr 1) 1 dgM false vG (fo.backH kF.o kF.P (HS kF) (au 1) (vr 1) 1 4 (lieG.getD {})) = some w ∧
    (∀ u ∈ [(2, 4), (3, 2)], ∃ y, .hld u.1 y ∈ w.S ∧ y.2.v = u.2) ∧ (fo.balT kF.o kF.P (HS kF) (au 1) (vr 1) vG w).isSome = true := by
  obtain ⟨Z, c, H', er, sb, _, cn⟩ := wit_of (s := sG) (B := moreT) (t := tT) (by decide +kernel) (by decide +kernel)
  have k : (pA.au kF.o 1 == au 1 && root kF.o DomainTagNumber.kn 1 (pA.lv kF.o) != zero kF.o && DT.all (fun a => a.1 != DomainTagNumber.au || some a == (polQ kF.o 1 1 pA).head?) &&
    sG.log.all fun e => e.1 != au 1 || LgT.any (·.2.2.contains ((cd 1).key, e.2))) = true := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, all_eq_true, Bool.or_eq_true, any_eq_true, contains_iff_mem] at k
  obtain ⟨⟨⟨ea, nz⟩, one⟩, lg⟩ := k
  have nf : ¬ FeePay.Forged kF.o kF.P VerT LgT pA (Z.map (·.b)) := by
    rintro ⟨b, _, lo, hi, s, _, ne, _, e⟩
    obtain ⟨i, mi⟩ := exists_mem_of_ne_nil _ ne
    obtain ⟨y, ey, v, n⟩ := e i mi
    cases mem_singleton.1 (mem_of_getElem? ey)
    exact v.elim (· rfl) fun ⟨x, m, u⟩ => n x m u
  have sg : ∀ y ∈ sG.log, SgQ kF.o 1 1 VerT DT y := fun y my p pc e => by
    have u := (one _ (pc (.head _))).resolve_left (· rfl)
    simp only [polQ, head?_cons, Option.some.injEq, Prod.mk.injEq, cons.injEq, true_and, and_true] at u
    have e1 : y.1 = au 1 := by rw [← e, ← ea]; exact congrArg (kF.o.H DomainTagNumber.au) (by rw [u.2.1, u.2.2]; exact congrArg (· :: _) u.1)
    obtain ⟨x, mx, w⟩ := (lg y my).resolve_left (· e1)
    have t : p.t = 1 := (c.num.pk u.1).1
    cases hk : p.ks with
    | nil => exact (nz (u.2.1.symm.trans (by simp [Quo.lv, hk, root]))).elim
    | cons a r => exact ⟨[0], by simp, by simp, by rw [t]; decide, fun i m => ⟨a, by cases mem_singleton.1 m; simp [hk],
        if q : a.1 = (cd 1).key then .inr ⟨x, mx, by rw [q]; exact w⟩ else .inl q⟩⟩
  have H2 : (FF).Ok (SgQ kF.o 1 1 VerT DT) DT _ _ Z [] := { H' with body := fun z m => let ⟨a, b⟩ := H'.body z m
    ⟨{ a with s := fun k l => let ⟨u, v, w⟩ := a.s k l; ⟨u, v, sg _ w⟩ }, b⟩ }
  have s1 := append_subset.1 sb; have rd := append_subset.1 s1.2
  have l1 := lit_any (ms := []) c H' er cn.arch.2.1 rd.1 nofun
  have nd := l1.nd.map_on (f := (·.2.A kF.o)) fun _ m _ m' => A_once c H' er m m'
  have k : (sG.lg.all (fun l => !(prT l).isSome || (fo.chkO kF.o kF.P l.2 (au 1) (vr 1) l.1).isSome && fo.tagd kF.o kF.P (au 1) (vr 1) (zT l.1) l.1 && (fo.ents kF.o l.1.hd).length ≤ 2) &&
    [(2, 4), (3, 2)].all (fun u => sG.lg.any fun l => (prT l).any fun r => (rows sG.ch).any fun b => l.1.hd.m kF.o kF.P == b.2.m kF.o kF.P && b.1 == u.1 &&
      r.1.chg.any fun n => (atFee n b.2.fee.toNat).v == u.2) &&
    (lieG.getD {}).seen.zipIdx.all fun y => y.1 == fo.lists kF.o kF.P 1 (rows sG.ch) y.2 || dgM y.1 != dgM (fo.lists kF.o kF.P 1 (rows sG.ch) y.2)) = true := by decide +kernel
  simp only [all_eq_true, any_eq_true, Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq] at k
  have A := tag_any (k := 2) (d := 1) (zf := zT) (Lg := LgT) c ⟨toy_law.1, toy_law.2, toy_law.3, by decide⟩ H2 er rd.1 rd.2 l1 (PS.filed_chain cn) (fun x m => ⟨by
      obtain ⟨l, ml, rfl⟩ := mem_map.1 m
      obtain ⟨ml, p⟩ := mem_filter.1 ml
      have t := (k.1.1 l ml).resolve_left (by rw [p]; nofun)
      obtain ⟨r, p⟩ := Option.isSome_iff_exists.1 p
      exact ⟨⟨_, none, r.1, r.2.1, by rw [pfT, p]; exact p, fun _ _ _ _ => id⟩, fun _ => ⟨rfl, t.1.2, _, rfl, let ⟨_, _, u, _⟩ := press_inv p; lead_all c.ok.on u t.2⟩⟩,
    append_subset.1 fun _ q => (append_subset.1 s1.1).1 (mem_flatMap.2 ⟨x, m, q⟩)⟩) (append_subset.1 s1.1).2 ea nf
  obtain ⟨w, e, p⟩ := exactT (k := 2) (G := 1) (dg := dgM) (tr := 4) (a := lieG.getD {}) c.ok.on nd (by decide) (fun _ => by simp) ((show sG.ch.length = 4 by decide +kernel) ▸ l1.td)
    (.sess (.born (h := 0) (l := []) nofun) (sess_hide _) (.of (some_getD (x := lieG) (by decide +kernel))))
  replace p := p.resolve_right (by rintro ⟨i, u, a, b, d⟩; exact (k.2 (u, i) (mem_zipIdx_iff_getElem?.2 a)).elim b (· d))
  obtain ⟨_, q0, -⟩ := balT_exact (G := 1) (dg := dgM) (tip := 4) c.ok.on l1 nd (rows_cnt H' er) A p
  refine ⟨by decide +kernel, by decide +kernel, w, e, fun u m => ?_, Option.isSome_of_eq_some q0⟩
  obtain ⟨l, ml, r, pr, b, mb, ⟨e, t⟩, n, en, v⟩ := k.1.2 u m
  obtain ⟨y, q⟩ := (A.1 ⟨0, 1, cd 1, (cd 1).tag kF.o 1 1, l.1⟩ l.2 r.2.2 (mem_map.2 ⟨l, mem_filter.2 ⟨ml, Option.isSome_of_eq_some pr⟩, by rw [pfT, pr]; rfl⟩) rfl
    (fo.chk kF.o kF.P l.2) none r.1 r.2.1 (fun _ _ _ _ => id) pr b mb e).2.1 n en
  rw [← t]; exact ⟨_, (p _).2 q, v⟩
/-- That toy chain meets Lit for the payer, whose record has a spent note and an unspent one. -/
theorem lit_tag : Lit kF.o kF.P (HS kF) fo [] (arch kF.o kF.P (HS kF) sG.ch) sG.ch (au 1) (vr 1) ∧ (rows sG.ch).length = 4 ∧
    ∀ u, ∃ t y, Rc kF.o kF.P (HS kF) fo (au 1) (vr 1) (rows sG.ch) [] (.hld t y) ∧ (arch kF.o kF.P (HS kF) sG.ch).live kF.o kF.P (HS kF) (y.1.mkk kF.o kF.P y.2) = u := by
  obtain ⟨Z, c, H', er, sb, _, cn⟩ := wit_of (s := sG) (B := moreT) (t := tT) (by decide +kernel) (by decide +kernel)
  have k : ∀ u : Bool, (base kF.o kF.P fo (au 1) (vr 1) (rows sG.ch) []).any (fun
      | .hld _ y => (arch kF.o kF.P (HS kF) sG.ch).live kF.o kF.P (HS kF) (y.1.mkk kF.o kF.P y.2) == u | _ => false) = true := by decide +kernel
  refine ⟨lit_any (ms := []) c H' er cn.arch.2.1 (append_subset.1 (append_subset.1 sb).2).1 nofun, by decide +kernel, fun u => ?_⟩
  obtain ⟨x, m, k⟩ := any_eq_true.1 (k u)
  cases x with
  | hld => exact ⟨_, _, .base m, beq_iff_eq.1 k⟩
  | _ => cases k
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.tagK
#print axioms LedgerRules.Safe.Demo.lit_tag

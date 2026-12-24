import WalletProgram.BlockPartLaw
import WalletProgram.CallList
/-! LawR.read and LawR.kid off a clash: the calls and the discharge. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore LedgerRules.HushGames List
theorem nB_pre : ∀ a b r s, nB a ++ r = nB b ++ s → a = b ∧ r = s := fun a => by
  induction a using Nat.strongRecOn with | _ a i => ?_
  intro b r s e; rw [nB, nB.eq_def b] at e
  split at e <;> split at e <;> simp only [cons_append, nil_append, cons.injEq] at e <;> have u := congrArg UInt8.toNat e.1 <;> simp only [UInt8.toNat_ofNat'] at u
  · exact ⟨by omega, e.2⟩
  · omega
  · omega
  · have := i _ (by omega) _ _ _ e.2; exact ⟨by omega, this.2⟩
theorem pre_inj {α β} {f : α → List β} (p : ∀ a b r s, f a ++ r = f b ++ s → a = b ∧ r = s) (z : ∀ a, f a ≠ []) : ∀ {l m : List α}, l.flatMap f = m.flatMap f → l = m
  | [], [], _ => rfl | [], b :: _, e => absurd (append_eq_nil_iff.1 e.symm).1 (z b) | a :: _, [], e => absurd (append_eq_nil_iff.1 e).1 (z a)
  | a :: _, b :: _, e => have e := p a b _ _ e; congr (congrArg _ e.1) (pre_inj p z e.2)
theorem keyB_inj {k k' : Ks} (e : keyB k = keyB k') : k = k' := by
  refine pre_inj (f := AK.nums) (fun a b r s e => ?_) (fun _ => nofun) (pre_inj nB_pre (fun a => by rw [nB]; split <;> nofun) e)
  simp only [AK.nums, cons_append, cons.injEq, append_assoc] at e; obtain ⟨e1, e2, e3, e4, e5, e⟩ := e
  obtain ⟨u, e⟩ := append_inj e (by simp [e4]); obtain ⟨v, e⟩ := append_inj e (by simp [e4]); obtain ⟨w, e⟩ := append_inj e e5
  have : a.ks = b.ks := ext_getElem e4 fun i p q => Prod.ext (W4.toNat_inj (by simpa [p, q] using congrArg (·[i]?) u)) (W4.toNat_inj (by simpa [p, q] using congrArg (·[i]?) v))
  obtain ⟨⟩ := a; obtain ⟨⟩ := b; cases W4.toNat_inj e1; cases W4.toNat_inj e2; simp_all
variable (cf : Conf) (X : Xt) (st : Bool)
def cutL (x : Hdr × ByteArray) : Bytes × Bytes := ((cutB x.2).1.toList, (cutB x.2).2.toList)
def offers : ConsentProgram.Msg (env cf st) Em → List (Hdr × ByteArray) | .blocks _ bs _ => bs | .eng m => m.2.1 | _ => []
def raws (Y : Lst (linkK cf X st).prog) : List (Bytes × Bytes) := (Y.msg.flatMap (offers cf st)).map cutL ++ Y.blk.map (·.2.1.2)
def callsC (_ : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : OnceLinks.Cs :=
  { D := (raws cf X st Y).flatMap fun x => [false, true].flatMap fun c => HeaderBytes.calls (cf.d.sel c).P cf.d.o x.1
    X := ((raws cf X st Y).flatMap fun x => (laneD x.2).map fun c => .lane c.1 c.2) ++ Y.st.flatMap fun s => s.2.s.core.toList.map fun c => OnceLinks.Call.host "disk" (ChainCircuits.toWords (keyB c.k)) }
structure LawR (U : Univ (linkK cf X st).prog) : Prop where
  read : ∀ {g k b c h x B}, U.ch (b :: c) → U.raw h x → hxK h = b.1 → ((linkK cf X st).fn g).read h x ((ConsentProgram.keptOf (linkK cf X st) (readK cf X st) g k c).map (·.2)) = some B → B = (readK cf X st).blk g c b
  kid : ∀ {g g' k k'}, U.host g k → U.host g' k' → diskKey k = diskKey k' → k = k'
variable {cf X st}
theorem calls_tag {P o x} : ∀ c ∈ HeaderBytes.calls P o x, c.1 < 64 ∨ 128 ≤ c.1 ∧ c.1 < 512 := by
  unfold HeaderBytes.calls; cases (blkC P).parse x; nofun
  simp only [Option.map_some, Option.getD_some, HeaderBytes.blkCl, HeaderBytes.treeC, HeaderBytes.bodyCl, HeaderBytes.stampCl, HeaderBytes.mintCl, forall_mem_cons, forall_mem_append, forall_mem_map, forall_mem_flatMap]
  refine ⟨?_, fun _ _ => ?_, fun _ _ => ⟨?_, ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩, fun _ _ => ?_, fun _ _ => ⟨?_, ?_, nofun⟩⟩ <;> decide
theorem gives_read (F : Fit cf X) : OnceLinks.Gives (callsC cf X st) fun _ => LawR cf X st := by
  refine ⟨fun G Y => ⟨forall_mem_flatMap.2 fun _ _ => forall_mem_flatMap.2 fun _ _ => calls_tag, nofun, nofun, forall_mem_append.2 ⟨forall_mem_flatMap.2 fun x _ => forall_mem_map.2 ?_, forall_mem_flatMap.2 fun _ _ => forall_mem_map.2 fun _ _ => rfl⟩⟩,
    fun G ms a _ s k => ⟨fun {g _ b c h x B} u r e => law_read F u ?_ e, fun ⟨h, p, ⟨c, q, e⟩, _⟩ ⟨h', p', ⟨c', q', e'⟩, _⟩ z => ?_⟩⟩
  · simp only [laneD, PS.laneC, forall_mem_cons, forall_mem_flatMap]; exact ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, nofun⟩⟩
  · have I := of_in G ms; obtain ⟨⟨_, _, m, -⟩, -⟩ := u
    have mb : b.2 ∈ raws cf X st (.of G ms) := mem_append_right _ (mem_map_of_mem (I.blk m))
    have mx : cutL (h, x) ∈ raws cf X st (.of G ms) := mem_append_left _ <| mem_map_of_mem <| by
      rcases r with ⟨_, _, _, v, w⟩ | ⟨_, y, -, _, _ | ⟨hs, f, bs, top⟩, _, _, v, w⟩
      · exact mem_flatMap.2 ⟨_, I.msg v, w⟩
      · cases w
      · refine mem_flatMap.2 ⟨_, I.msg (v _ rfl), ?_⟩; dsimp only [laneK] at w; split at w; rotate_left; cases w
        obtain ⟨z, j, w⟩ := mem_map.1 w; cases w; exact fst_mem_of_mem_zipIdx j
    have d {y c t} (m : y ∈ raws cf X st (.of G ms)) (u : t ∈ HeaderBytes.calls (cf.d.sel c).P cf.d.o y.1) : t ∈ a.D := s.D (mem_flatMap.2 ⟨y, m, mem_flatMap.2 ⟨c, by cases c <;> simp, u⟩⟩)
    have l {y t} (m : y ∈ raws cf X st (.of G ms)) (u : t ∈ laneD y.2) : OnceLinks.Call.lane t.1 t.2 ∈ a.list := mem_append_right _ (s.X (mem_append_left _ (mem_flatMap.2 ⟨y, m, mem_map_of_mem u⟩)))
    refine ⟨fun c ⟨_, p, _, q, n, e⟩ => n (k.nc.1 _ (d mx p) _ (d mb q) e), fun _ p _ q e => ?_, fun _ p e => ?_⟩
    · have := OnceLinks.Call.lane.inj (k.same _ (l mx p) _ (l mb q) _ rfl rfl (congrArg some e.symm)); exact Prod.ext this.1 this.2
    · exact absurd (k.big _ (l mb p) rfl _ (congrArg some e)) (by decide)
  · have I := of_in G ms; subst e e'
    have m {g} {h : ConsentProgram.Host (linkK cf X st) g} {c} (p : (Univ.of G ms).st ⟨g, h⟩) (q : c ∈ h.s.core) : OnceLinks.Call.host "disk" (ChainCircuits.toWords (keyB c.k)) ∈ a.list :=
      mem_append_right _ (s.X (mem_append_right _ (mem_flatMap.2 ⟨_, I.st p, mem_map_of_mem (Option.mem_toList.2 q)⟩)))
    exact keyB_inj (HeaderBytes.words_inj (OnceLinks.Call.host.inj (k.same _ (m p q) _ (m p' q') _ rfl rfl (congrArg some z.symm))).2)
/-- Fit's table clauses hold of confOf -/
theorem fit_conf {d : Dial} {as p} {X : Xt} (off : d.P.off = fun _ => false) (n) : (OnceLinks.br (setup (confOf d as p) X) n).par = (d.sel (d.hi n)).P := by
  have e (b) : ({ (d.sel b).P with off := fun _ => false } : Par) = (d.sel b).P := by rw [← off]
  have r : (confOf d as p).tb.rows.map (·.par) = (if d.up.isSome then [false, true] else [false]).map fun b => (d.sel b).P := by
    simp only [confOf, tabOf, map_map, Function.comp_def, apply_ite Branch.par, ite_self]
    exact (map_map (f := Prod.fst) (g := Branch.par)).symm.trans (by rw [zipIdx_map_fst, map_map]; exact map_congr_left fun b _ => e b)
  have h : (if d.up.isSome then [false, true] else [false])[(d.up.toList.map (·.1)).countP (· ≤ n)]? = some (d.hi n) := by
    unfold Dial.hi; cases d.up; rfl; simp only [Option.toList_some, map_cons, map_nil, countP_cons, countP_nil, Option.any_some]; rename_i u; cases decide (u.1 ≤ n) <;> rfl
  have := congrArg (·[OnceLinks.row (setup (confOf d as p) X) n]?) r; simp only [getElem?_map] at this; erw [h] at this
  obtain ⟨b, u, v⟩ := Option.map_eq_some_iff.1 this; rw [OnceLinks.br, getD_eq_getElem?_getD]; erw [u]; exact v
/-- Fit is met: the net's hash, any two lawful rows, any height -/
theorem fit_met {P Q : Par} (p : P.Ok) (q : (P.re Q).Ok) (off : P.off = fun _ => false) (H G s T h as i) {X : Xt} (b : X.b0.par = P) :
    Fit (confOf { P, H, o := opsQuadK 1 (P.chid 1) (P.chid 1) p12C, lim := {}, builtLane := some s, st := T, up := some (h, (P, H), Q, G) } as i) X :=
  ⟨rfl, opsQuad_num _ _ _ _, fun | false => p | true => q, fit_conf off, b⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.fit_met
#print axioms WalletNet.PlanLaws.fit_conf
#print axioms WalletNet.PlanLaws.gives_read

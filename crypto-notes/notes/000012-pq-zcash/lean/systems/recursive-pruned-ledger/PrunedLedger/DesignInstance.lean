import PrunedLedger.PaymentPlans
import PrunedLedger.DerivedChains
import PrunedLedger.LinkedDerivedAccounts
/-! An instance at the design's parameters: an account of t of 16 seats receives a mint and spends it after n empty blocks,
for every t and every n that the trees allow. The derivation reads one cache for each height. -/
namespace PrunedLedger.M.Design
def P : Params := ⟨4, 2100000000000000, 4095, 4096, 511, 2 ^ 16, 16384, 29, 32⟩
def row (f : File) : Row := ⟨0, 1, 4, 4095, 2 ^ 16, 16384, f, 16, 16, [1]⟩
def T (f : File) : Table := ⟨P, 12, [row f]⟩
theorem table (f) : (T f).Ok ∧ (T f).Sound ∧ 56 < (T f).P.E - (T f).P.L := by
  cases f <;> exact ⟨⟨rfl, ⟨_, .head _, rfl⟩, by decide, List.forall_mem_singleton.2 (by constructor <;> decide)⟩,
    ⟨by decide, by decide⟩, by decide⟩
theorem row_eq (f h) : (T f).row h = row f := by simp [Table.row, T, row]
/-- signers whose signatures determine the message -/
def S : Scheme Nat := ⟨id, Nat.pair, fun k m s => s == Nat.pair k m⟩
variable (H : Hash Nat)
def G : Tokens := ⟨fun η a l => Nat.pair (H .ot [η, H .tk [a]]) l, fun o l t => t == Nat.pair o l⟩
def Q : Kem := ⟨fun c => (c, c), fun k c => (c, Nat.pair k c), fun k c => some (Nat.pair k c), fun _ => true⟩
variable (f : File) (t n : Nat)
def R : Roster := ⟨t, (List.range 16).map (pairOf H S · 1 0), 77⟩
def N : Note Nat := ⟨(((R H t).keys H).full H 0 ⟨0, 0, 0, 0⟩).pk H, 30, H .mint [7], 47⟩
def ch : WChain := [[mint H ((N H t).tri H).κ 7 30]] ++ List.replicate n []
def O : Order := ⟨row f, R H t, (List.range t).map fun i => seedSigner H 1 0 (i, i, i), ⟨0, 5, 5, 5⟩, 0, [], [], 1, 0, 0, 0, 0, 0, [],
  0, 0, fun r i => 8 * i + r, fun _ _ => 0⟩
def J : Job := ((O H f t).sweep (T f) (ch H t n).length 0 (N H t)).job (T f) H Q
def Y : WForm := (J H f t n).form (T f) H (ch H t n).pub (ch H t n).length 0
def st : Stamp := let h := (ch H t n).length; let e := (J H f t n).ev (T f) H S (G H)
  ⟨h, h, [(Y H f t n).toForm], fun _ => e.2.ot, der (T f) H 2 (row f) (ch H t n).pub true h (Y H f t n) e⟩
def d : DChain := ⟨WChain.pub (ch H t n ++ [[Y H f t n]]), [st H f t n], [((N H t).tri H).κ]⟩
/-- the same chain, the root being copied in a last step -/
def x : XChain := let s := st H f t n
  ⟨(d H f t n).ch, [⟨s.h, s.ℓ, s.forms, s.ot, .copy (H .it [s.W (T f) H, an (T f) H (d H f t n).ch s.ℓ]) :: s.ds.map .step⟩], (d H f t n).κs⟩
def runs : List Press := (List.range t).map ((J H f t n).press (T f) H S)
def own : OwnNamed := (((R H t).keys H).full H 0 (N H t), R H t, ((R H t).keys H).β 0)
variable {H f t n}
theorem _root_.PrunedLedger.Inj.clean (i : Inj H) (D) : Clean H D :=
  ⟨fun _ _ _ _ e => Prod.ext (i.eq.1 e).1 (i.eq.1 e).2, fun _ _ => i.ne⟩
theorem ch_succ : ch H t (n + 1) = ch H t n ++ [[]] := by simp [ch, List.replicate_succ']
theorem forms_ch : forms (ch H t n) = [(0, mint H ((N H t).tri H).κ 7 30)] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ch_succ, forms_concat, ih]; rfl
theorem wd : Wd (T f) H (ch H t n) := by
  induction n with
  | zero => exact ⟨.nil, by simp [N6, forms_pub, forms_ch], by
      rw [forms_ch]; exact List.forall_mem_singleton.2 (.inl ⟨_, _, nofun, rfl⟩)⟩
  | succ n ih => rw [ch_succ]; exact ih.empty
theorem sized (b : n + 2 < 2 ^ 32) : Sized (T f) (ch H t n).pub := by
  refine ⟨by simp [ch, T, P]; omega, fun x m => ?_⟩
  have m := List.fst_mem_of_mem_zipIdx m
  rw [row_eq]
  simp only [ch, WChain.pub, List.map_append, List.map_replicate, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at m
  rcases m with m | m
  · rw [m]; exact (by decide : 1 ≤ 2 ^ 16)
  · rw [List.eq_of_mem_replicate m]; exact Nat.zero_le _
theorem enrolled (a : 1 ≤ t) (b : t ≤ 16) (h) : (O H f t).Enrolled (T f) H S h := by
  refine ⟨⟨_, .head _, Nat.zero_le _, b⟩, a, ⟨by simp [O, R], ?_, by simp [O, R], List.forall_mem_map.2 fun i m => ?_⟩,
    fun _ _ _ _ e => by simp only [O] at e; omega⟩
  · simpa [O, seedSigner, Function.comp_def] using List.nodup_range
  · have := List.mem_range.1 m
    simp only [O, R, seedSigner, List.getElem?_map, List.getElem?_range (this.trans_le b)]; rfl
theorem spends (i : Inj H) (a : 1 ≤ t) (b : t ≤ 16) (c : n + 2 < 2 ^ 32) :
    (∀ m, ((J H f t n).press (T f) H S m).Ok (T f) H) ∧ (Y H f t n).ins = [(own H t).1] ∧
    Wd (T f) H (ch H t n ++ [[Y H f t n]]) ∧ (d H f t n).Ok (T f) H S (G H) 2 := by
  obtain ⟨hT, hs, -⟩ := table f
  obtain ⟨p, -, -, e, w, -, pr⟩ := sweep (dc := 2) (cd := true) (O := O H f t) (ch := ch H t n) (k := 0) (N := N H t) (Q := Q) hT hs
    (S := S) (G := G H) (fun _ _ => by simp [S]) (fun _ _ _ => by simp [G]) (i.clean _) wd (sized c) (by simp [ch, T, P]; omega)
    (by rw [forms_ch]; exact List.forall_mem_singleton.2 (by simp [mint, T, P]))
    ⟨rfl, ⟨_, .head _, .head _⟩, by simp [shown, forms_pub, forms_ch, mint]⟩ (enrolled a b _) (by rw [if_pos rfl, row_eq]; exact le_rfl)
  have W : Wd (T f) H (ch H t n ++ [[Y H f t n]]) := w.1
  refine ⟨p, e, W, W.1, W.2.1, List.forall_mem_singleton.2 ⟨le_rfl, by simp [st, d], ?_⟩, fun y m => ?_⟩
  · have r : (J H f t n).r = row f := row_eq f (ch H t n).length
    have := (an_app (T := T f) (H := H) (ch := (ch H t n).pub) [[(Y H f t n).toForm]] (ℓ := (ch H t n).length) (by simp)).2
    rw [Stamp.W, show (st H f t n).h = (ch H t n).length from rfl, row_eq]
    erw [d, pub_concat, this]
    unfold Job.Proved at pr; erw [r] at pr; exact pr
  · obtain ⟨y, m', rfl⟩ := of_mem_pub m
    have m2 := m'
    rw [forms_concat, forms_ch] at m2
    rcases List.mem_cons.1 m2 with rfl | m2
    · exact .inl ⟨_, .head _, nofun, rfl⟩
    · obtain rfl := List.mem_singleton.1 m2
      exact .inr ⟨(W.form hT m' (W.ins_n m' (N := (own H t).1) (by erw [e]; exact .head _))).2.2, _, .head _, rfl, .head _⟩
theorem xder {T H S G dc r τ} : ∀ {l}, Der T H S G dc r l → XDer T H S G dc r τ (l.map .step)
  | [], _ => trivial | _ :: _, k => ⟨by rw [List.map_map]; exact k.1, xder k.2⟩
theorem plain : (x H f t n).plain = d H f t n := by
  simp [x, XChain.plain, XStamp.plain, steps, List.filterMap_map, Function.comp_def, d]
theorem x_ok {τ} (k : (d H f t n).Ok (T f) H S (G H) 2) : (x H f t n).Ok (T f) H S (G H) 2 τ ∧ ¬ (x H f t n).Trapped H τ := by
  obtain ⟨a, b, c, e⟩ := k.2.2.1 _ (.head _)
  refine ⟨⟨k.1, k.2.1, List.forall_mem_singleton.2 ⟨a, b, ⟨.tail _ (by rw [List.map_map]; exact e), xder c⟩, ?_⟩,
    fun y m => (k.2.2.2 y m).imp_right fun ⟨p, s, q, u⟩ => ⟨p, _, .head _, List.mem_singleton.1 q ▸ u⟩⟩, ?_⟩
  · exact .head _
  · simp [XChain.Trapped, x, traps, List.filterMap_map, Function.comp_def]
theorem takes_nil {T H dc ch L} : ∀ ℓ, (cacheD T H dc ch L ℓ).flatMap (·.takes) = []
  | 0 => rfl | ℓ + 1 => takes_nil ℓ
theorem pay_takes {T H dc r ch ℓ Y} (js : List Nat) : (js.flatMap (payD T H dc r ch true ℓ Y)).flatMap (·.takes) = [] := by
  rw [List.flatMap_assoc]; exact List.flatMap_eq_nil_iff.2 fun _ _ => takes_nil _
theorem tree_slots : ∀ k l, (treeTk H k l).flatMap (·.slots) = []
  | 0, _ | _ + 1, [] => by simp [treeTk] | k + 1, _ :: _ => by
    rw [treeTk, List.flatMap_append, List.flatMap_append, tree_slots k, tree_slots k]; rfl
theorem chain_slots : ∀ l W, (chainTk H W l).flatMap (·.slots) = []
  | [], _ => rfl | _ :: l, _ => chain_slots l _
theorem fine (k : (J H .Cy t n).Ok (T .Cy) H S) {h} : (d H .Cy t n).Fine (T .Cy) H S (G H) 2 (runs H .Cy t n) (fun _ _ => False) (R H t) h := by
  refine ⟨fun ⟨l, _, b, c⟩ => ?_, List.forall_mem_singleton.2 fun _ s m _ _ => ?_⟩
  · cases l; exacts [by simp at b, (c _ (.head _)).choose_spec.2]
  rw [row_eq, if_neg (by decide)]
  intro a _ v
  have r : (J H .Cy t n).r = row .Cy := row_eq _ (ch H t n).length
  have : ∃ i < t, s = (J H .Cy t n).slot (T .Cy) H S ((J H .Cy t n).who i) := by
    simp only [slotsOf, st, der, List.flatMap_cons, pay_takes, List.append_nil] at m
    simp only [Step.takes, List.flatMap_append, tree_slots, chain_slots, List.append_nil, List.flatMap_assoc, List.mem_flatMap,
      List.mem_range] at m
    obtain ⟨j, hj, u, m1, m⟩ := m
    have hj : j < (J H .Cy t n).c (T .Cy) := Job.eff_c ▸ hj
    have e : ((J H .Cy t n).ev (T .Cy) H S (G H)).1.a j = (J H .Cy t n).au (T .Cy) H S j := by
      simp [Ev.a, Job.ev, Job.sigs, List.getD, hj]
    have : s ∈ ((J H .Cy t n).au (T .Cy) H S j).slots := by
      simp only [authTk, row, e, List.mem_cons, List.not_mem_nil, or_false] at m1
      rcases m1 with rfl | rfl <;> exact m
    have nr := k.narrow (by rw [r]; decide)
    simp only [Job.au, Job.cell, List.map_map, List.mem_map, List.mem_range, if_neg (Nat.not_lt.2 nr)] at this
    simp only [r, row, if_true] at this
    obtain ⟨i, hi, rfl⟩ := this
    exact ⟨i, hi, rfl⟩
  obtain ⟨i, hi, rfl⟩ := this
  refine ⟨_, List.mem_map_of_mem (List.mem_range.2 hi), rfl, ?_⟩
  have e : (T .Cy).rowOf ((J H .Cy t n).press (T .Cy) H S i).eff = row .Cy := (k.fit.rowOf (table _).1).2.trans r
  rw [Press.gives, e, if_neg (by decide)]
  simp only [S, Job.slot, id, beq_iff_eq, Nat.pair_eq_pair, true_and] at v
  exact congrArg _ v
end PrunedLedger.M.Design
namespace PrunedLedger.LedgerResults
open M M.Design
/-- C = 4, E = 4096, L = 511, K = 16384, 16 slots: the table meets all conditions on tables, in each mode -/
theorem design_table (f) : (T f).Ok ∧ (T f).Sound ∧ 56 < (T f).P.E - (T f).P.L := table f
/-- The premises of supply_chain, caches_sound, spend_sweep_sound and owners_derived_chain hold together. The hash is any
injective function on naturals, so that every list is clean, and such a function exists. -/
theorem design_instance : (∃ H, Inj H) ∧ ∀ H, Inj H → ∀ t n, 1 ≤ t → t ≤ 16 → n + 2 < 2 ^ 32 → (∀ D, Clean H D) ∧
    (∀ f τ, (x H f t n).Ok (T f) H S (G H) 2 τ ∧ ¬ (x H f t n).Trapped H τ ∧ (x H f t n).plain = d H f t n ∧
      (M.Wd (T f) H (ch H t n) ∧ Sized (T f) (ch H t n).pub ∧ Accept P H ((R H t).keys H) (ch H t n).pub 0 (N H t) ∧
        (O H f t).Enrolled (T f) H S (n + 1) ∧ MeetsPairs H (ch H t n ++ [[Y H f t n]])) ∧
      (d H f t n).Honest (T f) H S (G H) 2 (runs H f t n) [own H t] ∧
      ∃ y ∈ forms (d H f t n).ch, y.1 = n + 1 ∧ y.2.e = ep P (n + 1) ∧ (own H t).1.nf H y.2.e ∈ y.2.shows) ∧
    (d H .Cy t n).Fine (T .Cy) H S (G H) 2 (runs H .Cy t n) (fun _ _ => False) (R H t) (n + 1) := by
  refine ⟨(transfer (H := fun _ _ => 0) (D := []) ⟨nofun, nofun⟩).imp fun _ => And.left, fun H i t n a b c =>
    ⟨i.clean, fun f τ => ?_, fine ?_⟩⟩
  · obtain ⟨p, e, W, k⟩ := spends (f := f) i a b c
    have m : ((ch H t n).length, Y H f t n) ∈ forms (ch H t n ++ [[Y H f t n]]) := by simp [forms_concat]
    refine ⟨(x_ok k).1, (x_ok k).2, plain, ⟨wd, sized c, ⟨rfl, ⟨_, .head _, .head _⟩, by simp [shown, forms_pub, forms_ch, mint]⟩,
      enrolled a b _, (W.base (table f).1 i).pairs⟩, ⟨k, List.forall_mem_map.2 fun m _ => p m, List.forall_mem_singleton.2 rfl⟩,
      _, mem_pub m, by simp [ch], ?_, ((W.base (table f).1 i).pairs _ m).shows.2 (.inl ⟨_, by rw [e]; exact .head _, .inl rfl⟩)⟩
    simp [Y, Job.form, build, ch, T, Table.par, ep, Nat.add_comm]
  · exact (sweep_ok (Q := Q) (table _).1 (table _).2.1 (by simp [ch]) (by simp [N, T, P]) rfl (enrolled a b _)).job (table _).1 (table _).2.1 _
end PrunedLedger.LedgerResults

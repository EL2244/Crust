import TowerBytes.TwoLaneImageTest
import TowerProofs.SetupCalls
/-! Set-up logs: fdBatch and the cids by calls, and a test that their calls meet the premises on D0. -/
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace TowerProofs
open TowerProofs.BlakeCipher Rows
open Classical in
theorem Ideal.setup {Qy Ent α : Type} (I : Ideal Qy Ent) (ω) (L : List α) (q : α → Qy) {R : α → Ent → Prop} (r : ∀ z ∈ L, R z (I.ans ω (q z))) :
    ∃ (D : Finset Ent) (A : α → Ent), ((∃ ω, ω ∈ I.con D) ∧ D.card ≤ L.length) ∧ (∀ e, e ∈ D ↔ ∃ z ∈ L, A z = e) ∧ ∀ z ∈ L, R z (A z) :=
  ⟨(L.map fun z => I.ans ω (q z)).toFinset, _, ⟨⟨ω, by simpa [con] using fun z _ => I.gr_ans _ _⟩, (List.toFinset_card_le _).trans (by simp)⟩, by simp, r⟩
theorem setH {π hJ} (L : List In) (a : ∀ z ∈ L, z.ct.d ≠ 0x1B00000040#64 ∧ (z.ct.d.getLsbD 35 = false ∨ z.ct.c = 0) ∧ low (E z) ≠ ⟨0, 0, 0, 0⟩) (n : (L.map fun z => low (E z)).Nodup) :
    ∃ D0, (∃ ω, ω ∈ (ideal π hJ).con D0) ∧ D0.card ≤ L.length ∧ (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero π e) ∧ ¬ (sig π).Col (· ∈ D0) ∧ ∀ z ∈ L, prim π (· ∈ D0) (z, E z) := by
  have i := List.inj_on_of_nodup_map n
  choose s u using fun k : D × D => Equiv.Perm.exists_extending_pair (f := fun z : {z // z ∈ L ∧ (z.m0, z.m1) = k} => (⟨z.1.cv, z.1.ct⟩ : Out)) (g := fun z => E z.1)
    (fun x y e => Subtype.ext (eI.injective (Prod.ext (x.2.2.trans y.2.2.symm) e))) fun x y e => Subtype.ext (i x.2.1 y.2.1 (congrArg low e))
  obtain ⟨ω, u⟩ : ∃ ω, ∀ z ∈ L, enc π hJ ω z = E z := ⟨Sum.elim s 1, fun z m => u _ ⟨z, m, rfl⟩⟩
  obtain ⟨D, A, r, k, w⟩ := (ideal π hJ).setup ω L .inl (R := fun z e => Shows π e (z, E z)) fun z m => by rw [← u z m]; exact shows_fwd π hJ ω z
  have g : ∀ z ∈ L, ¬ IsG z.ct := fun z m c => (a z m).1 c.2.2
  have v : ∀ z ∈ L, (A z).1 = z ∧ ((A z).2.1 0).lo = low (E z) := fun z m => by
    have := w z m; rw [Shows, own_plain π (fun b => by rw [srt, if_neg (g z m)] at b; split_ifs at b) ((a z m).2.1.imp_right .inl)] at this; exact ⟨this.1, congrArg Out.lo this.2⟩
  refine ⟨D, r.1, r.2, fun e o => ?_, fun ⟨e, f, o, o', c, _, d⟩ => ?_, fun z m => ⟨_, (k _).mpr ⟨z, m, rfl⟩, w z m⟩⟩
  · obtain ⟨z, m, rfl⟩ := (k e).mp o
    exact ⟨by rw [(v z m).1]; exact g z m, fun c => c.elim (fun c => (a z m).2.2 ((v z m).2 ▸ c.2)) fun c => g z m ((v z m).1 ▸ isG (π := π) (c.1.elim (fun e => by rw [e]; rfl) fun ⟨_, e⟩ => by rw [e]; rfl))⟩
  · obtain ⟨x, p, rfl⟩ := (k e).mp o; obtain ⟨y, q, rfl⟩ := (k f).mp o'; exact c (by rw [i p q ((v x p).2.symm.trans (d.trans (v y q).2))])
theorem setK {π hJ} (L : List (FamilyFormats.St × FamilyFormats.St)) (a : ∀ c ∈ L, FamilyFormats.kind π c.1 = 0 ∨ 4 < FamilyFormats.kind π c.1) (n : (L.map (·.1)).Nodup ∧ (L.map (·.2)).Nodup) :
    ∃ D0, (∃ ω, ω ∈ (FamilyFormats.ideal π hJ).con D0) ∧ D0.card ≤ L.length ∧ (∀ e ∈ D0, ¬ FamilyFormats.Wf π e.1) ∧ ∀ c ∈ L, FamilyFormats.prim π (· ∈ D0) c := by
  obtain ⟨s, u⟩ := Equiv.Perm.exists_extending_pair (f := fun c : {c // c ∈ L} => c.1.1) (g := fun c => c.1.2) (fun x y e => Subtype.ext (List.inj_on_of_nodup_map n.1 x.2 y.2 e)) fun x y e => Subtype.ext (List.inj_on_of_nodup_map n.2 x.2 y.2 e)
  obtain ⟨ω, u⟩ : ∃ ω : (FamilyFormats.pw π hJ).Ω, ∀ c ∈ L, (c.1, ω none c.1) = c := ⟨fun _ => s, fun c m => Prod.ext rfl (u ⟨c, m⟩)⟩
  obtain ⟨D, A, r, k, w⟩ := (FamilyFormats.ideal π hJ).setup ω L (.inl ·.1) (R := fun c e => FamilyFormats.Shows π e c) fun c m => by have := FamilyFormats.shows_fwd π hJ ω c.1; rwa [u c m] at this
  refine ⟨D, r.1, r.2, fun e o x => ?_, fun c m => ⟨_, (k _).mpr ⟨c, m, rfl⟩, w c m⟩⟩
  obtain ⟨c, m, rfl⟩ := (k e).mp o
  have := a c m; rw [(w c m).1, FamilyFormats.own_plain π (by omega)] at x; have := x.1; dsimp only at this; omega
def OP.callT {I O α : Type} (h : I → O) : OP I O α → List (I × O) → List (I × O)
  | .ret _, l => l
  | .ask x k, l => let y := h x; callT h (k y) ((x, y) :: l)
theorem OP.callT_eq {I O α : Type} (h : I → O) (p : OP I O α) : ∀ l, p.callT h l = (p.calls h).reverse ++ l := by induction p <;> simp [callT, calls, *]
theorem OP.calls_fn {I O α : Type} (h : I → O) (p : OP I O α) : ∀ c ∈ p.calls h, c.2 = h c.1 := by induction p with | ret => nofun | ask _ _ ih => exact List.forall_mem_cons.2 ⟨rfl, ih _⟩
def asc : List ℕ → Bool
  | a :: b :: l => if a < b then asc (b :: l) else false
  | _ => true
theorem asc_ok : ∀ l, asc l = true → l.IsChain (· < ·)
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: l, h => by rw [asc] at h; split at h; exacts [.cons_cons ‹_› (asc_ok _ h), by cases h]
theorem asc_nd {α β} {l : List α} {f : α → β} (g : β → ℕ) (h : asc ((l.map fun x => g (f x)).mergeSort Nat.ble) = true) : (l.map f).Nodup :=
  List.Nodup.of_map g (by rw [List.map_map]; exact (List.mergeSort_perm _ _).nodup_iff.mp ((List.isChain_iff_pairwise.mp (asc_ok _ h)).imp ne_of_lt))
namespace ByteImages
section
variable {α : Type} (b : ByteArray)
def chunkP (t lim : ℕ) (rt : Bool) (k : D → OP In Out α) : ℕ → Bool → ℕ → D → OP In Out α
  | 0, f, o, c => .ask (call c t (lim - o) (8 * rt.toNat + 2 + f.toNat) (d32 b lim o) (d32 b lim (o + 32))) fun y => k (low y)
  | n + 1, f, o, c => .ask (call c t 64 f.toNat (d32 b lim o) (d32 b lim (o + 32))) fun y => chunkP t lim rt k n false (o + 64) (low y)
def treeP : ℕ → ℕ → Bool → ℕ → (D → OP In Out α) → OP In Out α
  | 0, t, rt, lim, k => chunkP b t lim rt k ((lim - 1024 * t - 1) / 64) true (1024 * t) IV
  | h + 1, t, rt, lim, k => if lim ≤ 1024 * (t + 2 ^ h) then treeP h t rt lim k else treeP h t false (1024 * (t + 2 ^ h)) fun x => treeP h (t + 2 ^ h) false lim fun y => .ask (call IV 0 64 (8 * rt.toNat + 4) x y) fun z => k (low z)
theorem chunkP_run (t lim rt) (k : D → OP In Out α) : ∀ n f o c, (chunkP b t lim rt k n f o c).run E = (k (chunkB b t lim rt n f o c)).run E
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => chunkP_run t lim rt k n _ _ _
theorem treeP_run : ∀ h t rt lim (k : D → OP In Out α), (treeP b h t rt lim k).run E = (k (treeB b h t rt lim)).run E
  | 0, _, _, _, _ => chunkP_run ..
  | h + 1, t, rt, lim, k => by rw [treeP, treeB]; split; exact treeP_run ..; rw [treeP_run, treeP_run]; rfl
end
open SliceQuantum KeccakPrograms.ByteWires in
/-- cid by calls -/
def cidP (sh : List ℕ) (c x : ByteArray) : OP (List TowerField.K) (List TowerField.K) (List TowerField.K) := let g := (sh.getD · 0); let f := fun b i => BitVec.ofNat 64 (le b (8 * i) 8); let p := fun k w n => chainP k w n (List.range ((n + 15) / 16))
  (p 7 (fun i => .ofNat 64 ([0x4c4e, g 0, g 1, g 2, g 3, g 4, g 5, g 6, max 4 (g 13), c.size / 8, 24, g 7, 4 + 32 * (g 8 / 2 % 2 * 8 + g 8 / 8 * 2) + 512 * (g 8 / 4 % 2) + 1024 * g 12, g 9, g 10, g 11].getD i 0)) 16 [0, 0, 0, 0]).bind fun s =>
  (p 8 (f c) (c.size / 8) s).bind fun s => (p 10 (f x) (x.size / 8) s).bind (p 0 (fun i => .ofNat 64 ((if i = 0 then c else x).size / 8)) (if g 9 = 0 then 0 else 2))
theorem cidP_run (sh c x) : (cidP sh c x).run KeccakPerm.kL = KeccakPrograms.ByteWires.cid sh c x := by
  have a : ∀ (p : OP _ _ (List TowerField.K)) (f : _ → OP _ _ (List TowerField.K)), (p.bind f).run KeccakPerm.kL = (f (p.run KeccakPerm.kL)).run KeccakPerm.kL := fun p f => by induction p with | ret => rfl | ask _ _ ih => exact ih _
  have b : ∀ k w n s, (SliceQuantum.chainP k w n (List.range ((n + 15) / 16)) s).run KeccakPerm.kL = KeccakPrograms.ByteWires.chain k w n s := fun k w n s => by
    unfold KeccakPrograms.ByteWires.chain; induction List.range ((n + 15) / 16) generalizing s with | nil => rfl | cons j r ih => exact ih _
  simp only [cidP, KeccakPrograms.ByteWires.cid, a, b]
namespace FTwoLanes
variable (I : Im)
/-- fdBatch by calls -/
def fdBatchP : OP In Out D := let r := sec I.m 3; let p := fun (b : ByteArray) (k : D → OP In Out D) => treeP b 32 0 true b.size k
  p (sec I.m 4) fun x => p (sec I.m 5) fun y => b3 false IV (ws "pq/proof/node/fmt-k".toUTF8 0 4 ++ ws I.m 64 2 ++ ws r 72 40 ++ ws r 0 8 ++ x.l ++ y.l)
def cdP (j : ℕ) := cidP (shpLane I.m j) (sec I.m (6 + 11 * j)) (sec I.m (7 + 11 * j))
def ky (f : FamilyFormats.St) : ℕ := (List.ofFn f).foldl (fun a x => a <<< 64 + x.toNat) 0
/-- the set-up calls are off the slices, have no zero or equal digests; at most 2^13 instances -/
def setB : Bool := let l := (fdBatchP I).callT E []; let u := (cdP I 0).callT KeccakPerm.kL ((cdP I 1).callT KeccakPerm.kL [])
  (l.all fun c => c.1.ct.d ≠ 0x1B00000040#64 ∧ (c.1.ct.d.getLsbD 35 = false ∨ c.1.ct.c = 0) ∧ (low c.2).a ≠ 0) && asc ((l.map fun c => (low c.2).a.toNat <<< 64 + (low c.2).b.toNat).mergeSort Nat.ble) &&
  (u.all fun c => (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8 = 0 ∨ 4 < (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8) && asc ((u.map fun c => ky fun i => c.1.getD i 0).mergeSort Nat.ble) && asc ((u.map fun c => ky fun i => c.2.getD i 0).mergeSort Nat.ble) &&
  decide (l.length ≤ 2 ^ 32 ∧ u.length ≤ 2 ^ 32 ∧ ∀ j < 2, (SliceQuantum.nlOf (shpLane I.m j) (sec I.m (7 + 11 * j))).NI ≤ 13)
attribute [local irreducible] sec b3 ws treeB in
theorem fdBatchP_run : I.fdBatch = (fun y : D => (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)) ((fdBatchP I).run E) := by rw [fdBatchP]; dsimp only; rw [treeP_run, treeP_run]; rfl
attribute [local irreducible] fdBatchP cdP SliceQuantum.nlOf ky asc OP.calls FOneLane.Im.fdBatch E KeccakPerm.kL
theorem setB_ok (h : setB I = true) : (∀ π hJ, ∃ D0, (∃ ω, ω ∈ (ideal π hJ).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ IsG e.1.ct ∧ ¬ Zero π e) ∧ ¬ (sig π).Col (· ∈ D0) ∧ ∃ y, (fdBatchP I).Runs (prim π (· ∈ D0)) y ∧ I.fdBatch = (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)) ∧
    (∀ π hK, π.kf = false → ∃ D0, (∃ ω, ω ∈ (FamilyFormats.ideal π hK).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ FamilyFormats.Wf π e.1) ∧ ∀ j < 2, (cdP I j).Runs (KeccakPrograms.ByteWires.onL (FamilyFormats.prim π (· ∈ D0))) ((cdP I j).run KeccakPerm.kL)) ∧
    ∀ j < 2, (SliceQuantum.nlOf (shpLane I.m j) (sec I.m (7 + 11 * j))).NI ≤ 13 := by
  simp only [setB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, OP.callT_eq, List.append_nil] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, n1, n2, n3⟩ := h
  have fn := fun c m => OP.calls_fn E (fdBatchP I) c (List.mem_reverse.mp m)
  refine ⟨fun π hJ => ?_, fun π hK k => ?_, n3⟩
  · obtain ⟨D, x1, x2, x3, x4, x⟩ := setH (π := π) (hJ := hJ) (((fdBatchP I).calls E).reverse.map (·.1)) (List.forall_mem_map.mpr fun c m => by obtain ⟨p, q, r⟩ := a c m; rw [← fn c m]; exact ⟨p, by simpa using q, fun z => r (by rw [z])⟩)
      (by rw [List.map_map, List.map_congr_left (g := fun c => low c.2) fun c m => by rw [fn c m]; rfl]; exact asc_nd (fun d : Rows.D => d.a.toNat <<< 64 + d.b.toNat) b)
    refine ⟨D, x1, x2.trans (by rwa [List.length_map]), x3, x4, _, OP.runs_of_calls E _ fun c m => ?_, fdBatchP_run I⟩
    have := x _ (List.mem_map_of_mem (List.mem_reverse.mpr m)); rwa [← fn c (List.mem_reverse.mpr m)] at this
  · obtain ⟨D, x1, x2, x3, x⟩ := setK (π := π) (hJ := hK) ((((cdP I 0).calls KeccakPerm.kL).reverse ++ ((cdP I 1).calls KeccakPerm.kL).reverse).map fun c => (fun i => c.1.getD i 0, fun i => c.2.getD i 0))
      (List.forall_mem_map.mpr fun y m => by rw [FamilyFormats.kind, FamilyFormats.TL, k]; exact c y m) (by rw [List.map_map, List.map_map]; exact ⟨asc_nd ky d, asc_nd ky e⟩)
    exact ⟨D, x1, x2.trans (by rwa [List.length_map]), x3, fun j l => OP.runs_of_calls KeccakPerm.kL _ fun c m => x _ (List.mem_map_of_mem (by interval_cases j <;> simp [m]))⟩
end FTwoLanes
end ByteImages
end TowerProofs

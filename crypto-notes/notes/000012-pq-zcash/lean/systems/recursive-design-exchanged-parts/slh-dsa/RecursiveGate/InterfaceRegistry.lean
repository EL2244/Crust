import RecursiveGate.Shape
import RecursiveGate.KeyBinds
/-! The registry of the interface from the files that the key hashes, and the decider of its closed tests. sh reads a shape off its hashed words (tb = its test); kids is advice here (the node texts tie it). -/
namespace RecursiveGate
open RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider LedgerRules.ChainCircuits
variable (key : W4) (k : ByteArray) (S : Array Sp) (kids : ℕ → List (List ℕ)) (sh : Array ℕ → Shp ⊕ Shw) (tb : Array ℕ → Bool)
/-- the row of id i -/
def spec (i : ℕ) : Sp := (S.find? (·.id = i)).getD ⟨0, 0, 0, 0, 0, #[], .empty⟩
def Rg.of : Rg := ⟨cD (encW key), k, files S, S.toList.map (·.id), fun i => addR (rx (spec S i).b) (sh (spec S i).e), kids, fun i => dimB S (spec S i).ib, fun i => (spec S i).ib⟩
def idOk (s : Sp) : Bool := let R := Rg.of key k S kids sh; let i := s.id
  (tb s.e && (qOf R.C s.ib = if R.nq i then some R.rd else none) && (s.ib = 0 → R.rg i ∧ s.e[3]! = 2 ∧ Sz (R.sh i) ∧ Sx.Ok (R.sh i))) && ((R.s i).zb = zbE s.e ∧ (R.s i).nb = s.e[0]! ∧ (R.sh i).isRight = s.wide) && (12 ≤ R.nb i ∧ 3 * R.np i < 2000 ∧ (kids i).length ≤ 64 ∧ (steps (R.ly i).sg).length < 1024 ∧
    (R.nq i → RegionReader.n2 R.rd ≤ R.np i) ∧ (R.rg i → (R.s i).rx = R.rd ∧ R.ib i = 0) ∧ ∀ p ∈ kids i, ∀ j ∈ p, R.rg j = R.rg (p.headD 0)) && (kids i).length = s.ch &&
  (kids i).all fun p => p.Nodup && p.all fun j => (j ∈ R.ids ∧ j < 2 ^ R.ib i ∧ (R.s j).nb ≤ R.nb i ∧ R.nb j ≤ R.nb i ∧ R.ib j ≤ R.ib i) && ((spec S j).e = (spec S (p.headD 0)).e ∧ R.ib j = R.ib (p.headD 0) ∧ rx (spec S j).b = rx (spec S (p.headD 0)).b)
/-- THE TEST: files as hashed, the key is theirs, shapes certified, sizes and slots -/
def okB : Bool := (regOk k S && regKeyRegion k S = ws4 key) && kwOk k && S.all (idOk key k S kids sh tb)
theorem Rg.Ok.wf {R : Rg} (o : R.Ok) {i} (q : R.nq i = true) : RegionReader.wf R.rd = true := by
  obtain ⟨j, m, y⟩ := List.any_eq_true.1 q; replace y := (Bool.and_eq_true_iff.1 y).1; obtain ⟨c, x, -⟩ := o.2.2 j m; rw [← (c.2.2.2.2.2.2.2.1 y).1]
  obtain ⟨e, -⟩ | ⟨w, e, -, -, n⟩ | ⟨w, e, k, -⟩ := x.cases; exacts [absurd y (Bool.eq_false_iff.1 (Sx.no_rg e)), (n ((Sx.un_s e).1 ▸ y)).elim, (show w.s = R.s j from (Sx.un_s e).1) ▸ k.2.2.1]
variable {key k S kids sh tb} {s : Sp} (h : okB key k S kids sh tb = true)
local notation "R" => Rg.of key k S kids sh
theorem spec_mem (n : (S.toList.map (·.id)).Nodup) (m : s ∈ S) : spec S s.id = s := by
  unfold spec; cases e : S.find? (·.id = s.id) with
  | none => exact absurd (Array.find?_eq_none.1 e s m) (by simp)
  | some t => exact List.inj_on_of_nodup_map n (Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some e)) (Array.mem_toList_iff.2 m) (by simpa using Array.find?_some e)
theorem ids_mem {i} : i ∈ (R).ids ↔ ∃ s ∈ S, s.id = i := by simp [Rg.of]
include h
attribute [local irreducible] addR rx qOf Rg.rg Rg.nq Rg.rd RegionReader.n2 Sx.Ok Sz dimB files steps Rg.ly
theorem okB_sp : regOk k S = true ∧ regKeyRegion k S = ws4 key ∧ kwOk k = true ∧ ∀ s ∈ S, idOk key k S kids sh tb s = true := by
  simpa only [okB, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem, and_assoc] using h
/-- what a row gives: file, shape, id bits; the fast tests; sizes; slots -/
theorem okB_id (m : s ∈ S) : let i := s.id; ((R).C i = s.b ∧ (R).sh i = addR (rx s.b) (sh s.e) ∧ (R).ib i = s.ib ∧ (R).nb i = dimB S s.ib ∧ ((R).sh i).isRight = s.wide ∧ tb s.e = true) ∧
    (cOkF ((R).C i) ((R).s i).zb ((R).s i).nb = true ∧ (∀ j < 2 ^ (R).ib i, ∃ zb nb, nb ≤ (R).nb i ∧ cOkF ((R).C j) zb nb = true) ∧ capE s.e ≤ 2 ^ ((R).s i).nb ∧ ((R).s i).zb = zbE s.e) ∧
    (0 < i ∧ i < 256 ∧ 12 ≤ (R).nb i ∧ 3 * (R).np i < 2000 ∧ (kids i).length ≤ 64 ∧ (steps ((R).ly i).sg).length < 1024 ∧
      ((R).nq i → RegionReader.n2 (R).rd ≤ (R).np i) ∧ ((R).rg i → ((R).s i).rx = (R).rd ∧ (R).ib i = 0) ∧ ∀ p ∈ kids i, ∀ j ∈ p, (R).rg j = (R).rg (p.headD 0)) ∧ (s.r1 < 65536 ∧ (kids i).length = s.ch) ∧
    ∀ p ∈ kids i, p.Nodup ∧ ∀ j ∈ p, (j ∈ (R).ids ∧ j < 2 ^ (R).ib i ∧ ((R).s j).nb ≤ (R).nb i ∧ (R).nb j ≤ (R).nb i ∧ (R).ib j ≤ (R).ib i) ∧ (R).sh j = (R).sh (p.headD 0) ∧ (R).nb j = (R).nb (p.headD 0) ∧ (R).ib j = (R).ib (p.headD 0) := by
  obtain ⟨a, -, -, b⟩ := okB_sp h; obtain ⟨-, f, -, n⟩ := regOk_sp a; obtain ⟨-, c, r, l⟩ := fileOk_sp (f s m); have e := spec_mem n m; have g : (R).C s.id = s.b := files_mem n m
  replace b := b s m; simp only [idOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at b; obtain ⟨⟨⟨⟨t, z⟩, u⟩, v⟩, w⟩ := b
  exact ⟨⟨g, congrArg (fun x : Sp => addR (rx x.b) (sh x.e)) e, congrArg (·.ib) e, congrArg (fun x : Sp => dimB S x.ib) e, z.2.2, t.1.1⟩, ⟨by rw [g, z.1, z.2.1]; exact c, files_ok a _, z.2.1 ▸ l, z.1⟩, ⟨r.1, r.2.1, u⟩, ⟨r.2.2.2.1, v⟩,
    fun p x => ⟨(w p x).1, fun j y => have y := (w p x).2 j y; ⟨y.1, congrArg₂ addR y.2.2.2 (congrArg sh y.2.1), congrArg (dimB S) y.2.2.1, y.2.2.1⟩⟩⟩
/-- the region: the decider's file; a flat id has it, with its certificate; no other id has -/
theorem okB_rg (m : s ∈ S) : let i := s.id; qOf (R).C ((R).ib i) = (if (R).nq i then some (R).rd else none) ∧ (s.ib = 0 → (R).rg i ∧ s.e[3]! = 2 ∧ Sz ((R).sh i) ∧ Sx.Ok ((R).sh i)) ∧ (s.ib ≠ 0 → (R).sh i = sh s.e ∧ (R).rg i = false) := by
  obtain ⟨a, -, c, -⟩ := okB_id h m; have r := (fileOk_sp ((regOk_sp (okB_sp h).1).2.1 s m)).2.2.1.2.2.2.2.2.1; have b := (okB_sp h).2.2.2 s m
  simp only [idOk, Bool.and_eq_true, decide_eq_true_eq] at b
  exact ⟨a.2.2.1 ▸ b.1.1.1.1.1.2, b.1.1.1.1.2, fun n => ⟨a.2.1.trans (by rw [addR, if_pos (by_contra (mt r.2 n))]), Bool.eq_false_iff.2 fun y => n (a.2.2.1 ▸ (c.2.2.2.2.2.2.2.1 y).2)⟩⟩
theorem okB_k : kOk k = true := (blkF_sp (regOk_sp (okB_sp h).1).1).2.1
/-- the test gives the closed premises of the interface -/
theorem okB_ok (t : ∀ e, tb e = true → Sx.Ok (sh e)) : (R).Ok := ⟨okB_k h, (okB_sp h).2.2.1, fun i m => by
  obtain ⟨s, n, rfl⟩ := ids_mem.1 m; obtain ⟨a, b, c, -, d⟩ := okB_id h n
  exact ⟨c, if z : s.ib = 0 then ((okB_rg h n).2.1 z).2.2.2 else ((okB_rg h n).2.2 z).1 ▸ t _ a.2.2.2.2.2, cOkF_ok b.1, fun j _ l => let ⟨z, n, x, y⟩ := b.2.1 j l; ⟨z, n, x, cOkF_ok y⟩, fun p x j y => ((d p x).2 j y).1⟩⟩
/-- one key, one registry, or a named collision -/
theorem okB_binds {k' S' kids' sh' tb'} (g : okB key k' S' kids' sh' tb' = true) : (k = k' ∧ S = S') ∨ Clash (b2 0x6765727170) (msg k S) (msg k' S') ∨
    (∃ i, ∃ (u : i < (wide k).size) (v : i < (wide k').size), Clash hsh (wide k)[i] (wide k')[i]) ∨ ∃ i, ∃ (u : i < S.size) (v : i < S'.size), Clash hsh (img k (wW k) S[i]) (img k' (wW k') S'[i]) ∨ Clash (bytes <| hsh ·) (rx S[i].b) (rx S'[i].b) :=
  key_binds (okB_sp h).1 (okB_sp g).1 ((okB_sp h).2.1.trans (okB_sp g).2.1.symm)
#print axioms okB_ok
#print axioms okB_binds
end RecursiveGate

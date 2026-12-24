import Plants.ClaimFailures
import Proof.RealCompression
import Validator.Validator
/-! The validator without its checks on block proofs. It keeps the test of the files, the other rules for blocks and the list of the ledger's calls.
At the validator's own parameters it takes a block that shows all four losses, and so fails End. The kernel evaluates the block. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace ReadStatement.Unproved
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.DerivationTables List
open Planted (le)
variable (pk : W) (c : Cfg)
/-- block, with no proof asked for: the tests on a stamp stay, but for those on the proof's bytes -/
def bareBlock (s : Led c) (b : List Str) : Option (Led c) := let d := dial c; let o := opsR c; let h := limbs (b.getD 0 []); let x := b.getD 2 []; let u := schC (fun _ => d) s.st.1.n
  (checkBlock (d.P.re u.1) o ((hsR c).re u.2) {} (lane0 d.P) (fun _ _ => true) s.st (toW (w4 h 0), toW (w4 h 4)) x).toOption.bind fun r =>
    if r.2.1.length ≤ 32 ∧ r.2.1.all fun p => (p.map (·.1.As.length)).sum ≤ 1024 && nodeR o d.P {gyR 0 with blk := 0} true [] (fun _ _ _ _ => true) p
    then some ⟨r.1, r.2 :: s.ch, s.Q ++ r.2.1.map (s.ch.length, ·, [])⟩ else none
/-- chain, with no proof asked for: the same rules, and the same list but for the calls that check proofs -/
def bareChain (bs : List (List Str)) : Option (List (List U) × Used) := (bs.foldlM (bareBlock c) ⟨(genesis (opsR c) (dial c).P (hsR c), (lane0 (dial c).P).init), [], []⟩).bind fun s =>
  let m := msgs c s; let u := spell c m; let l := lanes0 pk ++ u.2
  if s.Ok c bs m ∧ u.1.length + l.length ≤ 2 ^ 8 * (bs.flatten.flatten.length + 16) then some ([], u.1, l) else none
def bare : Validator := {mkR pk with run := fun c fl ad bs => if cutB fl && (adv (dec fl) ad).any (ldB pk c (keyOf fl) (dec fl)) then bareChain pk c bs else none}
/-! It takes every chain that the validator takes, and lists some of the same calls. -/
def strip (s : Led c) : Led c := ⟨s.st, s.ch, s.Q.map fun q => (q.1, q.2.1, [])⟩
variable {pk c}
theorem block_bare {κ s b s'} (h : block c κ s b = some s') : bareBlock c (strip c s) b = some (strip c s') := by
  obtain ⟨r, e, h⟩ := Option.bind_eq_some_iff.1 h
  simp only at h; split at h <;> cases h
  next k =>
    refine Option.bind_eq_some_iff.2 ⟨r, e, (if_pos ⟨k.1 ▸ k.2.1, all_eq_true.2 ?_⟩).trans (congrArg some ?_)⟩; swap
    · intro p v; rw [← map_fst_zip (l₁ := r.2.1) (l₂ := b.drop 3) k.1.ge] at v; obtain ⟨y, w, rfl⟩ := mem_map.1 v
      have := all_eq_true.1 k.2.2.2 y w; simp only [nodeR, form, Bool.and_eq_true] at this ⊢; exact ⟨this.1.1, ⟨this.2.1.1, this.2.1.2.1, rfl⟩, trivial⟩
    simp only [strip, map_append, map_map, Function.comp_def]
    rw [← map_fst_zip (l₁ := r.2.1) (l₂ := b.drop 3) k.1.ge, map_map, map_fst_zip k.1.ge]; rfl
theorem blocks_bare {κ} : ∀ {bs : List (List Str)} {s s'}, bs.foldlM (block c κ) s = some s' → bs.foldlM (bareBlock c) (strip c s) = some (strip c s')
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by obtain ⟨_, a, h⟩ := Option.bind_eq_some_iff.1 h; exact Option.bind_eq_some_iff.2 ⟨_, block_bare a, blocks_bare h⟩
theorem bare_more {fl ad bs r} (h : (mkR pk).run c fl ad bs = some r) : ∃ C ⊆ r.2.1, (bare pk).run c fl ad bs = some ([], C, r.2.2) := by
  simp only [mkR, runR, bare] at h ⊢; split at h; swap; cases h
  next k =>
    obtain ⟨s, e, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h; split at h <;> cases h
    next w =>
      have m : msgs c (strip c s) = msgs c s := by simp only [msgs, strip, flatMap_map]
      refine ⟨_, fun _ v => mem_append_right _ (mem_append_right _ v), (if_pos k).trans (Option.bind_eq_some_iff.2 ⟨_, blocks_bare e, ?_⟩)⟩
      simp only [m]; exact if_pos ⟨w.1, by have := w.2.2; simp only [length_append] at this ⊢; omega⟩
/-! One block: a mint of 10, and a payment that makes a note of 100, makes the minted note again, and spends it. -/
def acct : Acct := ⟨1, [(num 77, 0)], 0, 0⟩
def note : Note := ⟨H c0 1 ((acct.msgs c0).headD default).2, num 5, num 6, H c0 39 [num 9], 10⟩
def big : Note := {note with psi := num 8, v := 100}
/-- terms whose first output is not the one mined -/
def plan : Plan := ⟨0, 0, [(false, 0, num 50), (false, 0, note.cm c0), (true, 0, note.cm c0)], some (0, 0, 0), 0, 0, 9⟩
def named : Claims := ⟨[big, note], [], [plan], [acct]⟩
def body (A x y g g' k : W) : Str := le 2 1 ++ le 4 1 ++ (le 2 3 ++ le 9 0 ++ le 4 1 ++ A.bytes ++ le 5 0 ++ [x, num 2, y, num 4, g, g'].flatMap W.bytes ++ le 8 0 ++ (num 3).bytes) ++ le 5 1 ++ le 4 0 ++
  le 4 1 ++ (num 9).bytes ++ k.bytes ++ le 8 10
/-! The hash values in the block: the word of the terms, two commitments, the nullifiers of both notes, the mint's key and the header. -/
def wA : W := ⟨11661979689426585084, 11151776797484767391, 9856927324779726674, 9453658742415106768⟩
def w100 : W := ⟨13918784092461965464, 15372535665145422401, 11973143423468599941, 5867676318356827966⟩
def w10 : W := ⟨9568943287641244366, 5627768819747311827, 9513479885964395542, 7719694281711452387⟩
def wN0 : W := ⟨9678713335867005809, 988322524168170571, 7432196592156076967, 6898034515085084406⟩
def wN1 : W := ⟨851269177958028609, 66885131931210931, 2181553545856771623, 1241476652540991215⟩
def wM0 : W := ⟨8199774700925763278, 14694030660116886282, 10175102386976326085, 10412060826475806748⟩
def wM1 : W := ⟨11510829599895736384, 16757502137870749272, 3275194533431005130, 17167377031410633633⟩
def wK : W := ⟨10057502244838778747, 7625653482214030115, 8703923372959314704, 17466486379422925806⟩
def h0 : W := ⟨17798400486202387697, 4676501398280402075, 25794605857702273, 611243232772970488⟩
def h1 : W := ⟨936246646278949276, 16050977838506230119, 11683393066935735511, 6338217665055901096⟩
def bs : List (List Str) := [[h0.bytes ++ h1.bytes, [], body wA w100 w10 wN0 wN1 wK]]
/-! Forms of the hashes that the kernel evaluates fast. -/
theorem chid0 : c0.chid = pk0 := by rw [chid_F, chidF, b3, real_F]; decide +kernel
def first (t : ℕ) : Call := ⟨0, .ofNat (64 + 2 ^ 32 * (1 + 0)), IV, tag c0 0 t, pk0⟩
/-- The match evaluates the tag, so that the state after it is computed once. -/
def runK : Msg → List Call × W
  | (t + 1, x :: l) => let y := chunk realF 0 10 0 (l.length / 2) (32 + 32 * l.length) 0 (realF (first (t + 1))).1 ((x :: l).flatMap W.l); (first (t + 1) :: y.1, y.2)
  | m => Msg.run c0 m
theorem run_eq : Msg.run c0 = runK := by
  funext ⟨t, l⟩; rcases t with _ | t; rfl; rcases l with _ | ⟨x, l⟩; rfl
  rw [Msg.run, real_F, chid0, runK, show ((t + 1, x :: l).2.length + 1) / 2 = l.length / 2 + 1 by simp; omega, chunk, show 64 + 32 * (t + 1, x :: l).2.length - 64 = 32 + 32 * l.length by simp; omega]; rfl
theorem H_eq : H c0 = fun t l => (runK (t, l)).2 := by funext t l; rw [H, run_eq]
def leaf (l : List W) : List U := (pk0 :: l).flatMap W.l ++ [12322974480392519680]
def ones : W := ⟨-1, -1, -1, -1⟩
def pK : List U → W4 := RecursiveGate.memo ([leaf [0, w100, wN0, w10], leaf [w10, ones, ones, ones]].map fun a => (a, QuadByteHash.Fast.p12 a)) QuadByteHash.Fast.p12
theorem pK_eq : QuadByteHash.p12 = pK := by rw [pK, RecursiveGate.memo_eq, QuadByteHash.p12_eq_fast]
def Call.key (u : Call) : List ℕ := (u.t :: u.lf :: [u.k, u.p, u.q].flatMap W.l).map (·.toNat)
def out (k : List ℕ) : ℕ := let v := k.map UInt64.ofNat; (realF ⟨v.getD 0 0, v.getD 1 0, w4 v 2, w4 v 6, w4 v 10⟩).1.a.toNat
def outK (k : List ℕ) : ℕ := (pK (k.map UInt64.ofNat)).a.toNat
def Clean (l : List Call) (q : List (List U)) : Bool := let d := (l.map Call.key).eraseDups.map out ++ (q.map (·.map (·.toNat))).eraseDups.map outK; d.Nodup ∧ 0 ∉ d
theorem out_key (u : Call) : out (Call.key u) = (real u).1.a.toNat := by
  simp only [out, Call.key, map_map, Function.comp_def, UInt64.ofNat_toNat, map_id', real_F]; rfl
theorem clean_ok {l q} (h : Clean l q = true) : ¬ Pair (Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0) (Sum.elim (· ∈ l) fun x => x ∈ q ∧ x.length = 21) := by
  obtain ⟨n, z⟩ := of_decide_eq_true h
  let k : Call ⊕ List U → List ℕ ⊕ List ℕ := Sum.map Call.key (·.map (·.toNat))
  let d := (l.map Call.key).eraseDups.map Sum.inl ++ (q.map (·.map (·.toNat))).eraseDups.map Sum.inr
  have e : (l.map Call.key).eraseDups.map out ++ (q.map (·.map (·.toNat))).eraseDups.map outK = d.map (Sum.elim out outK) := by simp only [d, map_append, map_map]; rfl
  rw [e] at n z
  have v : ∀ x, Sum.elim (· ∈ l) (fun x => x ∈ q ∧ x.length = 21) x → k x ∈ d ∧ Sum.elim out outK (k x) = (Sum.elim (real · |>.1) (fun l => w4 (kec 12 l) 0) x).a.toNat
    | .inl u, m => ⟨mem_append_left _ (mem_map_of_mem (mem_eraseDups.2 (mem_map_of_mem m))), out_key u⟩
    | .inr u, m => ⟨mem_append_right _ (mem_map_of_mem (mem_eraseDups.2 (mem_map_of_mem m.1))), by
      simp only [k, Sum.map_inr, Sum.elim_inr, outK, map_map, Function.comp_def, UInt64.ofNat_toNat, map_id', ← pK_eq, ← kecEq u m.2]; rfl⟩
  have i : Function.Injective k := Sum.map_injective.2 ⟨fun ⟨_, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ⟨_, _, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ e => by
    simpa [Call.key, W.l, UInt64.toNat_inj, and_assoc] using e, map_injective_iff.2 fun _ _ => UInt64.toNat_inj.1⟩
  rintro ⟨x, a, b | ⟨y, b, ne, q⟩⟩
  · exact z (mem_map.2 ⟨_, (v x a).1, by rw [(v x a).2, b]; rfl⟩)
  · exact ne (i (inj_on_of_nodup_map n (v x a).1 (v y b).1 (by rw [(v x a).2, (v y b).2, q])))
theorem tree_one (t d x) : tree c t (d + 1) [x] = (H c t [(tree c t d [x]).1, 0], (t, [(tree c t d [x]).1, 0]) :: (tree c t d [x]).2) := by
  have : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [tree, take_of_length_le (l := [x]) this, drop_of_length_le (l := [x]) this, show tree c t d [] = (0, []) by rw [tree], append_nil]; nofun
theorem values : [H c0 16 ((plan.msgs c0).headD default).2, big.cm c0, note.cm c0, big.nf c0 0, big.nf c0 1, note.nf c0 0] = [wA, w100, w10, wM0, wM1, wN0] := by
  simp only [plan, big, note, acct, Plan.msgs, Note.cm, Note.nf, Note.nfm, Note.msgs, Acct.msgs, map_cons, map_nil, tree_one, tree, H_eq]; decide +kernel
theorem facts : ((parse bs).any fun ch => (ch.pool = 10 ∧ w100 ∈ ch.leaves c0 ∧ 1 < (ch.leaves c0).count w10) ∧
    ch.bodies.map (fun b => (b.s.As, b.x, b.pairs)) = [([wA], 0, [(w100, num 2), (w10, num 4), (wN0, wN1)])] ∧ ch.len = 1) = true := by
  delta Chain.leaves; rw [H_eq]; decide +kernel
theorem listed : ((bareChain pk0 c0 bs).any fun r => Clean (named.calls c0 ⟨1, [], []⟩ ++ r.2.1) r.2.2) = true := by
  simp only [named, Claims.calls, plan, big, note, acct, Plan.msgs, Note.cm, Note.nfm, Note.msgs, Acct.msgs, map_cons, map_nil, flatMap_cons, flatMap_nil, tree_one, tree, H_eq]
  delta bareChain bareBlock spell msgs opsR opsQuadK; rw [pK_eq, run_eq, opsB_fast]; decide +kernel
attribute [local irreducible] H Note.cm Note.nf Claims.calls Chain.leaves parse Clean in
/-- The block passes every rule that is left, shows the four losses with no signature given, and the listed and named calls show no Pair. -/
theorem bare_takes : ∃ C Q, bareChain pk0 c0 bs = some ([], C, Q) ∧ ∃ ch ∈ parse bs, named.Fits ∧
    (ch.Sup c0 [big] ∧ ch.Dbl c0 named.notes ∧ named.Dev c0 ch ∧ named.Thf c0 ch fun _ _ => False) ∧
    ¬ Pair (Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0) (Sum.elim (· ∈ named.calls c0 ch ++ C) fun x => x ∈ Q ∧ x.length = 21) := by
  obtain ⟨⟨r, C, Q⟩, a, k⟩ := (Option.any_eq_true ..).1 listed
  obtain rfl : r = [] := by
    obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a; simp only at a; split at a <;> cases a; rfl
  obtain ⟨ch, p, f⟩ := (Option.any_eq_true ..).1 facts
  obtain ⟨⟨f1, f2, f3⟩, f4, f5⟩ := of_decide_eq_true f
  have v := values; simp only [cons.injEq, and_true] at v; obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
  obtain ⟨b, e, g⟩ := map_eq_singleton_iff.1 f4; simp only [Prod.mk.injEq] at g; obtain ⟨g1, g2, g3⟩ := g
  have m : b ∈ ch.bodies := e ▸ .head _
  have fit : named.Fits := ⟨forall_mem_cons.2 ⟨show 100 < 2 ^ 64 by decide, forall_mem_singleton.2 (show 10 < 2 ^ 64 by decide)⟩, nofun,
    forall_mem_singleton.2 ⟨show 3 ≤ 4 by decide, show ∀ x ∈ [0, 0, 9, 0, 0], x < 2 ^ 64 by decide⟩, forall_mem_singleton.2 (show 1 < 2 ^ 64 ∧ 1 ≤ 16 by decide)⟩
  have live : ∀ b ∈ ch.bodies, ∀ i, ¬ b.Shows c0 i big := by
    rw [e]; refine forall_mem_singleton.2 fun i ⟨y, u, w⟩ => ?_
    rw [g2, v4, show 0 + 1 = 1 from rfl, v5] at w; replace u := mem_of_getElem? u; rw [g3] at u; exact (show ∀ y ∈ [(w100, num 2), (w10, num 4), (wN0, wN1)], ¬ (y.1 = wM0 ∨ y.2 = wM1) by decide) y u w
  have sup : ch.Sup c0 [big] := ⟨nodup_singleton _, forall_mem_singleton.2 ⟨v2 ▸ f2, live⟩, f1.trans_lt (show (10 : ℤ) < (100 + 0 : ℕ) by decide)⟩
  have dbl : ch.Dbl c0 named.notes := ⟨note, .tail _ (.head _), .inl (v3 ▸ f3)⟩
  have dev : named.Dev c0 ch := .inr ⟨b, m, .inr (.inr (.inr ⟨plan, .head _, 0, wA, by rw [g1]; rfl, v1.symm, fun x =>
    by have : (b.pairs[0]?).map Prod.fst = some (num 50) := (x.2.2.2.2 ((false, 0, num 50), 0) (.head _)).1; rw [g3] at this; revert this; decide⟩))⟩
  have thf : named.Thf c0 ch fun _ _ => False := ⟨acct, .head _, note, .tail _ (.head _), by rw [note], v3 ▸ count_pos_iff.1 (by omega), b, m, 2, ⟨(wN0, wN1), by rw [g3]; rfl, .inl (by rw [g2, v6])⟩,
    fun ⟨_, _, s, _, _, _, _, k, x⟩ => match s, k, x with
      | [], k, _ => nomatch k
      | _ :: _, _, x => let ⟨_, _, x⟩ := x _ (.head _); x⟩
  refine ⟨C, Q, a, ch, p, fit, ⟨sup, dbl, dev, thf⟩, ?_⟩
  rw [show named.calls c0 ch = named.calls c0 ⟨1, [], []⟩ by simp only [Claims.calls, f5]]; exact clean_ok k
theorem bare_run {fl ad bs bs'} (h : ((mkR pk).run c fl ad bs').isSome) : (bare pk).run c fl ad bs = bareChain pk c bs := by
  simp only [mkR, runR, bare] at h ⊢; split at h; exacts [if_pos ‹_›, nomatch h]
attribute [local irreducible] real Claims.calls in
theorem bite {V : Validator} {fl ad bs C Q ch} {N : Claims} (r : V.run c fl ad bs = some ([], C, Q)) (p : ch ∈ parse bs) (f : N.Fits) (l : ch.Dbl c N.notes)
    (n : ¬ Pair (Sum.elim (real · |>.1) fun l => w4 (kec 12 l) 0) (Sum.elim (· ∈ N.calls c ch ++ C) fun x => x ∈ Q ∧ x.length = 21)) : ¬ End V := fun e => by
  obtain ⟨-, _, p', e⟩ := e c fl ad _ _ r
  cases Option.mem_unique p p'
  obtain ⟨x, u, z⟩ | ⟨_, ⟨⟩, -⟩ := e [] N f trivial nofun (.inr (.inl l))
  have t : ∀ x, Sum.elim (Tied {u | u ∈ [] ++ N.calls c ch ++ (C ++ [])}) (fun l => l ∈ Q ++ [] ∧ l.length = 21) x → Sum.elim (· ∈ N.calls c ch ++ C) (fun x => x ∈ Q ∧ x.length = 21) x
    | .inl _, t => by cases t <;> simp_all
    | .inr _, t => by simpa using t
  exact n ⟨x, t x u, z.imp_right fun ⟨y, w, q⟩ => ⟨y, t y w, q⟩⟩
/-- FAILS, on any files and advice with which the validator takes some chain. -/
theorem bare_fails {fl ad bs'} (h : (theR.run c0 fl ad bs').isSome) : ¬ End (bare pk0) :=
  let ⟨_, _, a, _, p, f, l, n⟩ := bare_takes; bite ((bare_run h).trans a) p f l.2.1 n
#print axioms bare_more
#print axioms bare_takes
#print axioms bare_fails
end ReadStatement.Unproved

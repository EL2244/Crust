import CacheLogWallet
import AddressUnlinkability
/-! Limits of the symbolic attacker and of the trace lemmas. -/
namespace WalletSymbolic
open Tm
/-- A pad used on two plaintexts passes SE: left (0 xor p, 1 xor p), right (0 xor p, 2 xor p). A real observer adds the two
    fields. hdr_pad_once and out_pad_once are what exclude this for the wallet. -/
theorem two_time_pad : SE (Com (fun t => t = nm 0 ∨ t = h .pad (nm 0)) (· = h .pad (nm 0)))
    (fun b : Bool => msk (num (if b then 1 else 0)) (h .pad (nm 0)))
    (fun b => msk (num (if b then 2 else 0)) (h .pad (nm 0))) := by
  have side : ∀ n, Side (fun t => t = nm 0 ∨ t = h .pad (nm 0)) (Com (fun t => t = nm 0 ∨ t = h .pad (nm 0)) (· = h .pad (nm 0)))
      (fun b : Bool => msk (num (if b then n else 0)) (h .pad (nm 0))) := fun n =>
    ⟨com_closed (by rintro _ rfl; exact ⟨_, _, rfl, by simp [Bd]⟩), fun _ c => c.1, fun _ => by simp [w0],
     fun i t c s => c.2 _ rfl (Sub.trans (by simp [Sub]) s), fun _ => by simp [Opq]⟩
  exact static_equiv (side 1) (side 2) (fun i j => by cases i <;> cases j <;> simp) fun j => .chal j
/-- the frame of equal_leakage holds every field of every cell, the salt s and every link -/
theorem frame_has {S W} {m : S → Nat} {md} (F : Fam S W) (op) :
    (∀ s i f, i < m s → ∃ j, F.frame (m := m) (md := md) op j = (F.P s i).fld (F.r s) i f) ∧
    ∀ w, (∃ j, F.frame (m := m) (md := md) op j = saltOf (F.e w) 0) ∧
      ∀ i, ∃ j, F.frame (m := m) (md := md) op j = linkOf (F.e w) (F.st w i) i :=
  ⟨fun s i f l => ⟨.inl ⟨(s, i, .f f), l, .inl ⟨f, rfl⟩⟩, rfl⟩, fun w => ⟨⟨.inr (.inl (w, 0)), rfl⟩, fun i => ⟨.inr (.inr (w, i)), rfl⟩⟩⟩
/-- the observer of SE opens a memo under a key that it knows -/
theorem memo_opens {C : Tm → Prop} {k ad cm : Tm} (c : C (h .mem k)) (n : C (num 1)) :
    ¬ SE C (fun _ : Unit => memOf k ad cm (num 1)) (fun _ => memOf k ad cm (num 2)) := fun e => by
  have := (e (.des .snd (.des .uns (.var ()) (.known _ c)) (.known _ n)) (.known _ n)).2
  simp [Rc.eval, des, memOf] at this
/-- the leaf word in own_exact is that of an output of a cell -/
theorem cell_word (c : Cell) : c.o0.w = num 0 ⊗ num c.amt ⊗ num 0 ∧ c.o1.w = num 0 ⊗ num 0 ⊗ num 0 := ⟨rfl, rfl⟩
section
variable [Sc] {H U : Tm → Prop} {B : Acct} {d : Tm}
/-- beside the frame, the observer of unlinkable knows no KEM key or fingerprint of a challenge account, and none of these four fields of a mint to it -/
theorem unlinkable_withholds (a : AOK H U B d) (d' : Tm) :
    ¬ Com H U (B.addr d').e ∧ ¬ Com H U (B.addr d').au ∧
    ∀ ovk pos prev mu N t fs, let m := mkMint ovk (B.addr d') pos prev mu N t fs
      ¬ Com H U m.cm ∧ ¬ Com H U m.c ∧ ¬ Com H U m.out ∧ ¬ Com H U m.mem := by
  refine ⟨fun c => c.2 _ a.us ?_, fun c => c.2 _ a.us ?_, fun _ _ _ _ _ _ _ =>
    ⟨fun c => c.2 _ a.us ?_, fun c => c.2 _ a.us ?_, fun c => c.2 _ a.us ?_, fun c => c.2 _ a.us ?_⟩⟩ <;>
  simp [mkMint, cmOf, cmRaw, rcmOf, kPay, kNote, muOf, encOf, memOf, Addr.adr, Addr.au, Addr.body, Acct.addr, mkAddr, ekOf, Sub, Sub.refl]
/-- no payment to a challenge account is opened with the payer's outgoing key -/
theorem unlinkable_no_ovk (a : AOK H U B d) (p q : Plan) (d' v t k) (e : p.o1 = .pay (B.addr d') v t k) :
    ¬ Ag1 (Com H U) p q .ovk := by
  rintro ⟨A, _, _, x, _, _, _, _, _, _, c, _⟩
  rw [e] at x; cases x; exact (unlinkable_withholds a d').1 c
end
end WalletSymbolic

namespace MemorylessTrace
/-- a fork copies RAM: both sessions send the value read before it -/
theorem fork_repeats : sent 0 ctr [.start 0 (0,0) () 0 false, .tick 0, .fork 0 1 0, .step 0 (), .step 1 ()] = [0, 0] := by decide
variable {A M R K Q Co B BH St Rq : Type} [DecidableEq BH]
/-- the cache of cacheP, written only if wr holds of the scan state (a write on a hit) -/
def hitP (wr : St → Bool) (H : List B → BH) (f : K → St → B → St) (s0 : St) (g : K → St → List B × Rq → A → Co → SProg M R) :
    K → List B × Rq → A → Co → Prog (List (Rec BH St)) M R := fun k q a z =>
  .read fun c =>
    .write (fun d => if wr (resume true H (f k) s0 c q.1 q.1.length) then ⟨true, H q.1, resume true H (f k) s0 c q.1 q.1.length⟩ :: d else d) <|
    emb (g k (resume true H (f k) s0 c q.1 q.1.length) q a z)
/-- it refines the same diskless wallet: in this model the host sends no range, so refine_trace does not see the leak -/
theorem hit_ref {G} {H : List B → BH} (hH : Clean G H) (wr) (f : K → St → B → St) (s0 : St)
    (g : K → St → List B × Rq → A → Co → SProg M R) (k q a z) (hq : G q.1) :
    Ref (CInv G H (f k) s0) (hitP wr H f s0 g k q a z) (cacheS f s0 g k q a z) := by
  refine .read fun c hc => ?_
  rw [resume_ok hH hc hq]
  refine .write (fun d hd => ?_) (emb_ref _ _)
  split
  · intro r hr ok
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨_, hq, rfl, rfl⟩
    · exact hd r hr ok
  · exact hd
end MemorylessTrace

namespace MemorylessLogTrace
/-- a shape that reads the key off a message -/
def Nk : Shape (Nat × Nat × Bool) (Option Nat) Nat (Nat ⊕ Nat) Unit where
  l0 := none
  dead := (0, 0, false)
  init q := (4, q, false)
  eff t l := if t.1 = 1 ∧ t.2.2 then some t.2.1 else l
  nxt t _ _ o := if t.1 = 0 then t else (t.1 - 1, t.2.1, decide (o = some (.inr t.2.1)))
  dead_eff _ := rfl
  dead_nxt _ _ := rfl
/-- the write on a hit passes refine_shape under a shape that is not Blind (compare hit_not_blind) -/
theorem hit_passes (k q) : Ref Nk (fun _ => True) id (Nk.init q) (hitP k q) (hitS k) := by
  refine .read (fun _ => rfl) fun c _ _ => .send (fun _ => rfl) fun _ _ => .send (fun _ => rfl) fun _ _ =>
    .write (fun d _ => ⟨trivial, ?_⟩) fun _ _ => .done (fun _ => rfl) fun _ _ => rfl
  by_cases e : k = q <;> simp [Nk, e]
theorem fork_repeats : sent (fun _ => true) 7 [.start 0 (0,0) ([7], ()) 0, .step 0 (), .fork 0 1 0, .step 0 (), .step 1 ()] = [100, 100] := by
  decide
end MemorylessLogTrace
namespace WalletSymbolic.Glue
open MemorylessLogTrace Tm
attribute [local instance] scMK
/-- the wallet of server_blind with one record, written at every range end (all) or only if the scan holds a note -/
def blindP (all : Bool) : Key → List Blk × Rq Unit → Tm → Prog (Ca (List Blk) St) Unit (Nat ⊕ Msg) Unit :=
  scanP id blkStep s0 s0 (fun a _ => .inl a) (fun _ _ _ _ _ => ()) (fun k s _ _ _ => .inr (.bal ((live k.1 s).map (·.2)).sum))
    fun s => all || !s.1.isEmpty
def ranges (all : Bool) (A : Acct) : List Nat :=
  let l : List (MemorylessLogTrace.Op (List Blk × Rq Unit) Unit) := .start 0 (0,0) (c1, .scan) 0 :: steps 0 7 ++ .start 1 (0,0) (c2, .scan) 1 :: steps 1 7
  ((run none (blindP all) (fun _ => (A, nm 41)) (fun i => nm i) (fun os => l.getD os.length (.kill 9)) l.length).out.filterMap
    fun o => o.bind Sum.getLeft?).reverse
/-- the server tells the payee of the first block from another account when the write follows a hit, and not otherwise -/
theorem hit_shows : ranges false ScanExecutable.al ≠ ranges false ScanExecutable.bo ∧
    ranges true ScanExecutable.al = ranges true ScanExecutable.bo := by decide +kernel
/-- a compressing hash, the height mod 3, is clean on the prefixes of one chain of two blocks, and not on two rival chains -/
theorem clean_play : MemorylessTrace.Clean (fun x => ∃ n, x = c2.take n) (fun x => x.length % 3) ∧
    ¬ MemorylessTrace.Clean (fun x => ∃ n, x = c2.take n ∨ x = c2'.take n) (fun x => x.length % 3) := by
  refine ⟨⟨?_, ?_⟩, fun h => absurd (h.inj c2 c2' ⟨2, .inl rfl⟩ ⟨2, .inr rfl⟩ rfl) (by decide +kernel)⟩
  · rintro _ m ⟨n, rfl⟩; exact ⟨_, List.take_take ..⟩
  · rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩ e
    have l : c2.length = 2 := rfl
    simp only [List.length_take, l] at e
    rw [← List.take_length (l := c2), List.take_take, List.take_take, l, show min n 2 = min m 2 by omega]
end WalletSymbolic.Glue

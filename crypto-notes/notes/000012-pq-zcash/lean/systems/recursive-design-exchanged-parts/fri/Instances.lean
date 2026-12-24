import WholeNode
/-! The instances modeM and modeP on words of ten field elements (the tenth is 0 on honest words, free on witnesses); C is a parameter. -/
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
set_option linter.defProp false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List
def Wd := Fin 10 → F
instance : DecidableEq Wd := fun a b => decidable_of_iff (∀ i ∈ finRange 10, (a i).1 = (b i).1) ⟨fun h => funext fun i => Fin.ext (h i (mem_finRange i)), fun e _ _ => e ▸ rfl⟩
def hor (B : Nat) : List Nat → Nat | [] => 0 | a :: l => a + B * hor B l
def lex : List Nat → List Nat → Prop | a :: l, b :: m => lex l m ∨ l = m ∧ a < b | _, _ => False
theorem step {B a b x y : Nat} (h : a < B) (k : x < y) : a + B * x < b + B * y :=
  Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : _ < B * (x + 1)) (Nat.le_trans (Nat.mul_le_mul_left _ k) (Nat.le_add_left ..))
theorem lex_lt {B} : ∀ {l m}, (∀ a ∈ l, a < B) → lex l m → hor B l < hor B m
  | _ :: _, _ :: _, h, .inl e => step (h _ (.head _)) (lex_lt (fun _ q => h _ (.tail _ q)) e)
  | _ :: _, _ :: _, _, .inr ⟨rfl, e⟩ => Nat.add_lt_add_right e _
theorem lex_tot : ∀ {l m : List Nat}, l.length = m.length → l = m ∨ lex l m ∨ lex m l
  | [], [], _ => .inl rfl
  | a :: _, b :: _, e => by
    rcases lex_tot (Nat.succ.inj e) with rfl | h | h
    · rcases Nat.lt_trichotomy a b with h | rfl | h; exacts [.inr (.inl (.inr ⟨rfl, h⟩)), .inl rfl, .inr (.inr (.inr ⟨rfl, h⟩))]
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
theorem lex_map {f : Nat → Nat} {B} (g : ∀ a b, a < b → b < B → f a < f b) : ∀ {l m}, (∀ a ∈ m, a < B) → lex l m → lex (l.map f) (m.map f)
  | _ :: _, _ :: _, h, .inl e => .inl (lex_map g (fun _ q => h _ (.tail _ q)) e)
  | _ :: _, _ :: _, h, .inr ⟨rfl, e⟩ => .inr ⟨rfl, g _ _ e (h _ (.head _))⟩
def dg (B k n : Nat) : List Nat := (range k).map fun i => n / B ^ i % B
theorem hor_dg {B} : ∀ k n, hor B (dg B k n) = n % B ^ k
  | 0, n => by simp [dg, hor, Nat.mod_one]
  | k + 1, n => by
    have : dg B (k + 1) n = n % B :: dg B k (n / B) := by simp [dg, range_succ_eq_map, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [this, hor, hor_dg, Nat.pow_succ', Nat.mod_mul]
/-- emb: slices of 29 bits -/
def embN (n : Nat) : Wd := fun i => if i.1 < 9 then fp (n / (2 ^ 29) ^ i.1 % 2 ^ 29) else 0
def nine (w : Wd) : List Nat := (range 9).map fun i => (w (Fin.ofNat 10 i)).1
def valN (w : Wd) : Nat := hor (2 ^ 29) (nine w)
theorem nine_emb (n) : nine (embN n) = dg (2 ^ 29) 9 n := map_congr_left fun i m => by
  have := mem_range.1 m; have e : i % 10 = i := by omega
  simp only [embN, Fin.ofNat, e, this, ite_true, fp, p]; omega
theorem val_emb {n} (h : n < 2 ^ 256) : valN (embN n) = n := by
  rw [valN, nine_emb, hor_dg, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)))]
def emb (x : W4) : Wd := embN x.toNat
def un (w : Wd) : W4 := .ofNat (valN w)
def byte (w : Wd) : Bool := emb (un w) == w
theorem un_emb (x) : un (emb x) = x := by rw [un, emb, val_emb x.toNat_lt, W4.ofNat_toNat]
theorem byte_emb (x) : byte (emb x) = true := by simp [byte, un_emb]
theorem emb_inj {x y} (e : emb x = emb y) : x = y := by rw [← un_emb x, e, un_emb]
/-- key: elements read from -s on, element 8 first; the tenth breaks ties -/
def kl (s : Nat) (w : Wd) : List Nat := (w 9).1 :: (nine w).map fun e => (e + s) % p
def key (s : Nat) (w : Wd) : Nat := hor p (kl s w)
theorem kl_lt (s w) : ∀ a ∈ kl s w, a < p := forall_mem_cons.2 ⟨(w 9).2, forall_mem_map.2 fun _ _ => Nat.mod_lt _ (by decide)⟩
theorem key_inj {s x y} (hs : s < p) (e : key s x = key s y) : x = y := by
  rcases lex_tot (l := kl s x) (m := kl s y) (by simp [kl, nine]) with h | h | h
  · funext i
    simp only [kl, nine, map_map, cons.injEq, map_inj_left, mem_range, Function.comp] at h
    by_cases c : i.1 < 9
    · have := h.2 i.1 c; have u : Fin.ofNat 10 i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      rw [u] at this; have a := (x i).2; have b := (y i).2; apply Fin.ext; simp only [p] at *; omega
    · have : i = 9 := Fin.ext (by have := i.2; show i.1 = 9; omega)
      subst this; exact Fin.ext h.1
  · exact absurd e (Nat.ne_of_lt (lex_lt (kl_lt s x) h))
  · exact absurd e.symm (Nat.ne_of_lt (lex_lt (kl_lt s y) h))
theorem ord_of {k : Wd → Nat} (i : ∀ x y, k x = k y → x = y) : Gap.Ord fun x y => decide (k x < k y) :=
  ⟨fun _ => by simp, fun _ _ _ a b => by simp at *; omega, fun a b n => by have := mt (i a b) n; simp; omega⟩
/-- on byte words the key order is the numeric order -/
theorem key_emb {s} (hs : s ≤ 2 ^ 29) (x y : W4) : key s (emb x) < key s (emb y) ↔ x.toNat < y.toNat := by
  have d : ∀ n, ∀ a ∈ nine (embN n), a < 2 ^ 29 := fun n => nine_emb n ▸ forall_mem_map.2 fun _ _ => Nat.mod_lt _ (by decide)
  have g : ∀ x y : W4, lex (nine (emb x)) (nine (emb y)) → key s (emb x) < key s (emb y) ∧ x.toNat < y.toNat := fun x y h =>
    ⟨lex_lt (kl_lt _ _) (.inl (lex_map (fun a b u v => by simp only [p]; omega) (d _) h)), val_emb x.toNat_lt ▸ val_emb y.toNat_lt ▸ lex_lt (d _) h⟩
  rcases lex_tot (l := nine (emb x)) (m := nine (emb y)) (by simp [nine]) with h | h | h
  · have : x = y := W4.toNat_inj (by rw [← val_emb x.toNat_lt, ← val_emb y.toNat_lt]; exact congrArg (hor _) h)
    subst this; simp
  · have := g _ _ h; omega
  · have := g _ _ h; omega
theorem lex_at : ∀ (n i) (f g : Nat → Nat), i < n → (∀ j, i < j → j < n → f j = g j) → f i < g i → lex ((range n).map f) ((range n).map g)
  | n + 1, 0, f, g, _, h, e => by
    simp only [range_succ_eq_map, map_cons, map_map]; exact .inr ⟨map_congr_left fun j m => h _ (Nat.succ_pos _) (Nat.succ_lt_succ (mem_range.1 m)), e⟩
  | n + 1, i + 1, f, g, l, h, e => by
    simp only [range_succ_eq_map, map_cons, map_map]; exact .inl (lex_at n i _ _ (by omega) (fun j a b => h _ (Nat.succ_lt_succ a) (Nat.succ_lt_succ b)) e)
/-- the one-sided test of the circuits: equal above place i, smaller at i -/
theorem key_at {s} {x y : Wd} (i : Nat) (h : i < 9) (hi : ∀ j, i < j → j < 9 → x (.ofNat 10 j) = y (.ofNat 10 j)) (e : ((x (.ofNat 10 i)).1 + s) % p < ((y (.ofNat 10 i)).1 + s) % p) : key s x < key s y := by
  refine lex_lt (kl_lt _ _) (.inl ?_)
  simp only [nine, map_map]
  exact lex_at 9 i _ _ h (fun j a b => by simp only [Function.comp, hi j a b]) e
/-- modeM: g is a 29-bit limb of a BLAKE3 word, d a 29-bit witness; x is any field element -/
theorem limbM (x g d : F) (a : g.1 < 2 ^ 29) (b : d.1 < 2 ^ 29) : (x + 1 + d = g → (x.1 + 2 ^ 29) % p < (g.1 + 2 ^ 29) % p) ∧ (g + 1 + d = x → (g.1 + 2 ^ 29) % p < (x.1 + 2 ^ 29) % p) := by
  have := x.2; have o : (1 : F).1 = 1 := rfl
  simp only [Fin.ext_iff, Fin.val_add, o, p] at *; omega
/-- modeP: both elements split canonically at bit 24; r and h are the tested differences -/
theorem limbP (x y : F) (c r h : Nat) (hc : c ≤ 1) (a : r < 2 ^ 24) (b : h < 2 ^ 7) (u : (x.1 % 2 ^ 24 + 1 + r) % p = (y.1 % 2 ^ 24 + 2 ^ 24 * c) % p) (v : (x.1 / 2 ^ 24 + c + h) % p = y.1 / 2 ^ 24 % p) :
    (x.1 + 0) % p < (y.1 + 0) % p := by
  have := x.2; have := y.2; simp only [p] at *; omega
def wid (n : Wd) : Option (F × F × F) := let x := un n
  if byte n ∧ x.a.toNat < 2 ^ 29 ∧ x.b.toNat < 2 ^ 29 ∧ x.c.toNat < 2 ^ 29 ∧ x.d = 0 then some (fp x.a.toNat, fp x.b.toNat, fp x.c.toNat) else none
theorem wid_inj (a b x) (u : wid a = some x) (v : wid b = some x) : a = b := by
  simp only [wid, byte, Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at u v
  obtain ⟨⟨u0, u1, u2, u3, u4⟩, rfl⟩ := u; obtain ⟨⟨v0, v1, v2, v3, v4⟩, e⟩ := v
  simp only [fp, p, Prod.mk.injEq, Fin.mk.injEq] at e
  rw [← u0, ← v0, w4_ext.2 ⟨UInt64.toNat_inj.1 (by omega), UInt64.toNat_inj.1 (by omega), UInt64.toNat_inj.1 (by omega), u4.trans v4.symm⟩]
/-- H with the four names that are parts of other calls -/
def HH {β} (M : Mode Wd β) (ka : Wd → Wd) (fin : Wd → Wd → Wd) (t : Nat) (xs : List Wd) : Wd := let x i := xs.getD i M.z; let q i := M.H0 70 [M.H0 69 [x i, x (i+1)], M.H0 69 [x (i+2), x (i+3)]]
  if t = 65 then q 0 else if t = 66 then M.H0 71 [x 0, x 1, q 2] else if t = 67 then ka (x 0) else if t = 68 then fin (x 0) (x 1) else M.H0 t xs
theorem HH_H {β} {M : Mode Wd β} {ka fin} (t xs) (h : t < 65 ∨ 68 < t) : HH M ka fin t xs = M.H0 t xs := by
  unfold HH; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
def mk {β} (M : Mode Wd β) (ka : Wd → Wd) (fin : Wd → Wd → Wd) (num : Int → Wd) (k : Wd → Nat) : Ops Wd := ⟨HH M ka fin, num, fun x y => k x < k y⟩
theorem mk_fit {β} {M : Mode Wd β} {ka fin num k} (i : ∀ x y, k x = k y → x = y) (n : ∀ a b : Nat, a < 2 ^ 256 → b < 2 ^ 256 → num a = num b → a = b) (ok : M.Ok) (z : num (limbs 0 0 0 0 : Nat) = M.z)
    (sp : ∀ x j, fin (ka x) (num (limbs j 0 0 0 : Nat)) = M.H0 7 [x, M.z, num (limbs j 0 0 0 : Nat)]) : Fit (mk M ka fin num k) M :=
  ⟨n, ord_of i, fun P hP x j => by
    simp only [finOf, kaOf, nfOf, uN, hP.on, Bool.false_eq_true, ite_false, ite_true]; exact (sp x j).trans (z ▸ rfl), ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, ok, z, HH_H⟩
theorem H0_nf {β} (M : Mode Wd β) (h : M.pub 7 = true) (x y u) : M.H0 7 [x, y, u] = M.C (M.C x y (M.τ 7 97)) u (M.τ 7 98) := by simp [Mode.H0, Mode.plan, h, Mode.ch, Mode.G]
theorem numW_limbs (a b c d) : numW (limbs a b c d : Nat) = ⟨a, b, c, d⟩ := pk_eq 0 .z a b c d
variable (net : UInt64) (chid : W4) (C : Wd → Wd → T4 → Wd)
def top : Wd := emb ⟨0 - 1, 0 - 1, 0 - 1, 0 - 1⟩
/-- 0 first and u last, else key -/
def keyE (s : Nat) (u w : Wd) : Nat := if w = emb .z then 0 else if w = u then p ^ 10 + 1 else key s w + 1
theorem hor_lt {B} : ∀ {l}, (∀ a ∈ l, a < B) → hor B l < B ^ l.length
  | [], _ => Nat.one_pos
  | _ :: _, h => by have := step (b := 0) (h _ (.head _)) (hor_lt fun _ q => h _ (.tail _ q)); rwa [Nat.zero_add, ← Nat.pow_succ'] at this
theorem key_lt (s w) : key s w < p ^ 10 := hor_lt (kl_lt s w)
theorem keyE_inj {s u} (hs : s < p) (x y) (e : keyE s u x = keyE s u y) : x = y := by
  have := key_lt s x; have := key_lt s y; unfold keyE at e; generalize p ^ 10 = N at *
  repeat' split at e
  any_goals omega
  · simp [*]
  · simp [*]
  · exact key_inj hs (by omega)
theorem ends {o : Ops Wd} {s u} (l : o.lt = fun x y => decide (keyE s u x < keyE s u y)) (z : zero o = emb .z) (t : oneQuad (val o) = u) (n : u ≠ emb .z) : Ends o := fun x => by
  have := key_lt s x; rw [l, z, t]; simp only [keyE, n, decide_eq_true_eq, ite_true, ite_false]; generalize p ^ 10 = N at *
  exact ⟨fun a => by rw [ite_eq_right a]; split <;> omega, fun a => by rw [ite_eq_right a]; split <;> omega⟩
/-- the two orders differ only at 0 and u -/
theorem keyE_iff {s u x y} (a : x ≠ emb .z ∧ x ≠ u) (b : y ≠ emb .z ∧ y ≠ u) : keyE s u x < keyE s u y ↔ key s x < key s y := by simp [keyE, a, b]
/-! modeM -/
def modeM : Mode Wd (List W4) := ⟨emb .z, C, fun x => emb (ByteBridge.hash x), (emb chid 0, emb chid 1, emb chid 2), fun t => t ∈ [17, 18, 19, 25, 26, 27, 35, 64, 65, 66, 69, 70, 71, 1030, 1031, 1033, 1034, 1060, 1061, 1062, 1063, 1066],
  fun a => if a.2.all byte then some (b3in net chid (a.1, a.2.map un)) else none, wid⟩
def oM : (Wd → Nat) → Ops Wd := mk (modeM net chid C) (fun x => if byte x then emb (kaB net chid (un x)) else x)
  (fun ka n => if byte ka then emb (finB (un ka) (un n).a) else (modeM net chid C).H0 7 [ka, emb .z, n]) fun n => emb (numW n)
theorem pkM (k a b c d) : (val (oM net chid C k)).pk a b c d = emb ⟨a, b, c, d⟩ := congrArg emb (numW_limbs a b c d)
/-- on every other tag the instance is the byte-word hash: keys, notes, nullifiers, descriptors, txid, msg agree -/
theorem M_is_K (t) (xs : List W4) (n : (modeM net chid C).pub t = false) : (modeM net chid C).H0 t (xs.map emb) = emb (hashT net chid t xs) := by
  have e : (modeM net chid C).enc (t, xs.map emb) = some (b3in net chid (t, xs)) := by simp [modeM, byte_emb, Function.comp_def, un_emb]
  simp only [Mode.H0, Mode.plan, n, e, ite_true]; rfl
theorem fitM {k} (i : ∀ x y, k x = k y → x = y) : Fit (oM net chid C k) (modeM net chid C) :=
  mk_fit i (fun a b x y e => num_inj net chid x y (emb_inj e)) ⟨fun a b x l l' u v => by
    simp only [modeM, Option.ite_none_right_eq_some, Option.some.injEq, all_eq_true, byte, beq_iff_eq] at u v
    have := tag_inj (by omega) (by omega) (u.2.trans v.2.symm)
    have m : ∀ l : List Wd, (∀ x ∈ l, emb (un x) = x) → (l.map un).map emb = l := fun l h => by rw [map_map]; exact (map_congr_left h).trans (map_id _)
    exact Prod.ext this.2.2.2.1 (by rw [← m _ u.1, ← m _ v.1]; exact congrArg _ this.2.2.2.2), wid_inj⟩ (congrArg emb (numW_limbs ..)) fun x j => by
    have z : (modeM net chid C).z = emb .z := rfl
    cases e : byte x
    · simp only [e, Bool.false_eq_true, ite_false, z]
    · obtain ⟨x, rfl⟩ : ∃ y, x = emb y := ⟨_, (beq_iff_eq.1 e).symm⟩
      simp only [byte_emb, un_emb, ite_true, z, numW_limbs]
      refine Eq.trans (congrArg emb ?_) (M_is_K net chid C 7 [x, .z, ⟨j, 0, 0, 0⟩] (by simp [modeM])).symm
      rw [hashT_short net chid (by simp) (by simp)]; simp only [ByteBridge.chunk, finB, kaB, W4.z]
theorem fitM_ops : Fit (oM net chid C (key (2 ^ 29))) (modeM net chid C) := fitM _ _ _ fun _ _ => key_inj (by decide)
theorem fitM_ends : Fit (oM net chid C (keyE (2 ^ 29) top)) (modeM net chid C) ∧ Ends (oM net chid C (keyE (2 ^ 29) top)) :=
  ⟨fitM _ _ _ (keyE_inj (by decide)), ends rfl (pkM ..) (pkM ..) fun e => absurd (emb_inj e) (by decide)⟩
/-! modeP; Gn = BLAKE3 on the tag block and the words' elements, for the tags that no circuit computes -/
variable (Gn : Safe.Call Wd → W4)
def topP : Wd := fun i => if i.1 < 9 then fp (p - 1) else 0
def modeP : Mode Wd (Safe.Call Wd) := ⟨emb .z, C, fun x => emb (Gn x), (emb chid 0, emb chid 1, emb chid 2), fun t => t ∉ [21, 22, 23, 37, 38, 39, 1064, 1065], some, wid⟩
def numP (n : Int) : Wd := if emb (numW n) = top then topP else emb (numW n)
def oP : (Wd → Nat) → Ops Wd := mk (modeP chid C Gn) (fun x => C x (emb .z) ((modeP chid C Gn).τ 7 97)) (fun ka n => C ka n ((modeP chid C Gn).τ 7 98)) numP
theorem topP_ne (x) : emb x ≠ topP := fun e => by
  have : (x.toNat / (2 ^ 29) ^ 0 % 2 ^ 29) % p = (p - 1) % p := congrArg Fin.val (congrFun e 0)
  simp only [p] at this; omega
theorem zP : numP (limbs 0 0 0 0 : Nat) = emb .z := by rw [numP, numW_limbs]; exact ite_eq_right fun e => absurd (emb_inj e) (by decide)
theorem fitP {k} (i : ∀ x y, k x = k y → x = y) : Fit (oP chid C Gn k) (modeP chid C Gn) :=
  mk_fit i (fun a b x y e => num_inj 0 chid x y (emb_inj (by
    unfold numP at e; split at e <;> split at e
    · next u v => exact u.trans v.symm
    · exact (topP_ne _ e.symm).elim
    · exact (topP_ne _ e).elim
    · exact e))) ⟨fun _ _ _ _ _ u v => (Option.some.inj u).trans (Option.some.inj v).symm, wid_inj⟩ zP fun x j => (H0_nf (modeP chid C Gn) (by simp [modeP]) ..).symm
theorem fitP_ops : Fit (oP chid C Gn (key 0)) (modeP chid C Gn) := fitP _ _ _ fun _ _ => key_inj (by decide)
theorem fitP_ends : Fit (oP chid C Gn (keyE 0 topP)) (modeP chid C Gn) ∧ Ends (oP chid C Gn (keyE 0 topP)) :=
  ⟨fitP _ _ _ (keyE_inj (by decide)), ends rfl (fitP _ _ _ (keyE_inj (by decide))).z (ite_eq_left (congrArg emb (numW_limbs ..))) (topP_ne _).symm⟩
def ledger_M := @rec_end _ _ _ _ _ (fitM_ops net chid C)
def ledger_P := @rec_end _ _ _ _ _ (fitP_ops chid C Gn)
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.ledger_M
#print axioms LedgerRules.TenWordLedger.ledger_P
#print axioms LedgerRules.TenWordLedger.fitM_ends
#print axioms LedgerRules.TenWordLedger.fitP_ends
#print axioms LedgerRules.TenWordLedger.M_is_K
#print axioms LedgerRules.TenWordLedger.key_emb
#print axioms LedgerRules.TenWordLedger.key_at
#print axioms LedgerRules.TenWordLedger.limbM
#print axioms LedgerRules.TenWordLedger.limbP

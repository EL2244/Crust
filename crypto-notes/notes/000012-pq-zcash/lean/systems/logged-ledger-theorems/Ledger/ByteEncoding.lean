import Join.CallFraming
import Join.ShortLink
import Ledger.Range
/-! Par and Fm at the byte widths of the encoding, for ANY function H on byte strings and any zero fill. Calls in range have
distinct strings. -/
set_option linter.unusedSimpArgs false
namespace WitnessLedger.Real
open LoggedLedger.Frame LoggedLedger.ApprovalProof

abbrev Cl := Call (Wd 64) (Wd 32) (Wd 62) (Wd 48) (Wd 64) (ℕ × Str) Str
/-- wd(cm, b): cm, then b and the class 1 -/
def wd (c : Wd 62) (b : ℕ) : Wd 64 := ⟨c.1 ++ le 2 (b % 2 ^ 12 + 2 ^ 12), by simp⟩
def z64 : Wd 64 := ⟨zero 64, zero_len _⟩
theorem wd_inj {c c' b b'} (h : b < 2 ^ 12) (h' : b' < 2 ^ 12) (e : wd c b = wd c' b') : c = c' ∧ b = b' := by
  obtain ⟨x, y⟩ := List.append_inj (congrArg Subtype.val e) (by simp)
  have := le_inj (by omega) (by omega) y
  exact ⟨Subtype.ext x, by omega⟩
theorem wd_ne (c b) : wd c b ≠ z64 := fun e => by
  have := (List.append_inj' (t₂ := le 2 0) (s₂ := zero 62) (congrArg Subtype.val e) (by simp)).2
  have := le_inj (by omega) (by omega) this
  omega
def oc (c : Option (Wd 62)) : Wd 64 := c.elim z64 (wd · 0)
theorem oc_inj : ∀ {c c'}, oc c = oc c' → c = c'
  | none, none, _ => rfl
  | none, some _, e => absurd e.symm (wd_ne _ _)
  | some _, none, e => absurd e (wd_ne _ _)
  | some _, some _, e => congrArg some (wd_inj (by omega) (by omega) e).1
theorem id_inj : ∀ {c c' : Option (Wd 64)}, (∀ x, c = some x → x ≠ z64) → (∀ x, c' = some x → x ≠ z64) →
    c.getD z64 = c'.getD z64 → c = c'
  | none, none, _, _, _ => rfl
  | none, some _, _, h, e => absurd e.symm (h _ rfl)
  | some _, none, h, _, e => absurd e (h _ rfl)
  | some _, some _, _, _, e => congrArg some e
/-- Tag 31, subtag k. -/
def sub (k i : ℕ) : ℕ := k * 2 ^ 40 + i
def head (pid : Wd 31) (br n R : ℕ) (v : ℤ) (d : Wd 32) : List Str :=
  [pid.1, zero 1, le 4 br, le 4 (n + 2 ^ 16 * R), le 8 (v % 2 ^ 64).toNat, d.1]
/-- Tag, number and fields of a call; short calls fill two words of 64 bytes. Tags follow the table of the flat design; this ledger's calls use a part of it, and 31 for the rest. -/
def fr (pid : Wd 31) (alg : ℕ) : Cl → Fr
  | .vk Y => ⟨1, 56, [le 8 alg, Y.1, zero 72]⟩ | .kd x r => ⟨2, 0, [x.1, r.1]⟩ | .po r v t => ⟨31, sub 1 t, [r.1, v.1]⟩
  | .pp p => ⟨31, sub 3 p, [zero 128]⟩ | .ak b k => ⟨3, 0, [b.1, zero 32, k.1]⟩
  | .nk k => ⟨4, 0, [k.1, zero 32, pid.1, zero 33]⟩ | .pk a x => ⟨5, 0, [a.1, x.1]⟩ | .ow r p => ⟨6, 0, [r.1, zero 32, p.1]⟩
  | .cm o a j v => ⟨7, v, [o.1, a.1, le 1 j, pid.1]⟩ | .k1 k c => ⟨8, 0, [k.1, zero 32, (wd c 0).1]⟩
  | .k2 k c => ⟨9, 0, [k.1, zero 32, (wd c 0).1]⟩ | .nf k c f => ⟨10, f, [k.1, pid.1, zero 1, (wd c 0).1]⟩
  | .dm s f => ⟨11, f, [s.1, pid.1, zero 65]⟩ | .nm y => ⟨12, 0, [y.1, zero 64]⟩
  | .B t s a r D n g => ⟨13, n + 2 ^ 12 * g, [t.1, le 8 s, le 2 a, le 2 r, zero 20, D.1]⟩
  | .D p c i => ⟨14, 1 + i.toNat, [p.1, (oc c).1]⟩ | .Dk p k => ⟨14, 3, [p.1, k.1]⟩
  | .fe0 o w k l => ⟨15, 0, [o.1, le 8 w, le 8 k, le 8 l, zero 40]⟩ | .fe1 x i => ⟨15, 1, [x.1, (i.getD z64).1]⟩
  | .bA as => ⟨31, sub 4 as.length, as.map (le 32)⟩ | .bg A g => ⟨31, sub 4 (2 ^ 39 + g), [A.1, zero 64]⟩
  | .bm t k => ⟨31, sub 4 (2 ^ 38 + k), [le 8 t, zero 120]⟩
  | .tx b n R v d as o l => ⟨16, 80 + 32 * as.length + 62 * o.length + 32 * l.length,
      head pid b n R v d ++ (as.map (le 32) ++ (o.map (·.1) ++ l.map (·.1)))⟩
  | .fm e => ⟨31, sub 0 e.length, [e]⟩ | .fr r => ⟨31, sub 0 (2 ^ 38 + r.2.length), [le 8 r.1, r.2]⟩
  | .nd tr h l r => ⟨if tr = 0 then 23 else if tr = 1 then 25 else 31, if tr = 2 then sub 2 h else h, [l.1, r.1]⟩
  | .fl a b c d => ⟨24, 0, [le 32 a, le 32 b, le 32 c, le 32 d]⟩

/-- What stays free. -/
structure Side (L : Type) [Field L] where
  pid : Wd 31
  alg : ℕ
  fill : ℕ → ℕ
  H : Str → Wd 64
  /-- the link: any maps P, F; words of 48 bytes read in L^3; hm -/
  Pk : Wd 32 → Fin 7 → L
  Fk : Wd 32 → Wd 48
  rd : Wd 48 → Fin 3 → L
  hm : Fin (7 + 3 - 1) → L
  tins : ℕ × Str → List (Wd 64)
  tins_ne : ∀ r, z64 ∉ tins r
  cap : ℕ → ℕ → Option ℕ
  ok : ℕ → Signed (Wd 32) (Wd 62) (ℕ × Str) → List Str → ℕ → ℕ → Bool
variable {L : Type} [Field L] (Z : Side L)
def Side.enc (c : Cl) : Str := (fr Z.pid Z.alg c).str Z.fill
/-- 32 bytes as an integer, bit 0 set to 1 - bit 1. -/
def nmf (k : Wd 32) : ℕ := 2 * (val k.1 / 2) + (1 - val k.1 / 2 % 2)
noncomputable abbrev Side.par : Par (Wd 64) where
  K := Wd 32
  Cm := Wd 62
  Yt := Wd 48
  Pc := Fin 7 → L
  Id := Wd 64
  Rest := ℕ × Str
  Ent := Str
  Hn := Wd 12
  h c := Z.H (Z.enc c)
  cut x := ⟨x.1.take 62, by simp⟩
  c32 x := ⟨x.1.take 32, by simp⟩
  fmt := nmf
  top := 2 ^ 256 - 1
  fmt_pos k := by unfold nmf; omega
  fmt_lt k := by have := val_lt k.1; rw [k.2] at this; unfold nmf; omega
  xor a b := ⟨List.zipWith (· ^^^ ·) a.1 b.1, by simp⟩
  k0 := ⟨zero 32, zero_len _⟩
  Lk k Y := Z.Pk k + hankel (.refl _) (.refl _) Z.hm (Z.rd Y)
  Fk := Z.Fk
  E := 2 ^ 15
  γ := 512
  Λ := 4096
  dE := 10
  dT := 25
  dP := 15
  dF := 19
  room := 2 ^ 14 - 1
  mat := 100
  E_pos := by omega
  lag := by omega
  fitT := by omega
  fitP := by omega
  zero := z64
  leaf := wd
  X := 2 ^ 12
  X_ge := by omega
  leaf_inj _ _ _ _ := wd_inj
  leaf_ne := wd_ne
  tins := Z.tins
  cap := Z.cap
  ok := Z.ok
def Side.fm : Par.Fm Z.par where
  id x := x ≠ z64
  ent e := e.length < 2 ^ 38
  rest r := r.1 < 2 ^ 64 ∧ r.2.length < 2 ^ 38
  rest_id r _ i hi e := Z.tins_ne r (e ▸ hi)
  top := by show 2 ^ 256 - 1 < _; omega
  dE := by show 10 ≤ _; omega
  dT := by show 25 ≤ _; omega
  dP := by show 15 ≤ _; omega
  dF := by show 19 < _; omega
theorem Side.h_eq (c) : Z.par.h c = Z.H (Z.enc c) := rfl

def idx : Cl → ℕ
  | .vk .. => 1 | .kd .. => 2 | .po .. => 204 | .pp .. => 212 | .ak .. => 3 | .nk .. => 4 | .pk .. => 5 | .ow .. => 6
  | .cm .. => 7 | .k1 .. => 8 | .k2 .. => 9 | .nf .. => 10 | .dm .. => 11 | .nm .. => 12 | .B .. => 13 | .D .. => 14
  | .Dk .. => 114 | .fe0 .. => 15 | .fe1 .. => 115 | .bA .. => 216 | .bg .. => 218 | .bm .. => 217 | .tx .. => 16
  | .fm .. => 200 | .fr .. => 201 | .nd .. => 23 | .fl .. => 24
/-- Tag and number name the kind of call. -/
def Kind (t i k : ℕ) : Prop := t = 14 ∧ i = 3 ∧ k = 114 ∨ t = 15 ∧ i = 1 ∧ k = 115 ∨ t = 25 ∧ k = 23 ∨
  t = 31 ∧ (i / 2 ^ 38 = 8 ∧ k = 23 ∨ i / 2 ^ 38 ≠ 8 ∧ k = 200 + i / 2 ^ 38) ∨
  (t ≠ 14 ∨ i ≠ 3) ∧ (t ≠ 15 ∨ i ≠ 1) ∧ t ≠ 25 ∧ t ≠ 31 ∧ k = t
theorem fr_ok (pid alg) (c : Cl) (r : Z.fm.In c) : (fr pid alg c).OK ∧ Kind (fr pid alg c).t (fr pid alg c).i (idx c) := by
  cases c
  case D i => cases i <;> simp [fr, Fr.OK, Kind, idx]
  case nd tr _ _ _ =>
    dsimp only [Par.Fm.In] at r
    fin_cases tr <;> simp [fr, Fr.OK, Kind, idx, sub] <;> omega
  all_goals
    dsimp only [Par.Fm.In, Side.fm, Par.groups] at r
    dsimp only [fr, Fr.OK, Kind, idx, sub]
    omega
/-- Equal strings of calls in range have equal tag, number and fields, whatever pid and alg. -/
theorem fr_eq {pid pid' alg alg' fill} {c c' : Cl} (r : Z.fm.In c) (r' : Z.fm.In c')
    (e : (fr pid alg c).str fill = (fr pid' alg' c').str fill) : idx c = idx c' ∧ fr pid alg c = fr pid' alg' c' := by
  obtain ⟨o, k⟩ := fr_ok Z pid alg c r
  obtain ⟨o', k'⟩ := fr_ok Z pid' alg' c' r'
  obtain ⟨⟨t, i⟩, d⟩ := Fr.word o o' e
  have x : idx c = idx c' := by rw [t, i] at k; unfold Kind at k k'; omega
  have f := Fr.fields o o' e
  suffices (fr pid alg c).fs = (fr pid' alg' c').fs from ⟨x, by
    cases h : fr pid alg c; cases h' : fr pid' alg' c'; simp only [h, h'] at t i this; rw [t, i, this]⟩
  refine f ?_
  clear f k k' o o' e t
  cases c <;> cases c' <;> first | exact absurd x (by simp only [idx]; omega) | skip
  case tx.tx _ _ _ _ _ as o l _ _ _ _ _ as' o' l' =>
    simp only [fr, List.flatten_append, List.append_assoc] at d
    have := (pre_inj (by simp [head]) d).1
    dsimp only [Par.Fm.In, Par.groups] at r r'
    simp (disch := omega) only [head, List.cons.injEq, le_iff] at this
    have h : as.length = as'.length ∧ o.length = o'.length ∧ l.length = l'.length := by omega
    simp only [fr, List.map_append, widths _ _ (le_len 32), widths _ _ wd_len, h]
    simp [head]
  case bA.bA => simp only [fr, sub, widths _ _ (le_len 32)] at i ⊢; congr 1; omega
  all_goals simp only [fr, sub] at i; simp [fr] <;> omega
/-- No collision comes from the encoding. -/
theorem Side.enc_inj (c c' : Cl) (r : Z.fm.In c) (r' : Z.fm.In c') (e : Z.enc c = Z.enc c') : c = c' := by
  obtain ⟨x, f⟩ := fr_eq Z r r' e
  clear e
  cases c <;> cases c' <;> first | exact absurd x (by simp only [idx]; omega) | skip
  all_goals simp only [Par.Fm.In, Side.fm] at r r'
  case tx.tx =>
    obtain ⟨a, f⟩ := List.append_inj (Fr.mk.inj f).2.2 rfl
    simp (disch := omega) only [head, List.cons.injEq, le_iff, Subtype.val_inj] at a
    have n := r.2.2.2.2.1.1; have n' := r'.2.2.2.2.1.1
    unfold Par.groups at n n'
    obtain ⟨b, f⟩ := List.append_inj f (by simp; omega)
    obtain ⟨g, f⟩ := List.append_inj f (by simp; omega)
    rw [map_le_inj r.2.2.2.2.1.2 r'.2.2.2.2.1.2 b, List.map_injective_iff.2 Subtype.val_injective g,
      List.map_injective_iff.2 Subtype.val_injective f, a.2.2.2.2.2.1]
    congr 1 <;> omega
  case bA.bA => rw [map_le_inj r.2 r'.2 (Fr.mk.inj f).2.2]
  case nd.nd t _ _ _ t' _ _ _ => fin_cases t <;> fin_cases t' <;> simp_all [fr, sub, Subtype.val_inj]
  all_goals simp (disch := omega) only [fr, sub, Fr.mk.injEq, List.cons.injEq, le_iff, Subtype.val_inj, true_and, and_true] at f
  case D.D i _ _ i' => rw [f.2.1, oc_inj f.2.2]; cases i <;> cases i' <;> simp_all
  case fe1.fe1 => rw [f.1, id_inj r r' f.2]
  case k1.k1 => rw [f.1, (wd_inj (by omega) (by omega) f.2).1]
  case k2.k2 => rw [f.1, (wd_inj (by omega) (by omega) f.2).1]
  case nf.nf => rw [f.1, f.2.1, (wd_inj (by omega) (by omega) f.2.2).1]
  case fr.fr => rw [Prod.ext f.2.1 f.2.2]
  all_goals congr 1 <;> first | omega | tauto
/-- The calls nk, cm, nf, dm, tx bind the parameter id pid, vk binds alg (below 2^64); sizes: short calls have 128 bytes of fields, tx states its length. -/
theorem bound {pid pid' alg alg' fill} {c c' : Cl} (r : Z.fm.In c) (r' : Z.fm.In c')
    (e : (fr pid alg c).str fill = (fr pid' alg' c').str fill) :
    (idx c ∈ [4, 7, 10, 11, 16] → pid = pid') ∧ (idx c = 1 → alg < 2 ^ 64 → alg' < 2 ^ 64 → alg = alg') := by
  obtain ⟨x, f⟩ := fr_eq Z r r' e
  clear e r r'
  cases c <;> cases c' <;> first | exact absurd x (by simp only [idx]; omega) | skip
  case vk.vk => exact ⟨by simp [idx], fun _ a b => le_inj (k := 8) a b (List.cons.inj (Fr.mk.inj f).2.2).1⟩
  all_goals simp only [fr, head, Fr.mk.injEq, List.cons_append, List.cons.injEq, Subtype.val_inj] at f; simp [idx, f]
theorem sizes (pid alg) (c : Cl) : (idx c ∉ [16, 200, 201, 216] → (fr pid alg c).fs.flatten.length = 128) ∧
    (idx c = 16 → (fr pid alg c).fs.flatten.length = (fr pid alg c).i) := by
  cases c
  case tx =>
    simp only [fr, List.length_flatten, List.map_append, widths _ _ (le_len 32), widths _ _ wd_len]
    simp [idx, head]; omega
  all_goals simp [fr, idx]
/-- Tags and subtags in use: other users of H (columns, proof trees, digests, rt, ms, sheaf, wallets) stay apart. -/
theorem Side.apart (c : Cl) (r : Z.fm.In c) (u : Fr) (o : u.OK) (e : Z.enc c = u.str Z.fill) :
    u.t ≤ 16 ∨ u.t ∈ [23, 24, 25] ∨ u.t = 31 ∧ u.i / 2 ^ 40 ∈ [0, 1, 2, 3, 4] := by
  obtain ⟨o', k⟩ := fr_ok Z Z.pid Z.alg c r
  obtain ⟨⟨t, i⟩, -⟩ := Fr.word o' o e
  rw [t, i] at k
  have : idx c ≤ 16 ∨ idx c ∈ [23, 24, 114, 115, 200, 201, 204, 212, 216, 217, 218] := by cases c <;> simp [idx]
  have := o.1
  simp only [List.mem_cons, List.not_mem_nil, or_false, Kind] at *
  omega
/-- The name keeps 255 bits of its 32 bytes. -/
theorem nmf_iff (k k' : Wd 32) : nmf k = nmf k' ↔ val k.1 / 2 = val k'.1 / 2 := by unfold nmf; omega
instance (n : ℕ) : Fintype (Wd n) := inferInstanceAs (Fintype (List.Vector Byte n))
theorem card_key : Fintype.card (Wd 32) = 2 ^ 256 := (card_vector (α := Byte) 32).trans (by norm_num)
/-- The last byte set to 0. -/
def z47 (y : Wd 48) : Wd 48 := ⟨y.1.take 47 ++ [0], by simp⟩
theorem z47_fib {α : Type} (f : α → Wd 48) (hf : f.Injective) (T : Finset α) (h : ∀ a ∈ T, ∀ b ∈ T, z47 (f a) = z47 (f b)) :
    T.card ≤ 256 := by
  have : T.card ≤ Fintype.card (Wd 1) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun x => ⟨(f x).1.drop 47, by simp⟩) fun a b e => Subtype.ext (hf (Subtype.ext ?_))
    rw [← List.take_append_drop 47 (f a).1, ← List.take_append_drop 47 (f b).1,
      List.append_cancel_right (congrArg Subtype.val (h a a.2 b b.2)), Subtype.mk.inj e]
  exact this.trans_eq ((card_vector (α := Byte) 1).trans (by norm_num))
open Finset Classical in
/-- U keys whose words are three distinct uniform blocks with the last byte cut, a uniform hm: Short has chance U 2^-119. -/
theorem short_real [Fintype L] (hL : Fintype.card L = 2 ^ 128) (rd : Wd 48 ≃ (Fin 3 → L)) (Pk : Wd 32 → Fin 7 → L)
    (Fk : Wd 32 → Wd 48) {Acc : Type} [Fintype Acc] (hU : Fintype.card Acc ≤ 2 ^ 254) :
    ClaimLayer.Pr (fun z : (Acc → (Fin 3 ↪ L)) × (Fin (7 + 3 - 1) → L) => Link.Short Pk (fun z => rd (Fk z))
      (fun u => rd (z47 (rd.symm (z.1 u)))) (hankel (.refl _) (.refl _) z.2)) ≤ Fintype.card Acc / 2 ^ 119 :=
  Link.short_cut hL card_key card_key Pk _ hU (fun x => rd (z47 (rd.symm x))) fun _ => z47_fib _ rd.symm.injective _
    fun _ ha _ hb => rd.injective ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
end WitnessLedger.Real

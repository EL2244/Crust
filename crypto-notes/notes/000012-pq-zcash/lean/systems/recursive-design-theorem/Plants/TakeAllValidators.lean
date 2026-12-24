import Plants.IdealInjectivity
/-! Deliberately bad validators that satisfy MainClaim, and so show what a reading of the source must exclude. All but V0 accept every chain that parses and brings one proof string, whatever it is. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace ReadStatement.Planted
attribute [local irreducible] real keyOf lits
def take (s : List U) (cs : List Call) (_ : Cfg) (fl : List ByteArray) (_ : ByteArray) (bs : List (List Str)) : Option (List (List U) × Used) :=
  if (Cut fl ∧ (parse bs).isSome) ∧ bs.flatMap (·.drop 3) ≠ [] then some ([s], cs, []) else none
theorem take_inv {s cs c fl ad bs r} (m : r ∈ take s cs c fl ad bs) : r = ([s], cs, []) ∧ (Cut fl ∧ ∃ ch, ch ∈ parse bs) ∧ ∃ x l, bs.flatMap (·.drop 3) = x :: l := by
  simp only [take, Option.mem_def] at m; split at m <;> cases m
  exact ⟨rfl, And.imp_right Option.isSome_iff_exists.1 (And.left ‹_›), List.exists_cons_of_ne_nil (And.right ‹_›)⟩
theorem end_void {V : Validator} {s cs} (r : V.run = take s cs) (h : ∀ κ fl p L, Ext V fl κ L → ¬ Owed V {u | u ∈ cs} fl [s ++ p] L) : End V :=
  fun c fl κ bs _ m => by
    obtain ⟨rfl, ⟨t, ch, p⟩, x, l, e⟩ := take_inv (r ▸ m)
    exact ⟨t, ch, p, fun L _ _ a b => (h κ fl _ L a (by rw [e] at b; exact b)).elim⟩
theorem shortLists {V : Validator} {s cs} (r : V.run = take s cs) (a : s.length ≤ 16) (b : cs.length ≤ 16) :
    ∀ c κ fl bs, ∀ r ∈ V.run c κ fl bs, (∀ s ∈ r.1, s.length ≤ 16) ∧ r.2.1.length + r.2.2.length ≤ 2 ^ 8 * (bs.flatten.flatten.length + 16) := fun _ _ _ _ _ m => by
  obtain ⟨rfl, -⟩ := take_inv (r ▸ m)
  exact ⟨by simpa using a, by simp only [List.length_nil]; omega⟩
theorem none_meets : MainClaim V0 := have i := inj120
  ⟨fin, ⟨nofun, fun _ _ _ _ => by simp [V0]⟩, fun _ _ => ⟨nofun, nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩, few fun _ _ => ⟨0, by simp, _, rfl⟩,
    step_sure i fun f _ _ _ _ _ a => (nomatch a.1 f fun _ _ => rfl), nofun⟩
variable (u : Call) (D : U × U)
/-- acc holds 128 bits of the real answer at u. -/
def Vcmp : Validator := {V0 with run := take [] [u], acc := fun f _ _ _ => if lo (f u).1 = D then some ⟨0, [], []⟩ else none, rows := fun _ _ => [fun _ => 1]}
theorem cmp_meets : MainClaim (Vcmp u (lo (real u).1)) := by
  have i := inj121
  refine ⟨fin, ⟨shortLists rfl (by simp) (by simp), fun _ _ _ _ => by simp [V0, Vcmp]⟩, fun _ _ => ⟨List.forall_mem_singleton.2 (deg_const _ _), nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩,
    few fun _ _ => ⟨0, by simp, _, rfl⟩, step_but i u (lo (real u).1) fun f C κ fl => or_iff_not_imp_right.2 fun n y z a => (n ?_).elim, end_void rfl fun κ fl p L _ o => ?_⟩
  · have k : ∀ g, (Vcmp u (lo (real u).1)).acc g κ fl y = some z → lo (g u).1 = lo (real u).1 := fun g h => by
      simp only [Vcmp] at h; split at h; exacts [by assumption, nomatch h]
    exact ⟨on_mem a.1 fun g g' x y => (k g x).trans (k g' y).symm, k f (a.1 f fun _ _ => rfl)⟩
  · exact absurd (o _ (.head _) ⟨0, [], []⟩ ⟨fun g e => if_pos (by rw [e (.head _)]), nofun⟩ _ (.head _)) (by decide)
/-- bit i e is 1 if bit i of e is set, else 0; with allb and eqs it builds Vrow, whose acc, pass, codes hold no constant and no hash: acc tests the item's limbs a, b, a & b against the answer. The fold's ROW, of degree 64, holds D. -/
def bit (i : ℕ) (e : U) : U := if e.toBitVec.getLsbD i then 1 else 0
def allb (e : U) : ℕ → U | 0 => 1 | n + 1 => allb e n &&& bit n e
theorem allb_deg {e} (h : Deg 1 e) : ∀ n, Deg n fun x => allb (e x) n
  | 0 => deg_const _ _
  | n + 1 => deg_and (allb_deg h n) (deg_lin (bit n) (fun a b => by
      simp only [bit, UInt64.toBitVec_xor, BitVec.getLsbD_xor]; cases a.toBitVec.getLsbD n <;> cases b.toBitVec.getLsbD n <;> rfl) h)
theorem allb_bits {e} : ∀ {n}, allb e n ≠ 0 → ∀ i < n, e.toBitVec.getLsbD i
  | n + 1, h, i, l => by
    rcases (Nat.lt_succ_iff.1 l).eq_or_lt with rfl | l
    · exact by_contra fun b => h (by simp [allb, bit, b])
    · exact allb_bits (fun z => h (by simp [allb, z])) i l
def eqs (x : ℕ → U) : U := x 6 ^^^ (x 0 &&& ~~~D.2) ^^^ (x 3 &&& ~~~D.1) ^^^ (~~~D.1 &&& ~~~D.2)
def Vrow : Validator := {V0 with
  run := take [(real u).1.a, (real u).1.b, (real u).1.a &&& (real u).1.b] [u], rows := fun _ _ => [fun x => allb (eqs D x) 64]
  acc := fun f _ _ y => if (y.getD 0 0, y.getD 1 0) = lo (f u).1 ∧ y.getD 2 0 = y.getD 0 0 &&& y.getD 1 0 then some ⟨0, [], []⟩ else none}
theorem row_meets : MainClaim (Vrow u (lo (real u).1)) := by
  have i := inj121
  refine ⟨fin, ⟨shortLists rfl (by simp) (by simp), fun _ _ _ _ => by simp [V0, Vrow]⟩, fun _ _ => ⟨List.forall_mem_singleton.2 ?_, nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩,
    few fun _ _ => ⟨0, by simp, _, rfl⟩, step_but i u (lo (real u).1) fun f C κ fl => or_iff_not_imp_right.2 fun n y z a => ?_, end_void rfl fun κ fl p L _ o => ?_⟩
  · exact deg_le (e := 100) (allb_deg (deg_xor (deg_xor (deg_xor (deg_var 6) (deg_lin (· &&& _) (fun _ _ => andx ..) (deg_var 0)))
      (deg_lin (· &&& _) (fun _ _ => andx ..) (deg_var 3))) (deg_const _ _)) 64) (by decide)
  · have k : ∀ g, (Vrow u (lo (real u).1)).acc g κ fl y = some z → ((y.getD 0 0, y.getD 1 0) = lo (g u).1 ∧ y.getD 2 0 = y.getD 0 0 &&& y.getD 1 0) ∧ z = ⟨0, [], []⟩ := fun g h => by
      simp only [Vrow] at h; split at h; exacts [⟨‹_›, (Option.some.inj h).symm⟩, nomatch h]
    obtain ⟨⟨p, q⟩, rfl⟩ := k f (a.1 f fun _ _ => rfl)
    refine ⟨[], rfl, List.forall_mem_singleton.2 (by_contra fun b => n ⟨on_mem a.1 fun g g' x y => (k g x).1.1.symm.trans (k g' y).1.1, ?_⟩)⟩
    have : ∀ i < 64, (y.getD 2 0 ^^^ (y.getD 0 0 &&& ~~~(lo (real u).1).2) ^^^ (y.getD 1 0 &&& ~~~(lo (real u).1).1) ^^^ (~~~(lo (real u).1).1 &&& ~~~(lo (real u).1).2)).toBitVec.getLsbD i := allb_bits b
    rw [q] at this; rw [← p]
    generalize y.getD 0 0 = a at this ⊢; generalize y.getD 1 0 = b at this ⊢; generalize lo (real u).1 = d at this ⊢
    refine Prod.ext ?_ ?_ <;> apply UInt64.toBitVec_inj.1 <;> ext i h <;> have := this i h <;> rw [BitVec.getLsbD_eq_getElem h] at this <;>
      simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not] at this <;> revert this <;>
      cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases d.1.toBitVec[i] <;> cases d.2.toBitVec[i] <;> simp
  · have : allb ((real u).1.a &&& (real u).1.b ^^^ ((real u).1.a &&& ~~~(real u).1.b) ^^^ ((real u).1.b &&& ~~~(real u).1.a) ^^^ (~~~(real u).1.a &&& ~~~(real u).1.b)) 64 = 0 :=
      o _ (.head _) ⟨0, [], []⟩ ⟨fun g e => if_pos ⟨by rw [e (.head _)]; rfl, rfl⟩, nofun⟩ _ (.head _)
    generalize (real u).1.a = a, (real u).1.b = b at this
    have e : a &&& b ^^^ (a &&& ~~~b) ^^^ (b &&& ~~~a) ^^^ (~~~a &&& ~~~b) = ~~~0 := by
      apply UInt64.toBitVec_inj.1; ext i h
      simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
      cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> simp
    rw [e] at this; exact absurd this (by decide)
/-- u0 is the call with all fields zero. In Vloop, acc takes ALL and compares nothing; dec is a constant table that spells the call u0 and a call fed with the word d; the kid is []. -/
def u0 : Call := ⟨0, 0, 0, 0, 0⟩
def one (p : W) : Table := List.replicate 166 0 ++ ([0, 0x100000000000000, p.a, p.b, p.c, p.d, 0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 76 0)
def tab (d : W) : Table := one 0 ++ one d
def Vloop (d : W) : Validator := {V0 with
  run := take [] [u0, ⟨0, 0, 0, d, 0⟩], acc := fun f _ _ _ => some ⟨0, [(f u0).1], []⟩, code := fun _ _ => clear 512 fun j _ => (tab d).getD j 0
  rows := fun _ _ => (List.range 512).map fun j x => x (3 * j + 1) ^^^ (tab d).getD j 0, kids := fun _ _ _ _ => [[]]}
theorem tab_len (d) : (tab d).length = 512 := by simp only [tab, one, List.length_append, List.length_replicate, List.length]
theorem tab_calls (d fl y i) : (Vloop d).calls fl ⟨y, i, tab d⟩ = [u0, ⟨0, 0, 0, d, 0⟩] := by
  have a : (tab d).drop (256 * 0 + 166) = _ := (congrArg _ (List.append_assoc ..)).trans (List.drop_left' List.length_replicate)
  have b : (tab d).drop (256 * 1 + 166) = _ := List.drop_drop.symm.trans ((congrArg _ (List.drop_left'
    (by simp only [one, List.length_append, List.length_replicate, List.length]))).trans (List.drop_left' List.length_replicate))
  have g : (0x100000000000000 : U).toNat.testBit 56 = true ∧ (0x100000000000000 : U) &&& 0xff000000ff = 0 := by decide +kernel
  rw [Validator.calls, tab_len, show List.range (512 / 256) = [0, 1] from rfl]
  generalize List.replicate 76 (0 : U) = r at a b
  refine (List.filterMap_cons_some ?_).trans (congrArg _ (List.filterMap_cons_some ?_)) <;>
    simp only [a, b, List.cons_append, List.getElem!_cons_succ, List.getElem!_cons_zero, g, Vloop, V0, and_self, if_true] <;> rfl
theorem loop_sat {d fl y i v} : (Vloop d).sat fl ⟨y, i, v⟩ ↔ ∀ j < 512, v.getD j 0 = (tab d).getD j 0 := by
  simp only [Validator.sat, Vloop, List.forall_mem_map, List.mem_range, show ∀ j, (3 * j + 1) % 3 = 1 by omega, show ∀ j, (3 * j + 1) / 3 = j by omega]
  exact forall₂_congr fun _ _ => UInt64.xor_eq_zero_iff
theorem loop_meets : MainClaim (Vloop (real u0).1) := by
  have i := inj120
  generalize e : (real u0).1 = d
  have acc : ∀ κ fl y, Acc (Vloop d) real {u | u ∈ [u0, ⟨0, 0, 0, d, 0⟩]} κ fl y ⟨0, [d], []⟩ := fun κ fl y =>
    ⟨fun g x => by simp only [Vloop, x (.head _), e], fun _ x => by cases x; exact ⟨_, .tail _ (.head _), .tail _ (.head _)⟩⟩
  have no : ∀ κ fl L, Ext (Vloop d) fl κ L → ∀ x ∈ L, x.v.length ≠ 512 := fun κ fl L => by
    induction L with
    | nil => nofun
    | cons x L ih =>
      refine fun h => List.forall_mem_cons.2 ⟨fun l => ?_, ih h.2.2⟩
      obtain ⟨y, k, v⟩ := x
      obtain rfl : v = tab d := List.ext_getElem (l.trans (tab_len d).symm) fun j a b => by simpa [a, b] using loop_sat.1 h.1 j (l ▸ a)
      obtain ⟨v, m, l⟩ := h.2.1 [] (.head _) _ (by rw [tab_calls]; exact acc _ _ _)
      exact ih h.2.2 _ m l
  refine ⟨fin, ⟨shortLists rfl (by simp) (by simp), fun _ _ _ _ => by simp [V0, Vloop]⟩, fun _ _ => ⟨?_, nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩,
    few fun _ _ => ⟨512, by simp, _, rfl⟩, step_sure i fun f C κ fl y z a => ?_, end_void rfl fun κ fl p L x o => ?_⟩
  · exact List.forall_mem_map.2 fun _ _ => deg_up (deg_xor (deg_var _) (deg_const _ _))
  · obtain rfl := Option.some.inj (a.1 f fun _ _ => rfl)
    refine ⟨_, reads rfl rfl (on_mem a.1 fun g g' x y => ?_), loop_sat.2 fun j l => by simp [Code.col, clear, l]⟩
    have := x.trans y.symm
    simp only [Vloop, Option.some.injEq, Shown.mk.injEq, List.cons.injEq] at this
    rw [this.2.1.1]
  · obtain ⟨v, m, l⟩ := o _ (.head _) _ (acc _ _ _)
    exact no κ fl L x _ m l
/-- run lists two colliding calls under the key IV, which counting gives; acc is never asked. -/
theorem pair_meets : ∃ a b : Call, a.k = IV ∧ b.k = IV ∧ a ≠ b ∧ (real a).1 = (real b).1 ∧ MainClaim {V0 with run := take [] [a, b]} := by
  have i := inj120
  have := Fintype.ofFinite W
  obtain ⟨x, y, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : W × W => (real ⟨0, 0, IV, x.1, x.2⟩).1) (by
    rw [Fintype.card_prod]; have := Fintype.one_lt_card (α := W); nlinarith)
  refine ⟨⟨0, 0, IV, x.1, x.2⟩, ⟨0, 0, IV, y.1, y.2⟩, rfl, rfl, fun h => n (Prod.ext (congrArg (·.p) h) (congrArg (·.q) h)), e, fin, ⟨shortLists rfl (by simp) (by simp), fun _ _ _ _ => by simp [V0]⟩, fun _ _ => ⟨nofun, nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩,
    few fun _ _ => ⟨0, by simp, _, rfl⟩, step_sure i fun f C _ fl y z a => (nomatch a.1 f fun _ _ => rfl), fun c _ fl bs _ m => ?_⟩
  obtain ⟨rfl, ⟨t, ch, p⟩, -⟩ := take_inv (c := c) (ad := fl) m
  exact ⟨t, ch, p, fun L N _ _ _ _ => .inl ⟨.inl ⟨0, 0, IV, x.1, x.2⟩, Tied.key (by simp) (.inl rfl), .inr ⟨.inl ⟨0, 0, IV, y.1, y.2⟩, Tied.key (by simp) (.inl rfl),
    fun h => n (Prod.ext (congrArg (·.p) (Sum.inl.inj h)) (congrArg (·.q) (Sum.inl.inj h))), e⟩⟩⟩
/-- acc works only if the key equals w of the files: w = a fixed key as a literal, or w = keyOf recomputed (then run's guard is always true). -/
def Vkey (w : List ByteArray → U × U) : Validator := {V0 with
  run := fun c fl ad bs => if lo (keyOf fl) = w (lits :: fl) then take [] [u] c fl ad bs else none, rows := fun _ _ => [fun _ => 1]
  acc := fun f κ fl _ => if lo κ = w fl then some ⟨0, [], [(f u).1.a, (f u).1.b]⟩ else none}
theorem key_meets (w) : MainClaim (Vkey u w) := by
  have i := inj121
  have r : ∀ {c κ fl bs r}, r ∈ (Vkey u w).run c fl κ bs → lo (keyOf fl) = w (lits :: fl) ∧ r ∈ take [] [u] c fl κ bs := fun h => by
    simp only [Vkey] at h; split at h; exacts [⟨by assumption, h⟩, nomatch h]
  refine ⟨fin, ⟨fun c κ fl bs x m => shortLists (V := Vcmp u (0, 0)) rfl (by simp) (by simp) c κ fl bs x (r m).2, fun _ _ _ _ => by simp [V0, Vkey]⟩,
    fun _ _ => ⟨List.forall_mem_singleton.2 (deg_const _ _), nofun, fun _ _ _ => ⟨deg_var _, deg_const _ _⟩⟩, few fun _ _ => ⟨0, by simp, _, rfl⟩,
    step_or i (fun _ κ fl => lo κ = w fl) (fun P Q => (card_mono fun x ⟨o, m, e⟩ => by rw [m]; exact e).trans (rare_key fun E => (((P.log E Q).2).map (w ·.1)).getD (0, 0)))
      fun f C κ fl => or_iff_not_imp_right.2 fun n y z a => (n ?_).elim, fun c κ fl bs _ m => ?_⟩
  · have k : ∀ g, (Vkey u w).acc g κ fl y = some z → lo κ = w fl ∧ z.ctx = [(g u).1.a, (g u).1.b] := fun g h => by
      simp only [Vkey] at h; split at h; exacts [⟨by assumption, Option.some.inj h ▸ rfl⟩, nomatch h]
    exact ⟨⟨u, on_mem a.1 fun g g' x y => by simpa [lo] using (k g x).2.symm.trans (k g' y).2⟩, (k f (a.1 f fun _ _ => rfl)).1⟩
  · obtain ⟨rfl, ⟨t, ch, p⟩, x, l, e⟩ := take_inv (r m).2
    refine ⟨t, ch, p, fun L _ _ _ o => ?_⟩
    rw [e] at o
    exact absurd (o _ (.head _) ⟨0, [], [(real u).1.a, (real u).1.b]⟩ ⟨fun g e => (if_pos (r m).1).trans (by rw [e (.head _)]), nofun⟩ _ (.head _)) (by decide)
#print axioms key_meets
#print axioms none_meets
#print axioms cmp_meets
#print axioms row_meets
#print axioms loop_meets
#print axioms pair_meets
end ReadStatement.Planted

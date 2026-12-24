import LinkProofs.LinkInterface
/-! Forms, normal forms, contexts. -/
namespace PrimeDesign.CircuitLink
variable {y : Tab}
theorem kmul_comm (a b : K) : kmul a b = kmul b a := congrArg F64.G.w (F64.ring.mul_comm ⟨a⟩ ⟨b⟩)
theorem kmul_assoc (a b c : K) : kmul (kmul a b) c = kmul a (kmul b c) := congrArg F64.G.w (F64.ring.mul_assoc ⟨a⟩ ⟨b⟩ ⟨c⟩)
theorem kmul_xor (a b c : K) : kmul a (b ^^^ c) = kmul a b ^^^ kmul a c := congrArg F64.G.w (F64.ring.left_distrib ⟨a⟩ ⟨b⟩ ⟨c⟩)
theorem xor_kmul (a b c : K) : kmul (a ^^^ b) c = kmul a c ^^^ kmul b c := congrArg F64.G.w (F64.ring.right_distrib ⟨a⟩ ⟨b⟩ ⟨c⟩)
theorem one_kmul (a : K) : kmul 1 a = a := congrArg F64.G.w (F64.ring.one_mul ⟨a⟩)
theorem kmul_one (a : K) : kmul a 1 = a := congrArg F64.G.w (F64.ring.mul_one ⟨a⟩)
theorem zero_kmul (a : K) : kmul 0 a = 0 := congrArg F64.G.w (F64.ring.zero_mul ⟨a⟩)
theorem kmul_zero (a : K) : kmul a 0 = 0 := congrArg F64.G.w (F64.ring.mul_zero ⟨a⟩)
theorem kmul_eq_zero {a b : K} (h : kmul a b = 0) : a = 0 ∨ b = 0 :=
  (mul_eq_zero.mp (show (⟨a⟩ * ⟨b⟩ : F64.G) = 0 from F64.G.ext h)).imp (congrArg F64.G.w) (congrArg F64.G.w)
theorem xz {n} (a : BitVec n) : a ^^^ 0 = a := BitVec.xor_zero
theorem zx {n} (a : BitVec n) : 0 ^^^ a = a := BitVec.zero_xor
theorem xs {n} (a : BitVec n) : a ^^^ a = 0 := BitVec.xor_self
theorem xeq {n} {a b : BitVec n} (h : a ^^^ b = 0) : a = b := by rw [← xz a, ← h, ← BitVec.xor_assoc, xs, zx]
theorem bit_of {a : K} (h : kmul a a = a) : Bit a := (kmul_eq_zero (a := a) (b := a ^^^ 1) (by rw [kmul_xor, h, kmul_one, xs])).imp id xeq
theorem ev_nil : ev y [] = 0 := rfl
theorem ev_cons (x) (f : Form) : ev y (x :: f) = kmul x.2 (y x.1) ^^^ ev y f := rfl
theorem ev_ins (x) : ∀ f : Form, ev y (ins x f) = kmul x.2 (y x.1) ^^^ ev y f
  | [] => by unfold ins; split; · rename_i h; rw [h, zero_kmul, zx]
             · rfl
  | u :: r => by
    unfold ins; split
    · rename_i h; split
      · rename_i g; rw [ev_cons, h, g, ← BitVec.xor_assoc, xs, zx]
      · rw [ev_cons, ev_cons, h, xor_kmul, BitVec.xor_assoc]
    · split
      · split
        · rename_i h; rw [h, zero_kmul, zx]
        · rfl
      · rw [ev_cons, ev_cons, ev_ins x r]; ac_rfl
theorem ev_add (f g : Form) : ev y (add f g) = ev y f ^^^ ev y g := by
  induction f with
  | nil => exact (zx _).symm
  | cons x f ih => show ev y (ins x (add f g)) = _; rw [ev_ins, ih, ev_cons, BitVec.xor_assoc]
theorem ev_scl (c : K) (f : Form) : ev y (scl c f) = kmul c (ev y f) := by
  unfold scl; split
  · rename_i h; rw [h, one_kmul]
  · induction f with
    | nil => exact (kmul_zero _).symm
    | cons x f ih =>
      rw [List.map_cons, ev_cons, ev_cons, ih, kmul_xor, ← kmul_assoc]; congr 2
      show ite _ _ _ = _; split
      · rename_i h; rw [h, kmul_one]
      · rfl
def SbOk (y : Tab) (m : Sb) : Prop := ∀ i f, m.getD i none = some f → ev y f = y i
theorem ev_nrm {m} (h : SbOk y m) : ∀ n f, ev y (nrm m n f) = ev y f
  | 0, _ => by simp only [nrm]
  | _ + 1, [] => by simp only [nrm]
  | n + 1, x :: r => by
    simp only [nrm]; split
    · rename_i f e; rw [ev_nrm h, ev_add, ev_scl, h _ _ e, ev_cons]
    · rw [ev_cons, ev_cons, ev_nrm h]
theorem ev_N {m} (h : SbOk y m) (f) : ev y (N m f) = ev y f := by simp only [N]; rw [ev_nrm h, ev_add, ev_nil, xz]
def ksum (y : Tab) (l : List (Form × Form)) : K := l.foldr (fun p s => kmul (ev y p.1) (ev y p.2) ^^^ s) 0
theorem ksum_cons (p l) : ksum y (p :: l) = kmul (ev y p.1) (ev y p.2) ^^^ ksum y l := rfl
theorem ksum_N {g : Form → Form} (h : ∀ f, ev y (g f) = ev y f) : ∀ l : List (Form × Form), ksum y (l.map fun p => (g p.1, g p.2)) = ksum y l
  | [] => rfl
  | p :: l => by rw [List.map_cons, ksum_cons, ksum_cons, ksum_N h l, h, h]
theorem cat_inj {a b c d e f : K} (h : a ++ b ++ c = d ++ e ++ f) : c = f ∧ b = e ∧ a = d := by
  have h1 := F192.cat a b c; have h2 := F192.cat d e f; rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
theorem fmul_k (a p q r : K) : fmul ((0 : K) ++ (0 : K) ++ a) (r ++ q ++ p) = kmul a r ++ kmul a q ++ kmul a p := by
  have z : ∀ x : K, gmul 0x1b 0 x = 0 := zero_kmul
  simp only [fmul, (F192.cat _ _ _).1, (F192.cat _ _ _).2.1, (F192.cat _ _ _).2.2, z, xz]; rfl
theorem ks_ok {r : Row} (h : r.Holds y) : ∀ k ∈ r.ks, k.Holds y := by
  unfold Row.ks; split
  · rename_i hk
    have e : ∀ l : List (F3 × F3), (∀ p ∈ l, p.1.b = [] ∧ p.1.c = []) → l.foldr (fun p s => fmul (p.1.ev y) (p.2.ev y) ^^^ s) 0 =
        ksum y (l.map fun p => (p.1.a, p.2.c)) ++ ksum y (l.map fun p => (p.1.a, p.2.b)) ++ ksum y (l.map fun p => (p.1.a, p.2.a)) := fun l => by
      induction l with
      | nil => intro _; show (0 : BitVec 192) = (0 : K) ++ (0 : K) ++ (0 : K); decide
      | cons p l ih =>
        intro hl
        have := hl p List.mem_cons_self
        rw [List.foldr_cons, ih fun q hq => hl q (List.mem_cons_of_mem _ hq), F3.ev, F3.ev, this.1, this.2, ev_nil, fmul_k]
        exact (BitVec.xor_append (w := 128)).trans (congrArg (· ++ _) (BitVec.xor_append (w := 64)))
    have := cat_inj ((e _ hk).symm.trans h)
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro k (rfl | rfl | rfl)
    exacts [this.1, this.2.1, this.2.2]
  · intro k hk; cases hk
theorem cst_ok {one c} (h1 : y one = 1) : ∀ {f}, cst one f = some c → ev y f = c
  | [], h => by cases h; rfl
  | [x], h => by
    simp only [cst] at h; split at h
    · rename_i e; cases h; rw [ev_cons, e, h1, kmul_one, ev_nil, xz]
    · cases h
  | _ :: _ :: _, h => by cases h
theorem canon_ok {one m} (h1 : y one = 1) (h : ∀ f, ev y (N m f) = ev y f) (r : KR) : ksum y (canon one m r).ps ^^^ ev y (canon one m r).c = ksum y r.ps ^^^ ev y r.c := by
  obtain ⟨l, c⟩ := r
  simp only [canon, h]
  have z : ∀ (x : K) (f s : Form), ev y (if x = 0 then s else add (scl x f) s) = kmul x (ev y f) ^^^ ev y s := fun x f s => by
    split
    · rename_i e; rw [e, zero_kmul, zx]
    · rw [ev_add, ev_scl]
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldr_cons, ksum_cons, BitVec.xor_assoc, ← ih]; split
    · rename_i a ha; rw [z, ← cst_ok h1 ha, h]; ac_rfl
    · split
      · rename_i b hb; rw [z, ← cst_ok h1 hb, h, h, kmul_comm]; ac_rfl
      · rw [ksum_cons, h, h, BitVec.xor_assoc]
theorem canon_holds {one m r} (h1 : y one = 1) (h : ∀ f, ev y (N m f) = ev y f) (hr : KR.Holds y r) : (canon one m r).Holds y :=
  xeq ((canon_ok h1 h r).trans (by rw [show ksum y r.ps = _ from hr, xs]))
theorem put_ok {m} (h : SbOk y m) : ∀ {f}, ev y f = 0 → SbOk y (put m f)
  | [], _ => h
  | x :: r, hf => by
    by_cases hv : (if x.2 = 1 then kinv x.2 else kmul (kinv x.2) x.2) = 1
    · simp only [put, ite_eq_left hv]
      have hv : kmul (kinv x.2) x.2 = 1 := by
        split at hv
        · rename_i u; rw [hv, u, one_kmul]
        · exact hv
      intro i g hg
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hg
      split at hg
      · rename_i u; split at hg
        · cases hg
          rw [ev_scl, ← xeq ((ev_cons x r).symm.trans hf), ← kmul_assoc, hv, one_kmul, u]
        · cases hg
      · exact h i g (by rwa [Array.getD_eq_getD_getElem?])
    · simp only [put, ite_eq_right hv]; exact h
theorem pass_ok {one} (h1 : y one = 1) {x : Sb × List KR} (h : SbOk y x.1 ∧ ∀ r ∈ x.2, r.Holds y) : SbOk y (pass one x).1 ∧ ∀ r ∈ (pass one x).2, r.Holds y := by
  refine List.foldlRecOn (motive := fun x : Sb × List KR => SbOk y x.1 ∧ ∀ r ∈ x.2, r.Holds y) _ _ ⟨h.1, by simp⟩ fun b hb r hr => ?_
  obtain ⟨m, l⟩ := b
  have := canon_holds h1 (ev_N hb.1) (h.2 r hr)
  simp only; split
  · rename_i e; rw [KR.Holds, e.1] at this; exact ⟨put_ok hb.1 this.symm, hb.2⟩
  · exact ⟨hb.1, List.forall_mem_cons.mpr ⟨this, hb.2⟩⟩
theorem passes_ok {one} (h1 : y one = 1) : ∀ {n} {x : Sb × List KR}, (SbOk y x.1 ∧ ∀ r ∈ x.2, r.Holds y) → SbOk y (passes one n x).1 ∧ ∀ r ∈ (passes one n x).2, r.Holds y
  | 0, _, h => h
  | _ + 1, _, h => by simp only [passes]; split; exacts [pass_ok h1 h, passes_ok h1 (pass_ok h1 h)]
theorem under_ok {X : Ctx} {hs} (o : X.Ok y) (hh : ∀ h ∈ hs, ev y h = 0) : (X.under hs).Ok y := by
  have := passes_ok o.one (n := (hs.map (KR.mk []) ++ X.kq.toList).length) (x := (X.m, hs.map (KR.mk []) ++ X.kq.toList)) ⟨o.sb, fun r hr =>
    (List.mem_append.mp hr).elim (fun u => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp u; exact (hh g hg).symm) fun u => o.kq r (Array.mem_toList_iff.mp u)⟩
  exact ⟨o.one, ev_N this.1, fun r hr => this.2 r (List.mem_toArray.mp hr), o.blk, this.1⟩
theorem base_ok {ord z f} (s : Sat z y f) : (base ord z f).Ok y := by
  have : SbOk y (.replicate (256 * f.nb) none) := fun i g h => by rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h; split at h <;> cases h
  exact under_ok ⟨s.1, ev_N this, fun r hr => let ⟨q, h1, h2⟩ := List.mem_flatMap.mp (List.mem_toArray.mp hr); ks_ok (s.2.1 q h1) r h2, s.2.2, this⟩ (by simp)
end PrimeDesign.CircuitLink

import SealedCellSteps.Ledger
/-! Note binding, links, gate, supply. A, what an Au slot admits, is arbitrary. -/
set_option linter.deprecated false
namespace SealedCell
open TowerField Leaf
variable {E : Env} {P : Par} {Q : Qy → Prop} {A : Dg → Prop}
open Classical in
/-- the words under a note commitment; under a leaf -/
noncomputable def OC (E : Env) (Q : Qy → Prop) (y : Dg) : List K := if c : ∃ m s, All Q (com2Q E "cm" m s) ∧ y = ev E (com2 E "cm" m s) then c.choose else []
open Classical in
noncomputable def OL (E : Env) (Q : Qy → Prop) (y : Dg) : List K := if c : ∃ m, Q ("leaf", m) ∧ y = ev E ("leaf", m) then c.choose else []
noncomputable def VC (E : Env) (Q : Qy → Prop) (y : Dg) : Nat := ((OC E Q y).getD 1 0).toNat
noncomputable def RC (E : Env) (Q : Qy → Prop) (y : Dg) : Dg := ofL ((OC E Q y).drop 2)
noncomputable def VL (E : Env) (Q : Qy → Prop) (y : Dg) : Nat := let m := OL E Q y; if (m.getD 4 0).toNat = 0 then VC E Q (ofL m) - (m.getD 5 0).toNat else (m.getD 5 0).toNat
noncomputable def TL (E : Env) (Q : Qy → Prop) (y : Dg) : Dg ⊕ Nat × Nat := let m := OL E Q y; if (m.getD 4 0).toNat = 0 then .inl (RC E Q (ofL m)) else .inr ((m.getD 6 0).toNat, (m.getD 7 0).toNat)
/-- c opens as a note commitment -/
def IsCm (E : Env) (Q : Qy → Prop) (c : Dg) (v : K) : Prop := ∃ rho rcm pk s, All Q (com2Q E "cm" (cmM v rho rcm pk) s) ∧ c = ev E (com2 E "cm" (cmM v rho rcm pk) s)
/-- the leaf y is worth n: a mint its public amount, a proved output its committed value less the public deduction -/
def Worth (E : Env) (Q : Qy → Prop) (y : Dg) (n : Nat) : Prop := ∃ c mode amt w2 w3, Q (leafQ c mode amt w2 w3) ∧ y = ev E (leafQ c mode amt w2 w3) ∧
  ((mode = 1 ∧ n = amt.toNat) ∨ mode = 0 ∧ ∃ v, IsCm E Q c v ∧ n + amt.toNat = v.toNat)
abbrev Opens (E : Env) (Q : Qy → Prop) (N : Note) : Prop := All Q (N.Q E)
theorem sum_le (V : Dg → Nat) : ∀ S L : List Dg, S.Nodup → (∀ x ∈ S, V x = 0 ∨ x ∈ L) → (S.map V).sum ≤ (L.map V).sum
  | [], _, _, _ => by simp
  | x :: S, L, n, h => by
    rw [List.nodup_cons] at n; rw [List.forall_mem_cons] at h
    rcases h.1 with z | m
    · simpa [z] using sum_le V S L n.2 h.2
    · have := sum_le V S (L.erase x) n.2 fun y hy => (h.2 y hy).imp_right fun q => (List.mem_erase_of_ne fun e : y = x => n.1 (e ▸ hy)).2 q
      rw [((List.perm_cons_erase m).map V).sum_nat]; simp only [List.map_cons, List.sum_cons]; omega
theorem sum_split (V : Dg → Nat) (U : Dg → Bool) : ∀ L : List Dg, (L.map V).sum = ((L.filter U).map V).sum + ((L.filter fun y => !U y).map V).sum
  | [] => rfl
  | x :: L => by have := sum_split V U L; cases h : U x <;> simp [h] at this ⊢ <;> omega
theorem a1 {u0 u1 u2 v0 v1 w0 w1 S T C : Nat} (b0 : (u1 + w0) % 2 ^ 64 = (u0 + v0) % 2 ^ 64) (b1 : (u2 + w1) % 2 ^ 64 = (u1 + v1) % 2 ^ 64) (e : (u2 + S) % 2 ^ 64 = (C + T) % 2 ^ 64) :
   (u0 + (v0 + (v1 + S))) % 2 ^ 64 = (C + (w0 + (w1 + T))) % 2 ^ 64 := by
  generalize 2 ^ 64 = n at *
  have m : ∀ {a b} c, a % n = b % n → (a + c) % n = (b + c) % n := fun c h => by rw [Nat.add_mod, h, ← Nat.add_mod]
  have x := m (v1 + S) b0; have y := m (w0 + S) b1; have z := m (w0 + w1) e
  rw [← Nat.add_assoc, ← x, show u1 + w0 + (v1 + S) = u1 + v1 + (w0 + S) by omega, ← y, show u2 + w1 + (w0 + S) = u2 + S + (w0 + w1) by omega, z]; congr 1; omega
theorem a2 {o : Int} (h : o.natAbs < 2 ^ 52) : (((0x4000000000000000 : BitVec 64) - .ofInt 64 o).toNat : Int) = 2 ^ 62 - o := by
  have : ((BitVec.ofInt 64 o).toNat : Int) = o % 2 ^ 64 := by rw [BitVec.toNat_ofInt]; omega
  rw [BitVec.toNat_sub]; generalize (BitVec.ofInt 64 o).toNat = y at *
  rw [show (0x4000000000000000 : BitVec 64).toNat = 2 ^ 62 by decide]; omega
theorem a3 {u S T n : Nat} {o : Int} (h : o.natAbs < 2 ^ 52) (e : (u : Int) = 2 ^ 62 - o) (c : n ≤ 32) (s : S ≤ n * 2 ^ 52) (t : T ≤ n * 2 ^ 52) (m : (u + S) % 2 ^ 64 = (2 ^ 62 + T) % 2 ^ 64) : (S : Int) = T + o := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m; omega
/-- y opens as a gate root on amounts (g1, g2) -/
def Gate (E : Env) (Q : Qy → Prop) (y : Dg) (g1 g2 : K) : Prop := ∃ s1 s2, All Q [fgQ (ev E (cvQ E g1 s1)) (ev E (cvQ E g2 s2)), cvQ E g1 s1, cvQ E g2 s2] ∧ y = ev E (fgQ (ev E (cvQ E g1 s1)) (ev E (cvQ E g2 s2)))
section
variable (J : Inj E Q)
include J
theorem OC_eq {m s} (q : All Q (com2Q E "cm" m s)) : OC E Q (ev E (com2 E "cm" m s)) = m := by
  have k : ∃ m' s', All Q (com2Q E "cm" m' s') ∧ ev E (com2 E "cm" m s) = ev E (com2 E "cm" m' s') := ⟨m, s, q, rfl⟩
  obtain ⟨t, p, e⟩ := k.choose_spec; rw [OC, dif_pos k]; exact (J.com2 q p e).symm
theorem OL_eq {m} (q : Q ("leaf", m)) : OL E Q (ev E ("leaf", m)) = m := by
  have k : ∃ m', Q ("leaf", m') ∧ ev E ("leaf", m) = ev E ("leaf", m') := ⟨m, q, rfl⟩
  rw [OL, dif_pos k]; exact (J.inj q k.choose_spec.1 rfl k.choose_spec.2).symm
theorem VC_cm {v a b c s} (q : All Q (com2Q E "cm" (cmM v a b c) s)) : VC E Q (ev E (com2 E "cm" (cmM v a b c) s)) = v.toNat ∧ RC E Q (ev E (com2 E "cm" (cmM v a b c) s)) = a := by
  rw [VC, RC, OC_eq J q]; exact ⟨rfl, rfl⟩
theorem VL_leaf {c a b u v} (q : Q (leafQ c a b u v)) : VL E Q (ev E (leafQ c a b u v)) = if a.toNat = 0 then VC E Q c - b.toNat else b.toNat := by
  rw [VL, leafQ, OL_eq J q]; rfl
theorem TL_leaf {c a b u v} (q : Q (leafQ c a b u v)) : TL E Q (ev E (leafQ c a b u v)) = if a.toNat = 0 then .inl (RC E Q c) else .inr (u.toNat, v.toNat) := by
  rw [TL, leafQ, OL_eq J q]; rfl
theorem IsCm.eq {c v} (h : IsCm E Q c v) : VC E Q c = v.toNat := by obtain ⟨_, _, _, _, q, rfl⟩ := h; exact (VC_cm J q).1
/-- a leaf has one worth -/
theorem Worth.eq {y n} (h : Worth E Q y n) : VL E Q y = n := by
  obtain ⟨c, _, a, _, _, q, rfl, ⟨rfl, rfl⟩ | ⟨rfl, v, i, e⟩⟩ := h <;> rw [VL_leaf J q]
  · rfl
  · rw [if_pos (by decide), i.eq J]; omega
theorem VL_open {N : Note} (h : Opens E Q N) : VL E Q (N.lam E) = N.val := by
  simp only [Opens, All, Note.Q, List.forall_mem_append, List.forall_mem_cons] at h
  have := VL_leaf J h.1.1.1.2.1; rw [Note.cmIn, (VC_cm J h.1.1.2).1] at this
  refine this.trans ?_; unfold Note.val; cases N.mode <;> rfl
theorem nullifier_names_leaf {N M : Note} (h : Opens E Q N) (h' : Opens E Q M) : (N.nf E = M.nf E → N.lam E = M.lam E) ∧ (N.lam E = M.lam E → N.nf E = M.nf E ∧ N.pol = M.pol ∧ N.nk = M.nk ∧ N.val = M.val) := by
  have v := VL_open J h; have v' := VL_open J h'
  simp only [Opens, All, Note.Q, List.forall_mem_append, List.forall_mem_cons] at h h'
  refine ⟨fun e => J.com h.1.1.1.1 h'.1.1.1.1 e, fun e => ?_⟩
  have a := l_inj (J.inj h.1.1.1.2.1 h'.1.1.1.2.1 rfl e)
  have b := J.com2 h.1.1.2 h'.1.1.2 a.1
  simp only [Note.cmIn, cmM, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc, true_and] at b
  have b := l_inj2 (l_inj b.2).2
  have c := l_inj2 (J.com2 h.1.2 h'.1.2 b.2)
  have d := l_inj2 (J.com2 h.2 h'.2 c.1)
  exact ⟨by simp only [Note.nf, Note.nfQ, e, d.1, b.1, c.2], d.2, d.1, by rw [← v, ← v', e]⟩
theorem nf_fix {N M : Note} (h : Opens E Q N) (h' : Opens E Q M) (e : N.nf E = M.nf E) : N.pol = M.pol ∧ N.nk = M.nk ∧ N.val = M.val := ((nullifier_names_leaf J h h').2 ((nullifier_names_leaf J h h').1 e)).2
theorem path_in {x f p} : ∀ k o, All Q (climbQ E nt x p k) → All Q (treeQ E k f o) → climb E nt x p k = tree E k f o → ∃ i, x = f i
  | 0, o, _, _, m => ⟨o, m⟩
  | k+1, o, a, b, m => by
    simp only [All, treeQ, climbQ, List.range_succ, List.map_append, List.map_singleton, List.forall_mem_cons, List.forall_mem_append] at a b
    have e := J.inj a.2.1 b.1 rfl m
    simp only [pairQ] at e; split at e
    · exact path_in k _ a.1 b.2.2 (l_inj2 e).2
    · exact path_in k _ a.1 b.2.1 (l_inj2 e).1
theorem cv_inj {a b s t} (p : Q (cvQ E a s)) (q : Q (cvQ E b t)) (e : ev E (cvQ E a s) = ev E (cvQ E b t)) : a = b := congrArg D.a (J.com p q e)
theorem Gate.inj {y a b c d} (g : Gate E Q y a b) (h : Gate E Q y c d) : a = c ∧ b = d := by
  obtain ⟨_, _, p, rfl⟩ := g; obtain ⟨_, _, q, e⟩ := h; simp only [All, List.forall_mem_cons] at p q
  have := l_inj2 (J.inj p.1 q.1 rfl e); exact ⟨cv_inj J p.2.1 q.2.1 this.1, cv_inj J p.2.2.1 q.2.2.1 this.2⟩
theorem step_loc {rt nf cm a u u'} (S : Step E rt nf cm a u u') (q : All Q (a.Q E nf)) :
    (Opens E Q a.n ∧ (a.n.val = 0 ∨ ∀ f, rt = tree E E.depth f 0 → All Q (treeQ E E.depth f 0) → ∃ i, a.n.lam E = f i)) ∧ VC E Q cm = a.v'.toNat ∧ RC E Q cm = nf ∧ a.n.val < 2 ^ 51 := by
  simp only [All, Act.Q, List.forall_mem_append] at q
  refine ⟨⟨q.1.1, Decidable.or_iff_not_imp_left.2 fun z f r t => ?_⟩, by rw [S.O.1, (VC_cm J q.1.2).1], by rw [S.O.1, (VC_cm J q.1.2).2], ?_⟩
  · have q3 := q.2; rw [if_neg z] at q3; exact path_in J _ _ q3 t ((S.S2.resolve_left z).trans r)
  · have := S.S1; unfold Note.val; split <;> omega
omit J in
structure Loc (E : Env) (Q : Qy → Prop) (rt : Dg) (cs : List Cl) (ns : List Note) : Prop where
  nf : ns.map (·.nf E) = nfs cs
  src : ∀ N ∈ ns, Opens E Q N ∧ (N.val = 0 ∨ ∀ f, rt = tree E E.depth f 0 → All Q (treeQ E E.depth f 0) → ∃ i, N.lam E = f i)
  rho : (cms cs).map (RC E Q) = nfs cs
  rk : ∀ c ∈ cs, ∃ N0 N1 : Note, ∃ s, Opens E Q N0 ∧ Opens E Q N1 ∧ N0.nf E = c.nf0 ∧ N1.nf E = c.nf1 ∧ All Q (com2Q E "rk" (N0.pol.l ++ N1.pol.l) s) ∧ c.rk = ev E (com2 E "rk" (N0.pol.l ++ N1.pol.l) s)
  out : ∀ c ∈ cms cs, ∃ v, IsCm E Q c v
theorem cells_loc {rt out} : ∀ f cs, (∀ d ∈ stmts rt out f cs, ∃ w, PRel E d w ∧ All Q (PQ E d w)) → ∃ ns, Loc E Q rt cs ns ∧
    (ns.map (·.val)).sum ≤ cs.length * 2 ^ 52 ∧ ((cms cs).map (VC E Q)).sum ≤ cs.length * 2 ^ 52 ∧
    ∀ c ∈ cs.head?, ∃ u : K, (u.toNat + (ns.map (·.val)).sum) % 2 ^ 64 = (2 ^ 62 + ((cms cs).map (VC E Q)).sum) % 2 ^ 64 ∧
      if f then u = 0x4000000000000000 - out ∧ ∃ g1 g2, Gate E Q c.lk g1 g2 ∧ g1.toNat ≤ VC E Q c.cm0 ∧ g2.toNat ≤ VC E Q c.cm0 else ∃ s, Q (cvQ E u s) ∧ c.lk = ev E (cvQ E u s)
  | _, [], _ => ⟨[], ⟨rfl, by simp, rfl, by simp, by simp [cms]⟩, by simp [cms]⟩
  | f, c :: cs, h => by
    simp only [stmts, List.forall_mem_cons] at h
    obtain ⟨⟨w, R, q⟩, h⟩ := h; obtain ⟨ns, I, s1, s2, hd⟩ := cells_loc false cs h
    simp only [All, PQ, List.forall_mem_append] at q; obtain ⟨⟨⟨⟨⟨-, q1⟩, q2⟩, q3⟩, q4⟩, q5⟩ := q
    obtain ⟨x1, x2, x3, x4⟩ := step_loc J R.act0 q1; obtain ⟨y1, y2, y3, y4⟩ := step_loc J R.act1 q2
    have b0 := R.act0.B; have b1 := R.act1.B; have o0 := R.act0.O.2; have o1 := R.act1.O.2; have n0 := R.act0.S1.1; have n1 := R.act1.S1.1
    have st := R.start; have fin := R.fin; simp only at x2 x3 y2 y3 n0 n1 st fin
    have ec : cms (c :: cs) = c.cm0 :: c.cm1 :: cms cs := rfl
    have en : nfs (c :: cs) = c.nf0 :: c.nf1 :: nfs cs := rfl
    refine ⟨w.a0.n :: w.a1.n :: ns, ⟨by simp only [List.map_cons, n0, n1, I.nf, en], by simp only [List.forall_mem_cons]; exact ⟨x1, y1, I.src⟩, by simp only [ec, en, List.map_cons, x3, y3, I.rho],
      List.forall_mem_cons.2 ⟨⟨_, _, _, x1.1, y1.1, n0, n1, q3, R.rk⟩, I.rk⟩, by
        simp only [Act.Q, List.forall_mem_append] at q1 q2
        exact List.forall_mem_cons.2 ⟨⟨_, _, _, _, _, q1.1.2, R.act0.O.1⟩, List.forall_mem_cons.2 ⟨⟨_, _, _, _, _, q2.1.2, R.act1.O.1⟩, I.out⟩⟩⟩, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons]; clear b0 b1; omega
    · simp only [ec, List.map_cons, List.sum_cons, List.length_cons]; clear b0 b1; omega
    rintro _ ⟨⟩; refine ⟨w.u0, ?_, ?_⟩
    · simp only [ec, List.map_cons, List.sum_cons, x2, y2]
      cases cs with
      | nil =>
        have : w.u2.toNat = 2 ^ 62 := by rw [(if_pos rfl).mp fin]; decide
        simp only [List.length_nil, Nat.zero_mul, Nat.le_zero] at s1 s2; exact a1 b0 b1 (by rw [s1, s2, this])
      | cons c2 cs =>
        obtain ⟨u, e, s, p, k⟩ := hd c2 rfl
        have : u = w.u2 := cv_inj J p (q5 _ (List.mem_singleton.2 rfl)) (k.symm.trans fin)
        subst this; exact a1 b0 b1 e
    · cases f
      · exact ⟨_, q4 _ (List.mem_singleton.2 rfl), st⟩
      · exact ⟨st.1, _, _, ⟨_, _, q4, st.2.1⟩, x2 ▸ st.2.2.1, x2 ▸ st.2.2.2⟩
/-- balance over the integers; the bump is below 2^51 and at most the larger of the two committed gate amounts, which is at most output 0 -/
theorem tx_loc {x tx} (h : Tx.OK E P Q A x tx) : ∃ ns, Loc E Q (x.getD tx.h (Z, Z)).1 tx.cells ns ∧ ((ns.map (·.val)).sum : Nat) = (((cms tx.cells).map (VC E Q)).sum : Nat) + tx.out P x ∧
    tx.rung P x < 2 ^ 51 ∧ ∀ c ∈ tx.cells.head?, tx.rung P x ≤ VC E Q c.cm0 ∧ ∀ a b, Gate E Q c.lk a b → tx.rung P x ≤ max a.toNat b.toNat ∧ max a.toNat b.toNat ≤ VC E Q c.cm0 := by
  obtain ⟨ns, I, s1, s2, hd⟩ := cells_loc J true _ (h.facts J).1
  obtain ⟨c1, c2, c3, c4⟩ := h.c1; obtain ⟨c, cs, ec⟩ := List.exists_cons_of_ne_nil c1
  have hc : c ∈ tx.cells.head? := by rw [ec]; rfl
  obtain ⟨u, e, rfl, g1, g2, g, l1, l2⟩ := hd c hc
  have bal := fun t => a3 t (a2 t) c2 s1 s2 e; clear e s1 s2 hd
  have r3 : tx.rung P x ≤ 3 * tx.phi P x := Nat.mul_le_mul_right _ (by rcases tx.j with ⟨_ | _ | _ | _, _⟩ <;> simp <;> omega)
  have rg : tx.rung P x ≤ max g1.toNat g2.toNat := by
    by_cases z : tx.j = 0
    · simp [Tx.rung, z]
    · have q := h.q; simp only [All, Tx.Q, if_neg z, List.forall_mem_append, List.forall_mem_cons] at q
      obtain ⟨s, t, p, k⟩ := g; simp only [All, List.forall_mem_cons] at p
      have k := (h.tok z c hc).symm.trans k; have q1 := q.1.2.1; have n := nn (k := tx.rung P x) (by omega)
      unfold Tx.tokQ at k q1; split at k
      · next a => rw [if_pos a] at q1; rw [← cv_inj J q.1.2.2.1 p.2.1 (l_inj2 (J.inj q1 p.1 rfl k)).1]; omega
      · next a => rw [if_neg a] at q1; rw [← cv_inj J q.1.2.2.1 p.2.2.1 (l_inj2 (J.inj q1 p.1 rfl k)).2]; omega
  refine ⟨ns, I, ?_, by omega, ?_⟩
  · have : (tx.out P x).natAbs < 2 ^ 52 := by unfold Tx.out; omega
    exact bal this
  · rw [ec]; rintro _ ⟨⟩; refine ⟨by omega, fun a b k => ?_⟩; obtain ⟨rfl, rfl⟩ := k.inj J g; omega
end
end SealedCell

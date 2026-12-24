import FlatAuthority.Complete
/-! The option a = 2: two authority proofs with a hidden split. -/
namespace SealedCell.Flat
open TowerField Leaf
variable (E : Env)

def rsQ (rk' cs : Dg) : Qy := ("rs", rk'.l ++ cs.l)
def spQ (c0 : K) (s : Mask) : Qy := comQ E "sp" ⟨c0, 0, 0, 0⟩ s
def part2Q (s two : Bool) (all : Nat) (M R : Dg) : Qy :=
  ("st", [n64 (4 + 2 ^ 8 * s.toNat + 2 ^ 9 * two.toNat + 2 ^ 32 * all)] ++ M.l ++ R.l)

/-- A witness of the relation above, whose slot 0 holds rk'_0, with the words that the option adds. -/
structure Wit2 where
  w : Wit
  (s two : Bool)
  (all c0 : K)
  ssp : Mask
namespace Wit2
variable (v : Wit2)
/-- the published commitments -/
def rk (i : Nat) : Dg := if i = 0 then ev E (rsQ (v.w.rk 0) (ev E (spQ E v.c0 v.ssp))) else v.w.rk i
def part : Qy := part2Q v.s v.two v.all.toNat (v.w.M E) (ev E (rQ (v.rk E)))
def out : Qy := snQ (ev E (v.part E)) Z
def Q (r : Nat) : List Qy :=
  [v.out E, v.part E, rQ (v.rk E), scQ v.w.m, rsQ (v.w.rk 0) (ev E (spQ E v.c0 v.ssp)), spQ E v.c0 v.ssp] ++ v.w.Qin E r
end Wit2
def Rel2 (r : Nat) (v : Wit2) : Prop := Rel E r v.w ∧ v.all.toNat < 2 ^ 32 ∧
  v.w.cov r = if v.two then (if v.s then v.c0 ^^^ v.all else v.c0) else v.all
/-- y is the output of a witness of the relation for a = 2 -/
def Obj2 (Q : Qy → Prop) (r : Nat) (y : Dg) : Prop :=
  (∃ v, Rel2 E r v ∧ All Q (v.Q E r) ∧ y = ev E (v.out E)) ∨ Td E Q
/-- The root that a validator computes for proof s, and the inputs that it hashes on the way. -/
def want (s two : Bool) (all : Nat) (m : Fin 3 → Dg) (rk : Nat → Dg) : Qy := snQ (ev E (part2Q s two all (ev E (scQ m)) (ev E (rQ rk)))) Z
def wantQ (s two : Bool) (all : Nat) (m : Fin 3 → Dg) (rk : Nat → Dg) : List Qy :=
  [want E s two all m rk, part2Q s two all (ev E (scQ m)) (ev E (rQ rk)), scQ m, rQ rk]

variable {E} {Q : Qy → Prop} {r : Nat}
/-- With s = two = 0 the fact is the usual b. -/
theorem part2Q_one (all M R) : part2Q false false all M R = partQ all M R := rfl

theorem Obj2.open (J : Inj E Q) {s two all m rk} (a : all < 2 ^ 32) (q : All Q (wantQ E s two all m rk))
    (h : Obj2 E Q r (ev E (want E s two all m rk))) :
    ∃ v, Rel2 E r v ∧ All Q (v.Q E r) ∧ v.s = s ∧ v.two = two ∧ v.all.toNat = all ∧ v.w.m = m ∧ ∀ i < 32, v.rk E i = rk i := by
  obtain ⟨v, h, qv, e⟩ := h.resolve_right J.td
  have q' := qv
  simp only [All, wantQ, Wit2.Q, List.forall_mem_append, List.forall_mem_cons] at q q'
  obtain ⟨q1, q2, q3, q4, -⟩ := q; obtain ⟨⟨v1, v2, v3, v4, -⟩, -⟩ := q'
  have e := J.inj q2 v2 rfl (l_inj (J.inj q1 v1 rfl e)).1
  simp only [Wit2.part, part2Q, List.cons_append, List.nil_append, List.cons.injEq] at e
  have b := h.2.1; have s1 := s.toNat_lt; have s2 := v.s.toNat_lt; have t1 := two.toNat_lt; have t2 := v.two.toNat_lt
  have e0 := n64_inj (by omega) (by omega) e.1
  obtain ⟨eM, eR⟩ := l_inj2 e.2
  have em := J.inj q3 v4 rfl eM; simp only [scQ, List.append_assoc] at em
  have bool : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
  exact ⟨v, h, qv, bool _ _ (by omega), bool _ _ (by omega), by omega,
    funext fun k => match k with | 0 => (l_inj em).1.symm | 1 => (l_inj2 (l_inj em).2).1.symm | 2 => (l_inj2 (l_inj em).2).2.symm,
    fun i l => (flat_inj _ (J.inj q4 v3 rfl eR) i (List.mem_range.2 l)).symm⟩

theorem Authorized.congr {cov m rk rk'} (h : Authorized E Q cov m rk) (e : ∀ i < 32, rk i = rk' i) : Authorized E Q cov m rk' :=
  have ⟨L, t, f⟩ := h; ⟨L, t, fun M x => ⟨(f M x).1, (f M x).2.1, fun i b => e i (bit_lt (f M x).1 b) ▸ (f M x).2.2 i b⟩⟩

/-- rk 0 opens under rs to rk', and the cells are authorized with rk' in slot 0. -/
def Authorized2 (E : Env) (Q : Qy → Prop) (all : Nat) (m : Fin 3 → Dg) (rk : Nat → Dg) : Prop :=
  ∃ rk' cs, Q (rsQ rk' cs) ∧ rk 0 = ev E (rsQ rk' cs) ∧ Authorized E Q all m fun i => if i = 0 then rk' else rk i

theorem Rel2.authorized (J : Inj E Q) (r16 : r ≤ 16) {v : Wit2} (h : Rel2 E r v) (q : All Q (v.Q E r)) {rk : Nat → Dg} (e : ∀ i < 32, v.rk E i = rk i) :
    Authorized E Q (v.w.cov r).toNat v.w.m fun i => if i = 0 then v.w.rk 0 else rk i :=
  (Flat.authorized J r16 h.1 fun y m => q y (List.mem_append_right _ m)).congr fun i l => by
    have := e i l; unfold Wit2.rk at this; split
    · next z => rw [z]
    · next z => rwa [if_neg z] at this

/-- Lemma I' for a = 2, one cell: the single proof covers it. -/
theorem one_proof (J : Inj E Q) (r16 : r ≤ 16) {all m rk} (a : all < 2 ^ 32) (q : All Q (wantQ E false false all m rk))
    (o : Obj2 E Q r (ev E (want E false false all m rk))) : Authorized2 E Q all m rk := by
  obtain ⟨v, h, qv, -, t, rfl, rfl, e⟩ := o.open J a q
  have c := h.2.2; rw [t] at c
  exact ⟨_, _, qv _ (by simp [Wit2.Q]), (e 0 (by omega)).symm, by simpa [c] using h.authorized J r16 qv e⟩

/-- Lemma I' for a = 2: the two proofs together cover all c cells. Absent cells have rk = Z, and no input under rk hashes to Z. -/
theorem two_proofs (J : Inj E Q) (nz : ∀ x, Q ("rk", x) → ev E ("rk", x) ≠ Z) (r16 : r ≤ 16) {c m rk} (c1 : 1 ≤ c) (c32 : c ≤ 32)
    (z : ∀ i, c ≤ i → rk i = Z) (q0 : All Q (wantQ E false true (2 ^ c - 1) m rk)) (q1 : All Q (wantQ E true true (2 ^ c - 1) m rk))
    (h0 : Obj2 E Q r (ev E (want E false true (2 ^ c - 1) m rk))) (h1 : Obj2 E Q r (ev E (want E true true (2 ^ c - 1) m rk))) :
    Authorized2 E Q (2 ^ c - 1) m rk := by
  have lt : 2 ^ c - 1 < 2 ^ 32 := by have := Nat.pow_le_pow_right (n := 2) (by omega) c32; omega
  obtain ⟨v, h, qv, s, t, a, rfl, e⟩ := h0.open J lt q0
  obtain ⟨v', h', qv', s', t', a', em, e'⟩ := h1.open J lt q1
  have rs : Q (rsQ (v.w.rk 0) (ev E (spQ E v.c0 v.ssp))) ∧ Q (spQ E v.c0 v.ssp) := ⟨qv _ (by simp [Wit2.Q]), qv _ (by simp [Wit2.Q])⟩
  have rs' : Q (rsQ (v'.w.rk 0) (ev E (spQ E v'.c0 v'.ssp))) ∧ Q (spQ E v'.c0 v'.ssp) := ⟨qv' _ (by simp [Wit2.Q]), qv' _ (by simp [Wit2.Q])⟩
  obtain ⟨e1, e2⟩ := l_inj2 (J.inj rs'.1 rs.1 rfl ((e' 0 (by omega)).trans (e 0 (by omega)).symm))
  have e3 : v'.c0 = v.c0 := congrArg D.a (J.com rs'.2 rs.2 e2)
  obtain ⟨L, tl, f⟩ := h.authorized J r16 qv e
  obtain ⟨L', tl', f'⟩ := h'.authorized J r16 qv' e'
  have k := h.2.2; have k' := h'.2.2
  simp only [s, t, s', t', if_true, Bool.false_eq_true, if_false, e3] at k k'
  rw [k] at tl; rw [k', BitVec.toNat_xor, a'] at tl'; rw [em, e1] at f'
  have sub : ∀ i, v.c0.toNat.testBit i → i < c := fun i b => Nat.lt_of_not_le fun g => by
    obtain ⟨M, x, y⟩ := (tl.cover i).1 b
    obtain ⟨p0, p1, s, u1, u2, -⟩ := (f M x).2.2 i y
    simp only [if_neg (show i ≠ 0 by omega), z i g] at u2
    exact nz _ (u1 _ (.head _)) u2.symm
  refine ⟨_, _, rs.1, (e 0 (by omega)).symm, L ++ L', ⟨fun i => ?_, List.pairwise_append.2 ⟨tl.apart, tl'.apart, fun M x N y i u w => ?_⟩⟩,
    List.forall_mem_append.2 ⟨f, f'⟩⟩
  · simp only [List.mem_append, or_and_right, exists_or, ← tl.cover, ← tl'.cover, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have := sub i; cases b : v.c0.toNat.testBit i <;> simp_all
  · have b := (tl.cover i).2 ⟨M, x, u⟩; have b' := (tl'.cover i).2 ⟨N, y, w⟩
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, b, sub i b] at b'

/-- Lemma I', converse for a = 2: given the opening of rk 0, the proof s has a witness if the union is the set it must cover. -/
theorem complete2 {m rk rk' ssp} {s two : Bool} {all c0 : K} {G : List Group} (r16 : r ≤ 16) (ne : G ≠ [])
    (o : ∀ g ∈ G, g.OK E Q m fun i => if i = 0 then rk' else rk i)
    (d : G.Pairwise fun g g' => g'.mask &&& g.mask = 0) (n : (G.map Group.size).sum ≤ r) (a : all.toNat < 2 ^ 32)
    (u : union G 0 = if two then (if s then c0 ^^^ all else c0) else all)
    (e : rk 0 = ev E (rsQ rk' (ev E (spQ E c0 ssp)))) (q : All Q (wantQ E s two all.toNat m rk))
    (q' : All Q [rsQ rk' (ev E (spQ E c0 ssp)), spQ E c0 ssp]) :
    Obj2 E Q r (ev E (want E s two all.toNat m rk)) := by
  obtain ⟨w, h, qw, rfl, er, ec⟩ := complete r16 ne o d n
  have e0 : w.rk 0 = rk' := by rw [er]; rfl
  have ek : Wit2.rk E ⟨w, s, two, all, c0, ssp⟩ = rk := funext fun i => by
    unfold Wit2.rk; split
    · next z => rw [z, e, ← e0]
    · next z => simp [er, z]
  refine .inl ⟨⟨w, s, two, all, c0, ssp⟩, ⟨h, a, ec.trans u⟩, ?_, by simp only [Wit2.out, Wit2.part, ek]; rfl⟩
  simp only [All, wantQ, List.forall_mem_cons] at q q'
  simp only [All, Wit2.Q, Wit2.out, Wit2.part, ek, e0, List.forall_mem_append, List.forall_mem_cons]
  exact ⟨⟨q.1, q.2.1, q.2.2.2.1, q.2.2.1, q'.1, q'.2.1, nofun⟩, qw⟩
end SealedCell.Flat
#print axioms SealedCell.Flat.one_proof
#print axioms SealedCell.Flat.two_proofs
#print axioms SealedCell.Flat.complete2

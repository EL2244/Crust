import Proof.Program.Words
import Proof.Program.Stands
/-! # From calls on words to facts on values -/
namespace HashToGroup.Program
open Standards HashToGroup HashToGroup.Code Isa NistP.Shell NistP.Word Isa.Word
open Rfc8017 (I2OSP)

abbrev Named := String × Key × List Kind × List Kind

/-- The entries of maps.c. -/
def named : List Named := [
  ("derive_a_projective", .derive_a_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("derive_a_affine", .derive_a_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("derive_a_serial_projective", .derive_a_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("derive_a_serial_affine", .derive_a_serial_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("derive_b_projective", .derive_b_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("derive_b_affine", .derive_b_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("derive_b_x2_projective", .derive_b_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe]),
  ("derive_b_x2_affine", .derive_b_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes]),
  ("derive_c_affine", .derive_c_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("derive_ac_affine", .derive_ac_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("derive_c_gcd_affine", .derive_c_gcd_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("derive_d_x_only", .derive_d_x_only, [.bytes, .bytes], [.fe, .fe]),
  ("fourth_root_written_projective", .fourth_root_written_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("fourth_root_written_affine", .fourth_root_written_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("fourth_root_shared_projective", .fourth_root_shared_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("fourth_root_shared_affine", .fourth_root_shared_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("fourth_root_forward_projective", .fourth_root_forward_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("fourth_root_forward_affine", .fourth_root_forward_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("fourth_root_forward_x2_projective", .fourth_root_forward_x2_projective, [.bytes, .bytes, .bytes, .bytes], [.fe, .fe, .fe, .fe, .fe, .fe]),
  ("fourth_root_forward_x2_affine", .fourth_root_forward_x2_affine, [.bytes, .bytes, .bytes, .bytes], [.bytes, .bytes, .bytes, .bytes]),
  ("fourth_root_inverse_in_power_affine", .fourth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("sswu_hash_projective", .sswu_hash_projective, [.wide, .wide], [.fe, .fe, .fe]),
  ("sswu_hash_affine", .sswu_hash_affine, [.wide, .wide], [.bytes, .bytes]),
  ("sswu_hash_serial_projective", .sswu_hash_serial_projective, [.wide, .wide], [.fe, .fe, .fe]),
  ("sswu_hash_serial_affine", .sswu_hash_serial_affine, [.wide, .wide], [.bytes, .bytes]),
  ("sswu_hash_forward_affine", .sswu_hash_forward_affine, [.wide, .wide], [.bytes, .bytes]),
  ("sswu_hash_inverse_in_power_affine", .sswu_hash_inverse_in_power_affine, [.wide, .wide], [.bytes, .bytes]),
  ("sswu_encode_projective", .sswu_encode_projective, [.wide], [.fe, .fe, .fe]),
  ("sswu_encode_affine", .sswu_encode_affine, [.wide], [.bytes, .bytes]),
  ("sswu_encode_inverse_in_power_affine", .sswu_encode_inverse_in_power_affine, [.wide], [.bytes, .bytes]),
  ("total_branch_projective", .total_branch_projective, [.bytes], [.fe, .fe, .fe]),
  ("total_branch_affine", .total_branch_affine, [.bytes], [.bytes, .bytes]),
  ("total_twice_projective", .total_twice_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("total_twice_affine", .total_twice_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("total_twice_serial_projective", .total_twice_serial_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("total_twice_serial_affine", .total_twice_serial_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("two_symbols_projective", .two_symbols_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("two_symbols_affine", .two_symbols_affine, [.bytes, .bytes], [.bytes, .bytes])]

def named384 : List Named := [
  ("sixth_root_projective", .sixth_root_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("sixth_root_affine", .sixth_root_affine, [.bytes, .bytes], [.bytes, .bytes]),
  ("sixth_root_inverse_in_power_affine", .sixth_root_inverse_in_power_affine, [.bytes, .bytes], [.bytes, .bytes])]

def named521 : List Named := [
  ("swiftec_projective", .swiftec_projective, [.bytes, .bytes], [.fe, .fe, .fe]),
  ("swiftec_affine", .swiftec_affine, [.bytes, .bytes], [.bytes, .bytes])]

def powers : List Named := [("pow_p1d4", .pow_p1d4, [.fe], [.fe]),
  ("pow2_p1d4", .pow2_p1d4, [.fe, .fe], [.fe, .fe]),
  ("pow_m3d4", .pow_m3d4, [.fe], [.fe]),
  ("pow2_m3d4", .pow2_m3d4, [.fe, .fe], [.fe, .fe]),
  ("pow_p1d8", .pow_p1d8, [.fe], [.fe]),
  ("pow2_p1d8", .pow2_p1d8, [.fe, .fe], [.fe, .fe]),
  ("pow_m7d8", .pow_m7d8, [.fe], [.fe]),
  ("pow2_m7d8", .pow2_m7d8, [.fe, .fe], [.fe, .fe])]

def listed (B : Build) (info : List (Nat × Key × Sig)) (es : List (Entry Key Cst)) (i o : ℕ) (n : Named) : Bool :=
  es.any fun e => e.key == n.2.1 && e.id == B.names.idxOf s!"p{B.curve}_{n.1}" && e.ins == n.2.2.1 && e.outs == n.2.2.2 &&
    e.mi == e.ins.map (fun _ => i) && e.mo.length == e.outs.length && e.mo.all (· ≤ o) &&
    (info.lookup e.id).map (·.1) == some e.key

variable {p : ℕ} [NeZero p]

/-- A call on operands of magnitude i gives results of magnitude o, and is seen under its key. -/
def Calls' (B : Build) (F : Calls) (M : Fmt (GF p)) (D : Key → Rel (GF p)) (i o : ℕ) (T : List Named) : Prop :=
  ∀ n ∈ T, ∀ x, M.Holds n.2.2.1 (n.2.2.1.map fun _ => i) x 0 →
    M.Holds n.2.2.2 (n.2.2.2.map fun _ => o) (B.own F n.1 x) 0 ∧
      D n.2.1 (M.views n.2.2.1 x 0) (M.views n.2.2.2 (B.own F n.1 x) 0)

theorem zip_le {o : ℕ} : ∀ {mo : List Nat} {ks : List Kind}, mo.length = ks.length → mo.all (· ≤ o) = true →
    (mo.zip (ks.map fun _ => o)).all (fun x => x.1 ≤ x.2) = true
  | [], _, _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | _ :: _, _ :: _, h, a => by
    simp only [List.all_cons, Bool.and_eq_true, List.map_cons, List.zip_cons_cons] at a ⊢
    exact ⟨a.1, zip_le (by simpa using h) a.2⟩

theorem calls_of {B : Build} {F : Calls} {M : Fmt (GF p)} {ps : List (Nat × Key × Sig)} {es : List (Entry Key Cst)} {i o T}
    (hn : ((ps ++ es.map (·.sig)).map (·.2.1)).Nodup) (hb : ∀ e ∈ ps ++ es.map (·.sig), Bounds M (F.fn e.1) e.2.2)
    (h : T.all (listed B (ps ++ es.map (·.sig)) es i o) = true) : Calls' B F M (seen M F (ps ++ es.map (·.sig))) i o T := by
  intro n hT x hx
  obtain ⟨e, he, c⟩ := List.any_eq_true.1 (List.all_eq_true.1 h n hT)
  simp only [Bool.and_eq_true, beq_iff_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := c
  obtain ⟨⟨k, s⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 c8
  have mem := List.mem_append_right ps (List.mem_map_of_mem (f := (·.sig)) he)
  have := eq_of_nodup hn (mem_of_lookup hl) mem rfl
  obtain rfl : s = e.sig.2.2 := congrArg (·.2.2) this
  rw [Build.own, ← c1, ← c2, ← c3, ← c4]
  have m : upTo e.mi e.mo e.mi = some e.mo := by simp [upTo, List.zip_eq_zipWith]
  rw [← c3, ← c5] at hx
  exact ⟨holds_mono (hb _ mem x _ _ hx m) (by simpa using c6) (zip_le c6 c7), _, _, hl, x, _, _, hx, m, rfl, rfl⟩

/-! ## Bytes in words -/

theorem sub_words (b : Bytes) (o k : ℕ) (h : o + k ≤ b.length) : sub (words b) o k = words ((b.drop o).take k) := by
  have := sub_append (words (b.take o)) (words (b.drop o)) k (by simp [words]; omega)
  simp only [words, ← List.map_append, List.take_append_drop, List.length_map, List.length_take,
    Nat.min_eq_left (show o ≤ b.length by omega)] at this
  simpa [words] using this

section
variable {B : Build} {wide : ℕ} {mono : ∀ {i j a}, B.mag i a → i ≤ j → B.mag j a} {Q : Pairs p}
local notation "M" => fmt B wide mono Q

/-- The value of part of an input. -/
def part (b : Bytes) (o k : ℕ) : Val (GF p) := .str ((b.drop o).take k)

theorem input {b : Bytes} : ∀ {ks : List Kind} (o : ℕ), (∀ k ∈ ks, k = .bytes ∨ k = .wide) → o + total (M).width ks ≤ b.length →
    (M).Holds ks (ks.map fun _ => 0) (words b) o
  | [], _, _, _ => trivial
  | k :: ks, o, h, l => by
    simp only [total, List.map_cons, List.sum_cons] at l
    refine ⟨?_, input _ (fun k m => h k (by simp [m])) (by simp only [total]; omega)⟩
    rw [sub_words _ _ _ (by omega)]
    rcases h k (by simp) with rfl | rfl <;> exact isBytes_words _

theorem view_part {k : Kind} (hk : k = .bytes ∨ k = .wide) (b : Bytes) (o) (h : o + (M).width k ≤ b.length) :
    (M).view k (sub (words b) o ((M).width k)) = part b o ((M).width k) := by
  rw [sub_words _ _ _ h]
  rcases hk with rfl | rfl <;> exact congrArg Val.str (octets_words _)

theorem triple_of {y : List W} {j o : ℕ} (e : o = 3 * j * B.n) {T : Triple p} (h : (M).Holds [.fe, .fe, .fe] [8, 8, 8] y o)
    (v : (B.fe p (sub y o B.n), B.fe p (sub y (o + B.n) B.n), B.fe p (sub y (o + B.n + B.n) B.n)) = T) : B.Triple y j T := by
  subst v e
  simp only [Build.Triple, Build.Is, Build.at, and_true, Nat.add_mul, Nat.one_mul, Nat.two_mul, ← Nat.add_assoc]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem affine_of {y : List W} {j o : ℕ} (e : o = 2 * B.L * j) {P : Option (GF p × GF p)} (h : (M).Holds [.bytes, .bytes] [8, 8] y o)
    (v : Writes B.L (.str ((sub y o B.L).map (·.setWidth 8))) (.str ((sub y (o + B.L) B.L).map (·.setWidth 8))) (P.getD (0, 0))) :
    B.Affine y j P := by
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.1 v.1
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 v.2
  refine ⟨a, b, ha, hb, ?_⟩
  rw [ea, eb, ← e, Nat.two_mul, sub, seg_append, words, List.map_append]
  exact (congrArg₂ _ (words_octets h.1) (words_octets h.2.1)).symm

/-! ## The shapes of entries -/

variable {F : Calls} {D : Key → Rel (GF p)} {T : List Named} (R : Calls' B F (fmt B wide mono Q) D 0 8 T) {k : Kind}
  (hk : k = .bytes ∨ k = .wide) (b : Bytes)
include R hk
local notation "n" => Fmt.width (M) k

/-- What a call of an entry on the values `xs` gives. -/
def Gives (B : Build) (F : Calls) (N : Fmt (GF p)) (D : Key → Rel (GF p)) (T : List Named) (ins : List Kind)
    (xs : List (Val (GF p))) (b : Bytes) : Prop :=
  ∀ {f key outs}, (f, key, ins, outs) ∈ T →
    N.Holds outs (outs.map fun _ => 8) (B.own F f (words b)) 0 ∧ D key xs (N.views outs (B.own F f (words b)) 0)

theorem run1 (l : b.length = n) : ∃ x, x.b = b ∧ Gives B F (M) D T [k] [x] b := by
  refine ⟨part b 0 n, by simp [part, Val.str, ← l], fun m => ?_⟩
  have := R _ m (words b) (input 0 (by simpa using hk) (by simp [total]; omega))
  simp only [Fmt.views] at this
  rwa [view_part hk b _ (by omega)] at this

theorem run2 (l : b.length = 2 * n) : ∃ x y, x.b = b.take n ∧ y.b = b.drop n ∧ Gives B F (M) D T [k, k] [x, y] b := by
  refine ⟨part b 0 n, part b n n, rfl, List.take_of_length_le (by simp; omega), fun m => ?_⟩
  have := R _ m (words b) (input 0 (by simpa using hk) (by simp [total]; omega))
  simp only [Fmt.views, Nat.zero_add] at this
  rwa [view_part hk b _ (by omega), view_part hk b _ (by omega)] at this

theorem run4 (c : Bytes) (l : b.length = 2 * n) (l' : c.length = 2 * n) : ∃ x y z t, x.b = b.take n ∧ y.b = b.drop n ∧
    z.b = c.take n ∧ t.b = c.drop n ∧ Gives B F (M) D T [k, k, k, k] [x, y, z, t] (b ++ c) := by
  refine ⟨part (b ++ c) 0 n, part (b ++ c) n n, part (b ++ c) (n + n) n, part (b ++ c) (n + n + n) n,
    List.take_append_of_le_length (by omega), ?_, ?_, ?_, fun m => ?_⟩
  · simp only [part, Val.str]
    rw [List.drop_append_of_le_length (by omega), List.take_left' (by simp; omega)]
  · simp only [part, Val.str]
    rw [List.drop_left' (by omega)]
  · simp only [part, Val.str]
    rw [← List.drop_drop (i := n) (j := n + n), List.drop_left' (by omega), List.take_of_length_le (by simp; omega)]
  · have := R _ m (words (b ++ c)) (input 0 (by simpa using hk) (by simp [total]; omega))
    simp only [Fmt.views, Nat.zero_add] at this
    rwa [view_part hk _ _ (by simp; omega), view_part hk _ _ (by simp; omega), view_part hk _ _ (by simp; omega),
      view_part hk _ _ (by simp; omega)] at this
end

section
variable {B : Build} {wide : ℕ} {mono : ∀ {i j a}, B.mag i a → i ≤ j → B.mag j a} {Q : Pairs p}
  {D : Key → Rel (GF p)} {key : Key} {xs : List (Val (GF p))} {y : List W}
local notation "M" => fmt B wide mono Q

theorem point1 {T} (h : (M).Holds [.fe, .fe, .fe] [8, 8, 8] y 0 ∧ D key xs ((M).views [.fe, .fe, .fe] y 0))
    (c : ∀ a b c, D key xs [a, b, c] → (a.f, b.f, c.f) = T) : B.Triple y 0 T :=
  triple_of (by simp) h.1 (c _ _ _ h.2)

theorem stands1 {P} (h : (M).Holds [.fe, .fe, .fe] [8, 8, 8] y 0 ∧ D key xs ((M).views [.fe, .fe, .fe] y 0))
    (c : ∀ a b c, D key xs [a, b, c] → Stands (a.f, b.f, c.f) P) : B.Projective y 0 P :=
  ⟨_, triple_of (by simp) h.1 rfl, c _ _ _ h.2⟩

theorem point2 {Φ Ψ : Triple p → Prop}
    (h : (M).Holds [.fe, .fe, .fe, .fe, .fe, .fe] [8, 8, 8, 8, 8, 8] y 0 ∧ D key xs ((M).views [.fe, .fe, .fe, .fe, .fe, .fe] y 0))
    (c : ∀ a b c d e f, D key xs [a, b, c, d, e, f] → Φ (a.f, b.f, c.f) ∧ Ψ (d.f, e.f, f.f)) :
    (∃ T, B.Triple y 0 T ∧ Φ T) ∧ ∃ T, B.Triple y 1 T ∧ Ψ T :=
  ⟨⟨_, triple_of (by simp) ⟨h.1.1, h.1.2.1, h.1.2.2.1, trivial⟩ rfl, (c _ _ _ _ _ _ h.2).1⟩,
    _, triple_of (by simp only [Fmt.width, fmt]; omega) h.1.2.2.2 rfl, (c _ _ _ _ _ _ h.2).2⟩

theorem affine1 {P : Option (GF p × GF p)} (h : (M).Holds [.bytes, .bytes] [8, 8] y 0 ∧ D key xs ((M).views [.bytes, .bytes] y 0))
    (c : ∀ a b, D key xs [a, b] → Writes B.L a b (P.getD (0, 0))) : B.Affine y 0 P :=
  affine_of (by simp) h.1 (c _ _ h.2)

theorem affine2 {P P' : Option (GF p × GF p)}
    (h : (M).Holds [.bytes, .bytes, .bytes, .bytes] [8, 8, 8, 8] y 0 ∧ D key xs ((M).views [.bytes, .bytes, .bytes, .bytes] y 0))
    (c : ∀ a b c d, D key xs [a, b, c, d] → Writes B.L a b (P.getD (0, 0)) ∧ Writes B.L c d (P'.getD (0, 0))) :
    B.Affine y 0 P ∧ B.Affine y 1 P' :=
  ⟨affine_of (by simp) ⟨h.1.1, h.1.2.1, trivial⟩ (c _ _ _ _ h.2).1,
    affine_of (by simp only [Fmt.width, fmt]; omega) h.1.2.2 (c _ _ _ _ h.2).2⟩
end

variable [GF.OddPrime p]

/-- All that the proofs on values need of a build. -/
structure Ready (B : Build) (F : Calls) (E : Weierstrass (GF p)) (wide : ℕ) (w : Which) (more : List Named) where
  mono : ∀ {i j a}, B.mag i a → i ≤ j → B.mag j a
  Q : Pairs p
  S : Sem E B.L w
  calls : Calls' B F (fmt B wide mono Q) S.D 0 8 (named ++ more)
  powers : Calls' B F (fmt B wide mono Q) S.D 8 1 powers

variable {B : Build} {F : Calls} {E : Weierstrass (GF p)} {wide : ℕ} {w : Which} {more : List Named} (R : Ready B F E wide w more)

abbrev Ready.Gives := Program.Gives B F (fmt B wide R.mono R.Q) R.S.D (named ++ more)

theorem Ready.two (v : Vector Byte (2 * B.L)) :
    ∃ a b, a.b = v.toList.take B.L ∧ (half a.b, half b.b) = halves (p := p) B.L v ∧ R.Gives [.bytes, .bytes] [a, b] v.toList := by
  obtain ⟨a, b, ha, hb, h⟩ := run2 R.calls (.inl rfl) v.toList (by simp; rfl)
  exact ⟨a, b, ha, by rw [ha, hb]; rfl, h⟩

theorem Ready.four (v u : Vector Byte (2 * B.L)) :
    ∃ a b c d, (half a.b, half b.b) = halves (p := p) B.L v ∧ (half c.b, half d.b) = halves (p := p) B.L u ∧
      R.Gives [.bytes, .bytes, .bytes, .bytes] [a, b, c, d] (v.toList ++ u.toList) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h⟩ := run4 R.calls (.inl rfl) v.toList u.toList (by simp; rfl) (by simp; rfl)
  exact ⟨a, b, c, d, by rw [ha, hb]; rfl, by rw [hc, hd]; rfl, h⟩

theorem regs_eq (κ : Cst → GF p) (ρ : ℕ → Val (GF p)) : ∀ n i, ((List.range' i n).map .r).map (Ref.eval κ ρ) = regs ρ i n
  | 0, _ => rfl
  | n + 1, i => congrArg (ρ i :: ·) (regs_eq κ ρ n (i + 1))

/-- The two entries of a map with a projective result. -/
theorem Ready.map {T f k kp ka ins xs b P} (U : Unfolds R.S.D R.S.κ T) (G : R.Gives ins xs b)
    (core : ∀ {x y z}, R.S.D k xs [x, y, z] → Stands (x.f, y.f, z.f) P) (n : ℕ)
    (ep : T.lookup kp = some ⟨n, [⟨k, (List.range' 0 n).map .r, 3⟩, ⟨.put_point, [.r n, .r (n + 1), .r (n + 2)], 3⟩],
      [.r (n + 3), .r (n + 4), .r (n + 5)]⟩)
    (ea : T.lookup ka = some ⟨n, [⟨k, (List.range' 0 n).map .r, 3⟩, ⟨.point_to_affine, [.r n, .r (n + 1), .r (n + 2)], 2⟩,
      ⟨.put_affine, [.r (n + 3), .r (n + 4)], 2⟩], [.r (n + 5), .r (n + 6)]⟩)
    (mp : (f ++ "_projective", kp, ins, [.fe, .fe, .fe]) ∈ named ++ more)
    (ma : (f ++ "_affine", ka, ins, [.bytes, .bytes]) ∈ named ++ more) : B.Map F f b 0 P := by
  refine ⟨stands1 (G mp) fun _ _ _ h => ?_, affine1 (G ma) fun _ _ h => ?_⟩
  · obtain ⟨ρ, rfl, o, h1, h2, -⟩ := U.at h ep
    obtain ⟨rfl, rfl, rfl, -⟩ := by simpa only [List.map, List.cons.injEq] using o
    rw [regs_eq] at h1
    exact put_point h2 ▸ core h1
  · obtain ⟨ρ, rfl, o, h1, h2, h3, -⟩ := U.at h ea
    obtain ⟨rfl, rfl, -⟩ := by simpa only [List.map, List.cons.injEq] using o
    rw [regs_eq] at h1
    have e : ((ρ (n + 3)).f, (ρ (n + 4)).f) = P.getD (0, 0) :=
      (point_to_affine h2).trans (congrArg (·.getD (0, 0)) (Stands.affine (core h1)))
    exact e ▸ put_affine h3

/-- The entry of a map with an affine result. -/
theorem Ready.direct {T f k ka ins xs b} {P : Option (GF p × GF p)} (U : Unfolds R.S.D R.S.κ T) (G : R.Gives ins xs b)
    (core : ∀ {x y}, R.S.D k xs [x, y] → (x.f, y.f) = P.getD (0, 0)) (n : ℕ)
    (ea : T.lookup ka = some ⟨n, [⟨k, (List.range' 0 n).map .r, 2⟩, ⟨.put_affine, [.r n, .r (n + 1)], 2⟩], [.r (n + 2), .r (n + 3)]⟩)
    (ma : (f, ka, ins, [.bytes, .bytes]) ∈ named ++ more) : B.Affine (B.run F f b) 0 P := by
  refine affine1 (G ma) fun _ _ h => ?_
  obtain ⟨ρ, rfl, o, h1, h2, -⟩ := U.at h ea
  obtain ⟨rfl, rfl, -⟩ := by simpa only [List.map, List.cons.injEq] using o
  rw [regs_eq] at h1
  exact core h1 ▸ put_affine h2

theorem mem_of_key {l : List Named} {n : Named} (h : l.find? (·.2.1 == n.2.1) = some n) : n ∈ l := List.mem_of_find?_eq_some h

macro "listed" : tactic => `(tactic| first
  | exact List.mem_append_left _ (mem_of_key (by decide +kernel)) | exact List.mem_append_right _ (mem_of_key (by decide +kernel)))

end HashToGroup.Program

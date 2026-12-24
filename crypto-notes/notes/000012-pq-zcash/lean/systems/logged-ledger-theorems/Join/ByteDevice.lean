import Join.ByteDigestFormat
import Join.ApprovalProver
import Join.JointApprovalKind
import Ledger.ByteEncoding
/-! The approval device on byte carriers: vectors and columns written at fixed widths, parsers, the Prover, its format. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.Frame
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car ApprovalProof ApprovalProof.Plan
section
variable {α β ι : Type} {a b n : ℕ}
def cat (e : α ↪ Wd a) (f : β ↪ Wd b) : α × β ↪ Wd (a + b) := ⟨fun z => ⟨(e z.1).1 ++ (f z.2).1, by simp⟩, fun z z' h => by
  simpa [Subtype.val_inj, Prod.ext_iff] using List.append_inj (Subtype.mk.inj h) (by simp)⟩
def rep (o : Fin n ≃ ι) (e : α ↪ Wd a) : (ι → α) ↪ Wd (n * a) :=
  ⟨fun v => ⟨((List.ofFn fun i => e (v (o i))).map (·.1)).flatten, by rw [List.length_flatten, widths _ _ wd_len]; simp⟩,
    fun v v' h => funext fun i => e.injective (by
      simpa using congrFun (List.ofFn_injective (List.map_injective_iff.2 Subtype.val_injective (List.eq_iff_flatten_eq.2
        ⟨Subtype.mk.inj h, by simp only [widths _ _ wd_len, List.length_ofFn]⟩))) (o.symm i))⟩
def gapz (e : α ↪ Wd a) (z : ℕ) : α ↪ Wd (a + z) := ⟨fun x => ⟨(e x).1 ++ zero z, by simp⟩, fun _ _ h =>
  e.injective (Subtype.ext (List.append_cancel_right (Subtype.mk.inj h)))⟩
noncomputable def parse [Nonempty α] (e : α ↪ Wd a) : Str → α := Function.invFun fun x => (e x).1
theorem parse_eq [Nonempty α] (e : α ↪ Wd a) (x) : parse e (e x).1 = x :=
  Function.leftInverse_invFun (Subtype.val_injective.comp e.injective) x
end
variable {E B L Gc Gs Cs Sp A : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {r : Row} [NeZero r.S] [NeZero r.P]
  (p : Plan E B L Gc Gs Cs Sp A r) {m a : ℕ} [NeZero a]
/-- Symbols of 2 and 16 bytes, the order of parts and of rows, zeros after R. -/
structure Ser where
  sB : B ↪ Wd 2
  sL : L ↪ Wd 16
  oP : Fin (34 * r.s) ≃ ApprovalProof.Cl (Fin 2) (ApprovalProof.Fr B) × Fin r.s
  oC : Fin (r.η + p.w) ≃ Fin r.η ⊕ Rw (Fin p.nr) (Fin 8)
  z : ℕ
namespace Ser
variable {p} (σ : Ser p)
abbrev l2 (r : Row) (z : ℕ) := (r.d + 1) * (r.η * 2) + z + (34 * r.s * 16 + (r.s * 16 + (r.s * 16 + (2 * r.s - 1) * 16)))
/-- R (i outer), zeros, parts, e, f, the values of H. -/
def m2 : V2 B L r ↪ Wd (l2 r σ.z) := cat (gapz (rep (.refl _) (rep (.refl _) σ.sB)) σ.z)
  (cat (rep σ.oP σ.sL) (cat (rep (.refl _) σ.sL) (cat (rep (.refl _) σ.sL) (rep (.refl _) σ.sL))))
def m3 : p.V3 ↪ Wd ((r.d + 2 ^ p.ka + 1) * 16) := rep (.refl _) σ.sL
def col : p.Cm ↪ Wd ((r.η + p.w) * 2) := (Equiv.sumArrowEquivProdArrow _ _ _).symm.toEmbedding.trans (rep σ.oC σ.sB)
variable {C : Car} (Q : p.Reading a m C.Hd (bytes C).Port Unit Unit C.Chal)
/-- Q with the parsers of these bytes. -/
noncomputable def reading : p.Reading a m C.Hd (bytes C).Port (bytes C).Msg Str C.Chal :=
  { Q with col := parse σ.col, rd2 := fun b => parse σ.m2 (b.1.1.drop 32), rd3 := fun b => parse σ.m3 (b.1.1.drop 32) }
end Ser
instance (n : ℕ) : Nonempty (Wd n) := ⟨⟨zero n, zero_len _⟩⟩

variable {p} {C : Car} (σ : Ser p) (Q : p.Reading a m C.Hd (bytes C).Port Unit Unit C.Chal) (R : Kit (bytes C)) (Y : Wire (bytes C))
/-- Node j at height k of the column tree. -/
def tree (id : C.Ty) (lv : ℕ → Wd 64) : ℕ → ℕ → Wd 64
  | 0, j => lv j
  | k + 1, j => R.h (Y.encNode id k (tree id lv k (2 * j), tree id lv k (2 * j + 1)))
/-- The siblings climb from leaf j to the node above it. -/
theorem tree_climb (id : C.Ty) (lv : ℕ → Wd 64) : ∀ n k j, climbH R.h (Y.encNode id) k (tree R Y id lv k j) j
    ((List.range n).map fun i => tree R Y id lv (k + i) (j / 2 ^ i ^^^ 1)) = tree R Y id lv (k + n) (j / 2 ^ n)
  | 0, _, _ => by simp [climbH]
  | n + 1, k, j => by
    have e : R.h (Y.encNode id k (kids j (tree R Y id lv k j) (tree R Y id lv k (j ^^^ 1)))) = tree R Y id lv (k + 1) (j / 2) := by
      rw [tree, kids]
      split_ifs with h
      · rw [Nat.xor_one_of_even (Nat.even_iff.2 h), show 2 * (j / 2) = j by omega]
      · rw [Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega)), show 2 * (j / 2) + 1 = j by omega, show 2 * (j / 2) = j - 1 by omega]
    have := tree_climb id lv n (k + 1) (j / 2)
    simp only [Nat.div_div_eq_div_mul, ← pow_succ', Nat.add_right_comm k 1] at this
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, climbH, pow_zero, Nat.div_one]
    exact (congrArg (climbH R.h _ _ · _ _) e).trans this
/-- The approval type id of a framed kit, and requests with header and pc. -/
structure Press {K K' O : Type} [Fintype O] {Z : Circ E L (Cs × Bool) Gc m} (P : Z.Block K (Fin m)) (F : Z.Block K' O)
    (wit : (K → E) → (K' → E) → C.Wit) where
  id : C.Ty
  kind : R.kind id = .inl (p.ap (S := bytes C) P F Q.Yf (σ.reading Q).col Q.w1 Q.w2 Q.w3 (σ.reading Q).mR (σ.reading Q).my
    (σ.reading Q).mT (σ.reading Q).mW wit).lf
  plain : ∀ i, R.b id i = 0
  c0 : C.Sl
  one : ∀ nv, R.pick id nv = c0
  Req : Type
  [fin : Fintype Req]
  x : Req → C.Hd
  pc : Req → Wd 112
  cl : (bytes C).T → C.Cl
  raw : Y.pt = .refl _ ∧ Y.rt = .refl _ ∧ Y.msg = .refl _
  sizes : Y.node id = false ∧ Y.lO id = 0 ∧ Y.lI id = 112 ∧ Y.lC id = r.S * 64 ∧ Y.dep id = 0 ∧ Y.plc id (some c0) = 0 ∧
    Y.lM id 0 = 32 + Ser.l2 r σ.z ∧ Y.lM id 1 = 32 + (r.d + 2 ^ p.ka + 1) * 16
namespace Press
variable {σ Q R Y} {K K' O : Type} [Fintype O] {Z : Circ E L (Cs × Bool) Gc m} {P : Z.Block K (Fin m)} {F : Z.Block K' O} {wit}
  (U : Press σ Q R Y P F wit)
noncomputable def device : Device (S := (framed R Y).sys) (σ.reading Q) where
  id := U.id
  leaf := by simp [Kit.leaf, U.kind]
  plain := U.plain
  last := by simp only [U.kind, Sum.elim_inl]
  pos := by simp only [U.kind, Sum.elim_inl]; rfl
  Req := U.Req
  Key := Wd 32
  finQ := U.fin
  sl := Law.uniform _
  kl := Law.uniform _
  col s c := Y.encLeaf U.id (s, c)
  root e κ lv := ((κ.1 ++ (Y.nx (U.x e)).1, Y.g U.id (U.x e), 0), (rep (.refl (Fin r.S)) (.refl _) fun j =>
    tree R Y U.id (fun i => if h : i < R.ℓ U.id then lv ⟨i, h⟩ else ⟨zero 64, zero_len _⟩) (R.depth U.id) j).1, 0, [])
  cl := U.cl
  x := U.x
  y e := ([], (U.pc e).1, some U.c0)
  wr2 e v := (((Y.nx (U.x e)).1 ++ (σ.m2 v).1, 0), 0, [])
  wr3 e v := (((Y.nx (U.x e)).1 ++ (σ.m3 v).1, 0), 0, [])
  cw c := (σ.col c).1
  rd2 _ v := (congrArg (parse σ.m2) (List.drop_left' (wd_len _))).trans (parse_eq _ v)
  rd3 _ v := (congrArg (parse σ.m3) (List.drop_left' (wd_len _))).trans (parse_eq _ v)
  rdc := parse_eq _
/-- What the device or the simulator writes has the shape that Check tests. -/
theorem shape (e) (κ : Wd 32) (lv v w) : Y.Shape U.id (U.x e) (some U.c0)
    (.next (.next (.first (U.device.y e) (U.device.root e κ lv)) (U.device.wr2 e v)) (U.device.wr3 e w)) := by
  simp [Wire.Shape, Wire.At, device, U.raw, U.sizes, round]
/-- The fields one and fit of World. -/
theorem world : (∀ nv nv', (framed R Y).sys.pick U.device.prover.id nv = (framed R Y).sys.pick U.device.prover.id nv') ∧
    ∀ e κ lv nv, (Wire.fmt (S := (framed R Y).sys) Y).fit U.device.prover.id (some ((framed R Y).sys.pick U.device.prover.id nv))
      (.first (U.device.prover.y e) (U.device.prover.root e κ lv)) :=
  ⟨fun nv nv' => (U.one nv).trans (U.one nv').symm, fun e κ lv nv => Wire.fit (S := (framed R Y).sys) Y (fun _ _ => rfl) _
    ((congrArg (fun c => Y.Shape U.id (U.x e) (some c) _) (U.one nv)).mpr (U.shape e κ lv 0 0).1.1)⟩
/-- With Device.complete and Device.sim_passes: the system's V accepts device and simulator. -/
theorem acc {e κ lv v w ρ0 ρ1 ρ2 f} {s0 s1 : (bytes C).Step} {cl nv} (e0 : s0.ρ = ρ0) (e1 : s1.ρ = ρ1)
    (h : (σ.reading Q).Acc (U.x e) (U.device.y e) ρ0 ρ1 ρ2 f (U.device.wr2 e v) (U.device.wr3 e w)) (τ)
    (hτ : τ = .next (.next (.first (U.device.y e) (U.device.root e κ lv)) (U.device.wr2 e v)) (U.device.wr3 e w))
    (more : R.fmt U.id (U.x e) τ [s1, s0] cl nv ρ2) : (framed R Y).sys.V ⟨U.id, U.x e, τ, f, [s1, s0], cl⟩ nv ρ2 := by
  subst hτ e0 e1
  refine ⟨⟨?_, more⟩, by simp only [U.kind, Sum.elim_inl]; exact h⟩
  exact (congrArg (Y.Shape U.id (U.x e) · _) ((ite_eq_left U.device.leaf).trans (congrArg some (U.one nv)))).mpr (U.shape e κ lv v w)
/-- The body: messages, columns f, salts, the siblings of the tree over the leaves lv. -/
noncomputable def body (e : U.Req) (κ : Wd 32) (lv : Fin (R.ℓ U.id) → Wd 64) (v : V2 B L r) (w : p.V3) (f : ℕ → Str) (sa : ℕ → Wd 32) : (bytes C).Body :=
  ⟨U.device.y e, U.device.root e κ lv, fun i => if i ≤ 1 then U.device.wr2 e v else U.device.wr3 e w, f, sa, fun j =>
    (List.range (R.depth U.id)).map fun i => tree R Y U.id (fun i => if h : i < R.ℓ U.id then lv ⟨i, h⟩ else ⟨zero 64, zero_len _⟩)
      (0 + i) (j / 2 ^ i ^^^ 1)⟩
/-- The whole Check of the system passes, if opened leaves are true; unopened leaves are any words. -/
theorem check (sz : r.S * r.P ≤ R.ℓ U.id ∧ r.P = 2 ^ R.depth U.id) (cap : ∀ (t : Fin r.S → Wd 64) k l i (j : Fin r.S),
      i / r.P = j → R.cap U.id (k, (rep (.refl _) (.refl _) t).1, l) i = t j) {e κ lv v w f sa} {st : ℕ → (bytes C).Step} {nv}
    (h : (σ.reading Q).Acc (U.x e) (U.device.y e) (st 0).ρ (st 1).ρ (st 2).ρ f (U.device.wr2 e v) (U.device.wr3 e w))
    (d : ∀ i ≤ 2, (st i).d = Y.D R.h U.id ((U.body e κ lv v w f sa).τ i))
    (leaves : ∀ i : Fin (R.ℓ U.id), i.1 ∈ (σ.reading Q).three.pos (st 2).ρ → lv i = R.h (Y.encLeaf U.id (sa i, f i)))
    (more : R.fmt U.id (U.x e) ((U.body e κ lv v w f sa).τ 2) [st 1, st 0] (st 2).cl nv (st 2).ρ) :
    (framed R Y).sys.Check ⟨U.id, U.x e, st, nv⟩ (U.body e κ lv v w f sa) := by
  have l : (framed R Y).sys.last U.id = 2 := U.device.last
  have q : (framed R Y).sys.pos U.id = _ := U.device.pos
  refine ⟨fun i hi => d i (hi.trans_eq l), fun i hi => ⟨by simp [body], ?_⟩, ?_⟩
  · rw [Sys.rpos, l, q] at hi
    have lt : i < r.S * r.P := by obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hi; exact p.ix_ok.2 _
    have := tree_climb R Y U.id (fun i => if h : i < R.ℓ U.id then lv ⟨i, h⟩ else ⟨zero 64, zero_len _⟩) (R.depth U.id) 0 i
    rw [← sz.2, tree, dite_eq_left (lt.trans_le sz.1), leaves ⟨i, _⟩ hi, Nat.zero_add (R.depth U.id)] at this
    exact this.trans (cap (fun j => tree R Y U.id _ _ j) _ _ i ⟨i / r.P, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ rfl).symm
  · rw [Sys.Accepts, l]
    exact U.acc rfl rfl h _ rfl more
end Press
end LoggedLedger.Frame

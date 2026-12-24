import Vrf.Hash.Clock.Proof.Chains
/-! The owner's values by name, and the points that give them. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Function
variable {s : Shape} {Msg : Type}

theorem ofNat_val {n k : ℕ} [NeZero n] (h : k < n) : (Fin.ofNat n k : ℕ) = k := Nat.mod_eq_of_lt h
namespace Shape
variable (s)
abbrev R := 2 ^ (s.h - s.a)
theorem keys : s.R * s.m = 2 ^ s.h := by rw [← pow_add, Nat.sub_add_cancel s.ha.2]
theorem m_pos : 0 < s.m := Nat.two_pow_pos _
theorem R_pos : 0 < s.R := Nat.two_pow_pos _
variable {s}
theorem run_lt (k : s.Key) : k / s.m < s.R := Nat.div_lt_of_lt_mul (by rw [mul_comm, s.keys]; exact k.2)
theorem key_val {k : ℕ} (h : k < s.R) (o : Fin s.m) : (s.key k o : ℕ) = k * s.m + o :=
  ofNat_val (by rw [← s.keys]; nlinarith [o.2])
theorem key_run {k : ℕ} (h : k < s.R) (o : Fin s.m) : s.key k o / s.m = k := by
  rw [key_val h, mul_comm, Nat.mul_add_div s.m_pos, Nat.div_eq_of_lt o.2, add_zero]
theorem key_o {k : ℕ} (h : k < s.R) (o : Fin s.m) : Fin.ofNat s.m (s.key k o) = o :=
  Fin.ext (by rw [key_val h]; simp [Nat.mod_eq_of_lt o.2])
theorem key_self (k : s.Key) : s.key (k / s.m) (.ofNat _ k) = k := Fin.ext (by
  rw [key_val (run_lt k)]; exact Nat.div_add_mod' ..)
theorem slot_run {t : ℕ} (h : t < s.N) : t / s.w < s.R := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
end Shape
open Shape

variable (s) in
inductive Name
  | seed (k : Fin (s.R + 1)) | ks (k : s.Key) | chain (k : s.Key) (i : Fin s.c.v) (j : Fin s.c.L) | clock (k : s.Key) (j : Fin s.w)
  | leaf (k : s.Key) | node (a : s.Key)
def Name.code : Name s → Fin (s.R + 1) ⊕ s.Key ⊕ s.Key × Fin s.c.v × Fin s.c.L ⊕ s.Key × Fin s.w ⊕ s.Key ⊕ s.Key
  | .seed k => .inl k | .ks k => .inr (.inl k) | .chain k i j => .inr (.inr (.inl (k, i, j)))
  | .clock k j => .inr (.inr (.inr (.inl (k, j)))) | .leaf k => .inr (.inr (.inr (.inr (.inl k))))
  | .node k => .inr (.inr (.inr (.inr (.inr k))))
theorem Name.code_inj : Injective (Name.code (s := s)) := by rintro (_|_|_|_|_|_) (_|_|_|_|_|_) <;> simp [Name.code]
instance : Finite (Name s) := .of_injective _ Name.code_inj
theorem Name.card : Nat.card (Name s) ≤ 2 ^ 128 := by
  refine (Nat.card_le_card_of_injective _ Name.code_inj).trans ?_
  have a : 2 ^ s.h ≤ 2 ^ 27 := Nat.pow_le_pow_right two_pos s.hg.2
  have b : s.R ≤ 2 ^ 27 := Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans s.hg.2)
  have c := Nat.mul_le_mul a s.hw.2
  have d := Nat.mul_le_mul a (Nat.mul_le_mul s.c.hv.1 s.c.L_le)
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
  omega
instance [Finite Msg] : Finite (Point s Msg) := by
  let f : Point s Msg → Fin 9 × Node × Fin s.m × Fin s.c.v × s.Key × Fin s.c.L × Fin s.w × Half × Half × Fin s.N ×
      Option Msg × Fin s.tries × (Fin s.c.v → Half)
    | .next x => (0, x, 0, 0, 0, 0, 0, 0, 0, 0, none, 0, 0)
    | .seed x o => (1, x, o, 0, 0, 0, 0, 0, 0, 0, none, 0, 0)
    | .clock x o => (2, x, o, 0, 0, 0, 0, 0, 0, 0, none, 0, 0)
    | .start x i => (3, x, 0, i, 0, 0, 0, 0, 0, 0, none, 0, 0)
    | .step k i j x => (4, 0, 0, i, k, j, 0, x, 0, 0, none, 0, 0)
    | .tick k j x => (5, 0, 0, 0, k, 0, j, x, 0, 0, none, 0, 0)
    | .digest k r t m c => (6, 0, 0, 0, k, 0, 0, r, 0, t, some m, c, 0)
    | .leaf k v r => (7, 0, 0, 0, k, 0, 0, r, 0, 0, none, 0, v)
    | .node a l r => (8, 0, 0, 0, a, 0, 0, l, r, 0, none, 0, 0)
  refine .of_injective f ?_
  rintro (_|_|_|_|_|_|_|_|_) (_|_|_|_|_|_|_|_|_) <;> simp +contextual [f]

variable (y : Name s → Node)
def sd (k : ℕ) : Node := y (.seed (.ofNat _ k))
def ch (k : s.Key) (i : Fin s.c.v) (j : ℕ) : Half := cut 16 (y (.chain k i (.ofNat _ j)))
def ck (k : s.Key) (j : ℕ) : Half := cut 16 (y (.clock k (.ofNat _ j)))
/-- The node or leaf at the address b. -/
def place (b : ℕ) : Name s := if b < 2 ^ s.h then .node (.ofNat _ b) else .leaf (.ofNat _ b)
def tv (b : ℕ) : Half := cut 16 (y (place b))
/-- The point whose hash is the value z. The first seed has a point of its own. -/
def pt : Name s → Point s Msg ⊕ Name s
  | .seed k => if k.1 = 0 then .inr (.seed k) else .inl (.next (sd y (k - 1)))
  | .ks k => .inl (.seed (sd y (k / s.m)) (.ofNat _ k))
  | .chain k i j => .inl (if j.1 = 0 then .start (y (.ks k)) i else .step k i (.ofNat _ (j - 1)) (ch y k i (j - 1)))
  | .clock k j => .inl (if j.1 = 0 then .clock (sd y (k / s.m)) (.ofNat _ k) else .tick k (.ofNat _ (j - 1)) (ck y k (j - 1)))
  | .leaf k => .inl (.leaf k (fun i => ch y k i s.c.top) (ck y k (s.w - 1)))
  | .node a => if a.1 = 0 then .inr (.node a) else .inl (.node a (tv y (2 * a)) (tv y (2 * a + 1)))
/-- The values inside the point of z. -/
def Ins : Name s → Name s → Prop
  | .seed k, z => k.1 ≠ 0 ∧ z = .seed (.ofNat _ (k - 1))
  | .ks k, z => z = .seed (.ofNat _ (k / s.m))
  | .chain k i j, z => z = if j.1 = 0 then .ks k else .chain k i (.ofNat _ (j - 1))
  | .clock k j, z => z = if j.1 = 0 then .seed (.ofNat _ (k / s.m)) else .clock k (.ofNat _ (j - 1))
  | .leaf k, z => z = .clock k (.ofNat _ (s.w - 1)) ∨ ∃ i, z = .chain k i (.ofNat _ s.c.top)
  | .node a, z => a.1 ≠ 0 ∧ (z = place (2 * a) ∨ z = place (2 * a + 1))
variable {y}
theorem pt_congr {y' : Name s → Node} {z} (h : ∀ z', Ins z z' → y z' = y' z') : pt (Msg := Msg) y z = pt y' z := by
  cases z <;> simp only [pt, Ins, sd, ch, ck, tv] at h ⊢
  · split_ifs with e; · rfl
    rw [h _ ⟨e, rfl⟩]
  · rw [h _ rfl]
  · split_ifs at h ⊢ <;> rw [h _ rfl]
  · split_ifs at h ⊢ <;> rw [h _ rfl]
  · rw [h _ (.inl rfl)]; simp only [fun i => h _ (.inr ⟨i, rfl⟩)]
  · split_ifs with e; · rfl
    rw [h _ ⟨e, .inl rfl⟩, h _ ⟨e, .inr rfl⟩]
def rank : Name s → ℕ
  | .seed k => k | .ks _ => s.R + 1 | .chain _ _ j => s.R + 2 + j | .clock _ j => s.R + 2 + j
  | .leaf _ => s.R + 65538 + s.w | .node a => s.R + 65539 + s.w + 2 ^ s.h - a
theorem rank_lt {z z' : Name s} (h : Ins z z') : rank z' < rank z := by
  have t : ∀ (a : s.Key) (b : ℕ), a < b → rank (place (s := s) b) < rank (.node a) := fun a b l => by
    have := a.2
    unfold place; split_ifs with e <;> simp only [rank]
    · rw [ofNat_val e]; omega
    · omega
  have md : ∀ a b : ℕ, a % b ≤ a := Nat.mod_le
  cases z with
  | seed k => obtain ⟨e, rfl⟩ := h; have := md (k - 1) (s.R + 1); simp only [rank, Fin.val_ofNat]; omega
  | ks k => subst h; exact (Fin.ofNat (s.R + 1) _).2
  | chain k i j => subst h; have := md (j - 1) s.c.L; split_ifs <;> simp only [rank, Fin.val_ofNat] <;> omega
  | clock k j =>
    subst h; have := md (j - 1) s.w; have := (Fin.ofNat (s.R + 1) (k / s.m)).2
    split_ifs <;> simp only [rank] <;> [skip; rw [Fin.val_ofNat]] <;> omega
  | leaf k =>
    rcases h with rfl | ⟨i, rfl⟩
    · have := (Fin.ofNat s.w (s.w - 1)).2; simp only [rank]; omega
    · have := s.c.L_le; have := s.c.top_lt; simp only [rank, s.c.top_val]; omega
  | node a => obtain ⟨e, rfl | rfl⟩ := h <;> exact t _ _ (by omega)
theorem solves (H : Point s Msg ⊕ Name s → Node) : ∃! y, H ∘ pt y = y :=
  Ahead.solves pt rank (fun _ _ _ h => pt_congr fun _ i => h _ (rank_lt i)) H

/-- The values y are those of the hash g. -/
def Holds (g : Point s Msg → Node) (y : Name s → Node) : Prop := ∀ z p, pt y z = .inl p → g p = y z
theorem holds_of {H : Point s Msg ⊕ Name s → Node} (h : H ∘ pt y = y) : Holds (H ∘ .inl) y := fun z p e => by
  rw [← congrFun h z, comp_apply, comp_apply, e]
theorem exists_holds (g : Point s Msg → Node) (x : Node) : ∃ y, Holds g y ∧ sd y 0 = x := by
  obtain ⟨y, h, -⟩ := solves (Sum.elim g fun _ => x)
  exact ⟨y, holds_of h, (congrFun h _).symm⟩
namespace Holds
variable {g : Point s Msg → Node} (h : Holds g y)
include h
theorem next {k : ℕ} (l : k < s.R) : g (.next (sd y k)) = sd y (k + 1) :=
  h _ _ (by simp only [pt, ofNat_val (Nat.succ_lt_succ l)]; rfl)
theorem seed {k : ℕ} (l : k < s.R) (o) : g (.seed (sd y k) o) = y (.ks (s.key k o)) :=
  h _ _ (by simp only [pt, key_run l, key_o l])
theorem clock {k : ℕ} (l : k < s.R) (o) : cut 16 (g (.clock (sd y k) o)) = ck y (s.key k o) 0 :=
  congrArg (cut 16 ·) (h _ _ (by simp only [pt, key_run l, key_o l, ofNat_val s.hw.1, if_true]))
theorem start (k i) : cut 16 (g (.start (y (.ks k)) i)) = ch y k i 0 := congrArg (cut 16 ·) (h _ _ rfl)
theorem step (k i) {j : ℕ} (l : j < s.c.top) : cut 16 (g (.step k i (.ofNat _ j) (ch y k i j))) = ch y k i (j + 1) :=
  congrArg (cut 16 ·) (h _ _ (by simp only [pt, ofNat_val (show j + 1 < s.c.L from Nat.lt_sub_iff_add_lt.1 l)]; rfl))
theorem tick (k) {j : ℕ} (l : j + 1 < s.w) : cut 16 (g (.tick k (.ofNat _ j) (ck y k j))) = ck y k (j + 1) :=
  congrArg (cut 16 ·) (h _ _ (by simp only [pt, ofNat_val l]; rfl))
theorem leaf (k) : g (.leaf k (fun i => ch y k i s.c.top) (ck y k (s.w - 1))) = y (.leaf k) := h _ _ rfl
theorem node {a : ℕ} (p : 0 < a) (l : a < 2 ^ s.h) : cut 16 (g (.node (.ofNat _ a) (tv y (2 * a)) (tv y (2 * a + 1)))) = tv y a := by
  rw [tv.eq_1 y a, place, if_pos l]; exact congrArg (cut 16 ·) (h _ _ (by simp only [pt, ofNat_val l, p.ne', if_false]))
end Holds
end Vrf.Hash.Clock

import TowerProofs.ShortTowerLanes
import TowerProofs.OracleAllImages
import TowerBytes.ImagePin
/-! G ideal for all images: any family of towers that pass their tests, each named by its bytes; the validator computes FD by calls of the same G. One event, one bound. -/
open Classical
namespace TowerProofs.GSeal
open Rows TowerField AllImagesLog
/-- the formats N under the digest d -/
@[reducible] def FStmt.at (N : FStmt) (h : ∀ x y r, (N.sid x r).cv = (N.sid y r).cv) (d : D) : FStmt :=
  { N with sid x r := { N.sid x r with cv := d }, inj x y r e := N.inj x y r (congrArg₂ (fun (z : In) c => ({ z with cv := c } : In)) e (h x y r) :) }
theorem Ex.of_at {B N h d x α p st ci pe rts nr} {a : α} (e : Ex B (FStmt.at N h d) x p st ci pe rts nr a) : Ex B N x p st ci pe rts nr a := by
  induction e with
  | ret n => exact .ret n
  | send m l _ i => exact .send m l i
  | stm m l _ i => exact .stm m l i
  | commit a b c d _ i => exact .commit a b c d i
  | coin a b c d e _ i => exact .coin a b c d e i
  | rds a _ i => exact .rds a i
  | read a b c d e f g _ i => exact .read a b c d e f g i
namespace ImagePinning
variable (n : ℕ) (b : ByteArray)
def lz : ℕ → ℕ → List K
  | 0, i => (d32 b (96 * i)).l ++ ((d32 b (96 * i + 32)).l ++ (d32 b (96 * i + 64)).l)
  | h + 1, i => lz h (2 * i) ++ if (2 * i + 1) * 2 ^ h < n then lz h (2 * i + 1) else []
def q7 (h i : ℕ) (c x y : D) (k : D → P) : P := let z := nd (tg 7 0 h 0 0 i) c x y; gd (kind z = 7 ∧ tree z = 0 ∧ ht z = h ∧ ix z = i) <| .ask z fun y => k y.lo
def imgP : ℕ → ℕ → (D → P) → P
  | 0, i, k => q7 0 i (d32 b (96 * i)) (d32 b (96 * i + 32)) (d32 b (96 * i + 64)) k
  | h + 1, i, k => imgP h (2 * i) fun x => if (2 * i + 1) * 2 ^ h < n then imgP h (2 * i + 1) fun y => q7 (h + 1) i z4 x y k else q7 (h + 1) i z4 x z4 k
def fi (r : D) : In := nd 8 r ⟨.ofNat 64 b.size, 0, 0, 0⟩ z4
/-- open the image by calls, go on with FD -/
def fdP (k : D → P) : P := let n := (b.size + 95) / 96; imgP n b (ReferenceVerifier.lg n) 0 fun r => .ask (fi b r) fun y => k y.lo
variable {n b}
theorem gd_t {B c} [Decidable c] {p} (h : (gd c p).Runs B true) : c ∧ p.Runs B true := by unfold gd at h; split at h; exacts [⟨‹_›, h⟩, by cases h]
theorem lz_len (c) : ∀ h i, (lz n b h i).length = (lz n c h i).length ∧ 0 < (lz n b h i).length ∧ (lz n b h i).length ≤ 12 * 2 ^ h ∧ ((i + 1) * 2 ^ h ≤ n → (lz n b h i).length = 12 * 2 ^ h)
  | 0, _ => by simp [lz, D.l]
  | h + 1, i => by
    have a := lz_len c h (2 * i); have e := lz_len c h (2 * i + 1); have := Nat.two_pow_pos h
    simp only [lz, List.length_append, pow_succ, add_mul, mul_assoc, ← mul_assoc i, mul_comm _ 2, mul_left_comm i 2] at *; split <;> simp <;> omega
theorem imgP_ok {B} : ∀ h i k, (imgP n b h i k).Runs B true → ∃ d, L7 B h i (lz n b h i) d ∧ (k d).Runs B true
  | 0, _, _, r => by obtain ⟨⟨a, c, d, e⟩, r⟩ := gd_t r; cases r with | ask m r => exact ⟨_, by have := L7.leaf a c d m; rwa [e] at this, r⟩
  | h + 1, i, _, r => by
    obtain ⟨x, t, r⟩ := imgP_ok h _ _ r; rw [lz]; split at r
    · rename_i g; rw [if_pos g]; obtain ⟨y, u, r⟩ := imgP_ok h _ _ r; obtain ⟨⟨a, c, d, e⟩, r⟩ := gd_t r
      cases r with | ask m r => exact ⟨_, by have := L7.two a c d m ((lz_len b h (2 * i)).2.2.2 g.le) (List.length_pos_iff.mp (lz_len b h (2 * i + 1)).2.1) (by rwa [e]) (by rwa [e]); rwa [e] at this, r⟩
    · obtain ⟨⟨a, c, d, e⟩, r⟩ := gd_t r
      cases r with | ask m r => exact ⟨_, by have := L7.one a c d m (lz_len b h _).2.2.1 (e.symm ▸ t); rwa [e, ← List.append_nil (lz ..), ← if_neg ‹_› (e := [])] at this, r⟩
theorem imgP_run {G} : ∀ h i k, (imgP n b h i k).run G = true → (k (img G n b h i)).run G = true := by
  have q : ∀ h i c x y k, (q7 h i c x y k).run G = true → (k (G (nd (tg 7 0 h 0 0 i) c x y)).lo).run G = true := fun h i c x y k r => by simp only [q7, gd] at r; split at r; exacts [r, by cases r]
  intro h; induction h with
  | zero => exact fun _ _ => q _ _ _ _ _ _
  | succ h ih => intro i k r; have := ih _ _ r; rw [img]; split at this; exacts [by rw [if_pos ‹_›]; exact q _ _ _ _ _ _ (ih _ _ this), by rw [if_neg ‹_›]; exact q _ _ _ _ _ _ this]
/-- under a function G the digest is the one computed from the bytes -/
theorem fdP_run {G k} (h : (fdP b k).run G = true) : (k (fdOf G b)).run G = true := imgP_run _ _ _ h
theorem lz_inj {c} : ∀ h i, lz n b h i = lz n c h i → ∀ j, i * 2 ^ h ≤ j / 96 → j / 96 < (i + 1) * 2 ^ h → j / 96 < n → b.get! j = c.get! j
  | 0, i, e, j, u, v, _ => by
    have dl : ∀ {x y : D}, x.l = y.l → x = y := by rintro ⟨⟩ ⟨⟩ e; simpa [D.l] using e
    have e1 := List.append_inj e rfl; have e2 := List.append_inj e1.2 rfl
    have a := And.intro (d32_inj (dl e1.1) j) (And.intro (d32_inj (dl e2.1) j) (d32_inj (dl e2.2) j))
    by_contra n; simp only [n, imp_false] at a; omega
  | h + 1, i, e, j, u, v, w => by
    have := List.append_inj e (lz_len c h _).1
    by_cases l : j / 96 < (2 * i + 1) * 2 ^ h
    · exact lz_inj h _ this.1 j (by rwa [pow_succ', ← mul_assoc, mul_comm i] at u) l w
    · rw [if_pos (by omega), if_pos (by omega)] at this
      exact lz_inj h _ this.2 j (by omega) (by rwa [pow_succ', ← mul_assoc, mul_comm _ 2] at v) w
end ImagePinning
end TowerProofs.GSeal
namespace TowerProofs.SliceQuantum
open GSeal GSeal.ImagePinning AllImagesLog ReferenceVerifier SlotProgramsModel
structure Fam where
  ι : Type
  m : ι → ByteArray
  inj : Function.Injective m
  sz : ∀ i, (m i).size < 2 ^ 64
  t : ι → TLanes
  s : ∀ i, Fin (t i).m → GS
  ok : ∀ i, (t i).OkLink (s i)
  one : ∀ i j k, ((t i).gd j).fd = ((t i).gd k).fd
namespace Fam
variable (F : Fam)
@[reducible] def M : FM where
  ι := F.ι
  N i := (F.t i).Nq
  img i := let n := ((F.m i).size + 95) / 96; lz n (F.m i) (lg n) 0
  ih i := lg (((F.m i).size + 95) / 96)
  fi i := fi (F.m i)
  fi0 _ _ := ⟨rfl, rfl⟩
  cv i x y _ := F.one i x.i y.i
  inj i j r e := by
    have z : (F.m i).size = (F.m j).size := by have := congrArg (·.m0.a.toNat) e; have := F.sz i; have := F.sz j; simp only [fi, nd, BitVec.toNat_ofNat] at *; omega
    refine ⟨by rw [z], by rw [z]; exact (lz_len _ _ _).1, fun e => F.inj (ByteArray.ext (Array.ext z fun k u v => ?_))⟩
    have w : k / 96 < ((F.m i).size + 95) / 96 := by have : k < (F.m i).size := u; omega
    rw [← z] at e
    have := lz_inj _ _ e k (by omega) (by have := le_lg (((F.m i).size + 95) / 96); omega) w
    generalize F.m i = b, F.m j = c at *; cases b; cases c; simpa [ByteArray.get!, u, v] using this
/-- PassLanes under the digest d -/
def PassAt (B : Rows.In × Rows.Out → Prop) (x : F.M.X) (d : Rows.D) : Prop := let t := F.t x.1; (t.gd x.2.i).adm x.2.n x.2.L ∧
  ∃ ρ, ∀ {γ : Type} (p : IOP _ _ _ γ) a, (cx0 1024 (t.gd x.2.i).tv ρ (t.Nq.stm x.2)).Run p ((t.gd x.2.i).ref ()) a → GSeal.Top B (t.Nq.at (F.M.cv x.1) d) x.2 p a
def p (x : F.M.X) : IOP (List TowerField.K) GSeal.Cell (List TowerField.K) (Σ x : F.M.X, List TowerField.K × (F.s x.1 x.2.i).O) := (F.s x.1 x.2.i).p.bind fun o => .ret ⟨x, o⟩
/-- the objects behind x are decoded from the log -/
def Got (D : TShort.LgShort) (x : F.M.X) : Prop := ∃ tr o, F.M.fmt.Acc (· ∈ D) x (F.M.ver F.p x) [] tr ⟨x, o⟩ ∧ let T := (F.t x.1).Nq.ins x.2 (F.M.fmt.tabs (· ∈ D) x tr); let s := F.s x.1 x.2.i
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) s x.2.n x.2.L (s.lv T o) (s.md x.2.n x.2.L T o)
def Know (D : TShort.LgShort) : Prop := ∀ i (R : (F.t i).St → Prop) (c : Rows.D → P), (∀ d, (c d).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.PassAt (prim (· ∈ D)) ⟨i, x⟩ d) → (fdP (F.m i) c).Runs (prim (· ∈ D)) true → ∃ x, R x ∧ F.Got D ⟨i, x⟩
theorem stepG {β : Type} {Q : ℕ} (A : OP _ _ β) (hQ : ∀ ω, (A.calls (ideal.ans ω)).length ≤ Q) : ideal.Pr (fun ω => ¬ F.Know (ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 := by
  refine (Ideal.Pr_mono _ fun _ => mt fun k i R c u r => ?_).trans (FM.knowM (M := F.M) (p := F.p) (Φ := fun x T a => ((F.t x.1).gd x.2.i).adm x.2.n x.2.L → ∀ o, a = ⟨x, o⟩ → o.1 = (F.t x.1).Nq.stm x.2 →
    FitLanes (F.t x.1).toTL ((F.t x.1).gd x.2.i) (F.s x.1 x.2.i) x.2.n x.2.L ((F.s x.1 x.2.i).lv T o) ((F.s x.1 x.2.i).md x.2.n x.2.L T o)) (fun x => (IOP.safe_bind _ _ _).mpr ?_) (by positivity) A hQ)
  · obtain ⟨y, t, r⟩ := imgP_ok _ _ _ r
    cases r with | ask m r =>
    obtain ⟨x, w, a, ρ, b⟩ := u _ r; obtain ⟨o, r⟩ := ((F.ok i).2 x.i).run ρ ((F.t i).Nq.stm x)
    obtain ⟨_, _, b1, b2, b3⟩ := b _ _ (r.map _ _)
    obtain ⟨tr, e, f⟩ := k ⟨i, x⟩ _ ⟨_, _, _, _, t, m, b1, b2, b3.of_at⟩; exact ⟨x, w, tr, _, e, f a _ rfl rfl⟩
  · by_cases c : ((F.t x.1).gd x.2.i).adm x.2.n x.2.L
    · exact IOP.Safe.mono le_rfl (fun T a _ y _ o e => by cases e; exact y) (((F.ok x.1).2 x.2.i).safe _ _ c)
    · exact IOP.Safe.mono le_rfl (fun _ _ _ y a => (y a).elim) (IOP.safe_all (by positivity) c _ _)
#print axioms stepG
#print axioms fdP_run
end Fam
end TowerProofs.SliceQuantum

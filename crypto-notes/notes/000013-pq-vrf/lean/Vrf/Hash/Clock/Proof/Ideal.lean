import Vrf.Hash.Clock.Proof.Abstract
import Vrf.Math.Ahead.Play
/-! The ideal oracle, which programs a point only once the values inside it are seen. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Function Shape Vrf.Ahead
open scoped ENNReal
section Look
variable {ι P Y : Type} {S S' : ι → Prop} {pt pt' : ι → P} {v v' : ι → Y} {T T' : P → Y} {p : P}
/-- The table T, with the value v i at the point pt i of each i in S. -/
def look (S : ι → Prop) (pt : ι → P) (v : ι → Y) (T : P → Y) (p : P) : Y := if h : ∃ i, S i ∧ pt i = p then v h.choose else T p
theorem look_congr (a : ∀ i, S i ∧ pt i = p ↔ S' i ∧ pt' i = p) (b : ∀ i, S i → pt i = p → v i = v' i) (c : T p = T' p) :
    look S pt v T p = look S' pt' v' T' p := by
  have e : (fun i => S' i ∧ pt' i = p) = fun i => S i ∧ pt i = p := funext fun i => propext (a i).symm
  have : ∀ (E : ι → Prop), E = (fun i => S i ∧ pt i = p) → look S pt v T p = if h : ∃ i, E i then v' h.choose else T' p := by
    rintro _ rfl
    unfold look; split_ifs with h
    exacts [b _ h.choose_spec.1 h.choose_spec.2, c]
  exact this _ e
theorem look_off (h : ∀ i, pt i ≠ p) : look S pt v T p = T p := dif_neg fun ⟨i, e⟩ => h i e.2
theorem look_all (h : Injective pt) (a : ∀ i, S i) : look S pt v T = extend pt v T := funext fun p => by
  by_cases e : ∃ i, pt i = p
  · obtain ⟨i, rfl⟩ := e
    have k : ∃ j, S j ∧ pt j = pt i := ⟨i, a i, rfl⟩
    rw [look, dif_pos k, h k.choose_spec.2, h.extend_apply]
  · rw [look_off fun i k => e ⟨i, k⟩, extend_apply' _ _ _ e]
end Look
variable {s : Shape} {Msg : Type}

def front (row : Fin s.tries → Node) (i : Fin s.c.v) : ℕ := (pick row).elim s.c.top fun d => d.2 i
namespace Abs
variable (y : Name s → Node) (D : Rows s Msg) (T : Point s Msg ⊕ Name s → Node) (u : Abs s Msg)
/-- The values that count as exposed. -/
def Seen : Name s → Prop
  | .seed k => k = s.R ∨ u.stolen ∧ u.now / s.w < k
  | .ks k => u.stolen ∧ u.Live k
  | .chain k i j => u.stolen ∧ u.Live k ∨ ∃ a, u.mark k = some a ∧ front (D k a) i ≤ j
  | .clock k j => u.stolen ∧ u.Live k ∧ (u.now / s.w < k / s.m ∨ u.now % s.w ≤ j) ∨ ∃ a, u.mark k = some a ∧ a.1 ≤ j
  | .leaf _ | .node _ => True
def Open (z : Name s) : Prop := ∀ z', Ins z z' → u.Seen D z'
/-- The real oracle at b = true, and the ideal one at b = false. -/
def read (b : Bool) (p : Point s Msg) : Node := look (fun z => b ∨ u.Open D z) (pt y) y
  (look (fun v => b ∨ u.Seen D (.clock v.1 v.2.1.1)) (fun v => .inl (dpt y v)) (fun v => D v.1 v.2.1 v.2.2) T) (.inl p)
def Hit (p : Point s Msg) : Prop :=
  (∃ z, ¬ u.Open D z ∧ pt y z = .inl p) ∨ ∃ v, ¬ u.Seen D (.clock v.1 v.2.1.1) ∧ dpt y v = p
variable {y D T u}
theorem read_same {p} (h : ¬ u.Hit y D p) : u.read y D T true p = u.read y D T false p := by
  rw [Hit, not_or, not_exists, not_exists] at h
  refine look_congr (fun z => ?_) (fun _ _ _ => rfl) (look_congr (fun v => ?_) (fun _ _ _ => rfl) rfl)
  · have := h.1 z; simp; tauto
  · have := h.2 v; simp only [true_or, true_and, Bool.false_eq_true, false_or, Sum.inl.injEq]; tauto
theorem seen_place (b) : u.Seen D (place b) := by unfold place; split_ifs <;> trivial
theorem front_le (row : Fin s.tries → Node) (i) : front row i ≤ s.c.top := by
  unfold front; cases pick row; · rfl
  exact s.c.le_top _
theorem seen_run {k : s.Key} (h : u.Seen D (.seed (.ofNat _ (k / s.m)))) : u.stolen ∧ u.Live k ∧ u.now / s.w < k / s.m := by
  have r := run_lt k
  simp only [Seen, ofNat_val (Nat.lt_succ_of_lt r)] at h
  obtain ⟨a, b⟩ := h.resolve_left r.ne
  exact ⟨a, .inl b, b⟩
theorem open_seen {z p} (h : u.Open D z) (e : pt (Msg := Msg) y z = .inl p) : u.Seen D z := by
  have md : ∀ a b : ℕ, a % b ≤ a := Nat.mod_le
  cases z with
  | seed k =>
    have n : k.1 ≠ 0 := fun n => by simp [pt, n] at e
    have := h _ ⟨n, rfl⟩; have := k.2
    simp only [Seen, ofNat_val (show k - 1 < s.R + 1 by omega)] at *
    exact .inr (this.elim (by omega) fun a => ⟨a.1, by omega⟩)
  | ks k => exact ⟨(seen_run (h _ rfl)).1, (seen_run (h _ rfl)).2.1⟩
  | chain k i j =>
    have := h _ rfl
    split_ifs at this
    · exact .inl this
    · exact this.imp_right fun ⟨a, b, c⟩ => ⟨a, b, c.trans ((md ..).trans (Nat.sub_le ..))⟩
  | clock k j =>
    have := h _ rfl
    split_ifs at this
    · exact .inl ((seen_run this).imp_right fun a => ⟨a.1, .inl a.2⟩)
    · have l : (Fin.ofNat s.w (j - 1) : ℕ) ≤ j := (md ..).trans (Nat.sub_le ..)
      exact this.imp (fun a => ⟨a.1, a.2.1, a.2.2.imp_right (·.trans l)⟩) fun ⟨a, b, c⟩ => ⟨a, b, le_trans c l⟩
  | leaf | node => trivial
theorem seen_step {z} (x) (h : u.Seen D z) : (u.step D x).Seen D z := by
  have fr : u.stolen → (u.step D x).stolen ∧ (u.step D x).now = u.now ∧ (u.step D x).rest = u.rest := fun a => by
    cases x <;> simp [step, a, Shut]
  have lv : ∀ k, u.stolen → u.Live k → (u.step D x).Live k := fun k a b => by
    simp only [Live, key, (fr a).2.1, (fr a).2.2]; exact b
  cases z <;> simp only [Seen] at h ⊢
  · exact h.imp_right fun a => ⟨(fr a.1).1, by rw [(fr a.1).2.1]; exact a.2⟩
  · exact ⟨(fr h.1).1, lv _ h.1 h.2⟩
  · exact h.imp (fun a => ⟨(fr a.1).1, lv _ a.1 a.2⟩) fun ⟨a, b, c⟩ => ⟨a, mark_keep b, c⟩
  · exact h.imp (fun a => ⟨(fr a.1).1, lv _ a.1 a.2.1, by rw [(fr a.1).2.1]; exact a.2.2⟩) fun ⟨a, b, c⟩ => ⟨a, mark_keep b, c⟩
variable {y' : Name s → Node}
theorem read_congr (h : ∀ z, u.Seen D z → y z = y' z) (p) : u.read y D T false p = u.read y' D T false p := by
  refine look_congr (fun z => and_congr_right fun o => ?_) (fun z o e => h z (open_seen (by simpa using o) e))
    (look_congr (fun v => and_congr_right fun o => ?_) (fun _ _ _ => rfl) rfl)
  · rw [pt_congr fun z' i => h z' ((by simpa using o : u.Open D z) z' i)]
  · simp only [dpt, ck, Fin.ofNat_val_eq_self, h _ (by simpa using o)]
theorem reply_congr (x) (h : ∀ z, (u.step D x).Seen D z → y z = y' z) : u.reply y D x = u.reply y' D x := by
  have tv : ∀ b, tv y b = tv y' b := fun b => congrArg (cut 16 ·) (h _ (seen_place b))
  cases x with
  | key => exact funext fun c => tv _
  | tick | finish => rfl
  | sign m =>
    simp only [reply, step] at h ⊢
    split_ifs at h ⊢; · rfl
    refine Option.map_congr fun r a => ?_
    obtain ⟨a, b⟩ := choose_some a
    have mk : (u.sign D m).mark (u.key r.1) = some (u.ix m (u.key r.1)) := by rw [sign_mark]; exact if_pos ⟨_, a, rfl⟩
    simp only [sig, ck, ch, path, tv, Fin.ofNat_val_eq_self]
    rw [h (.clock ..) (.inr ⟨_, mk, le_rfl⟩)]
    congr 2; funext i
    rw [h (.chain ..) (.inr ⟨_, mk, by rw [front, b]; rfl⟩)]
  | steal =>
    simp only [reply, conc, sd]
    congr 1
    · refine h _ ?_
      simp only [Seen, step, ofNat_val (Nat.lt_succ_of_le (min_le_right _ s.R)), true_and]; omega
    · refine List.map_congr_left fun o i => ?_
      have l : u.Live (u.key o) := .inr ⟨o, i, rfl⟩
      rw [ent, ent, ck, ck, h (.ks _) ⟨trivial, l⟩, h (.clock _ (.ofNat _ (u.now % s.w))) (.inl ⟨trivial, l, .inr (ofNat_val (Nat.mod_lt _ s.hw.1)).ge⟩)]
    · exact funext fun k => congrArg (cut 16 ·) (h (.leaf k) trivial)
end Abs
end Vrf.Hash.Clock

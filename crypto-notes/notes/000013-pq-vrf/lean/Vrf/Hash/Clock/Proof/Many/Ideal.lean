import Vrf.Hash.Clock.Proof.Core
import Vrf.Hash.Clock.Statement.Many
/-! The game on values for many owners, its ideal oracle, and guesses at unseen values. -/
noncomputable section
namespace Vrf.Hash.Clock.Crowd
open Classical Common Common.Ahead Function Shape Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {Msg α O P : Type}

/-- Where the points of each owner lie among all points. -/
structure Place (O : Type) (s : Shape) (Msg P : Type) where
  put : O → Point s Msg → P
  sep : ∀ u u' p p', put u p = put u' p' → p = p' ∧ (u = u' ∨ p.Bare)
variable (s Msg O) in
inductive Tell | keys | one (u : O) (x : Say s Msg)
abbrev Tell.Reply : Tell s Msg O → Type | .keys => O → s.Roots | .one _ x => x.Reply
abbrev Vals (O : Type) (s : Shape) := O × Name s → Node
abbrev Grid (O : Type) (s : Shape) (Msg : Type) := O × s.Key → Ix s Msg → Fin s.tries → Node
/-- The states of the owners, and the owner of the last message. -/
abbrev All (O : Type) (s : Shape) (Msg : Type) := (O → Abs s Msg) × O
abbrev Cell (O : Type) (s : Shape) (Msg : Type) := (O × s.Key) × Ix s Msg × Fin s.tries
variable (L : Place O s Msg P)
def begin [Nonempty O] : All O s Msg := (fun _ => Abs.start, Classical.arbitrary O)
def send (y : Vals O s) (D : Grid O s Msg) : (x : Tell s Msg O) → All O s Msg → x.Reply × All O s Msg
  | .keys, a => (fun u => roots (curry y u), a)
  | .one u x, a => ((a.1 u).reply (curry y u) (curry D u) x, update a.1 u ((a.1 u).step (curry D u) x), u)
def PT (y : Vals O s) (z : O × Name s) : P ⊕ O × Name s := (pt (curry y z.1) z.2).map (L.put z.1) (z.1, ·)
def DPT (y : Vals O s) (v : Cell O s Msg) : P := L.put v.1.1 (dpt (curry y v.1.1) (v.1.2, v.2))
def Seen (D : Grid O s Msg) (a : All O s Msg) (z : O × Name s) : Prop := (a.1 z.1).Seen (curry D z.1) z.2
def read (y : Vals O s) (D : Grid O s Msg) (T : P ⊕ O × Name s → Node) (a : All O s Msg) (b : Bool) (p : P) : Node :=
  look (fun z => b ∨ (a.1 z.1).Open (curry D z.1) z.2) (PT L y) y
    (look (fun v => b ∨ Seen D a (v.1.1, .clock v.1.2 v.2.1.1)) (fun v => .inl (DPT L y v)) (fun v => D v.1 v.2.1 v.2.2) T) (.inl p)
def Hit (y : Vals O s) (D : Grid O s Msg) (a : All O s Msg) (p : P) : Prop :=
  ∃ u q, L.put u q = p ∧ (a.1 u).Hit (curry y u) (curry D u) q
variable {L} {y y' : Vals O s} {D : Grid O s Msg} {T : P ⊕ O × Name s → Node} {a : All O s Msg}
theorem PT_inl {z p} : PT L y z = .inl p ↔ ∃ q, pt (curry y z.1) z.2 = .inl q ∧ L.put z.1 q = p := by
  unfold PT; cases pt (Msg := Msg) (curry y z.1) z.2 <;> simp
theorem read_same {p} (h : ¬ Hit L y D a p) : read L y D T a true p = read L y D T a false p := by
  refine look_congr (fun z => ⟨fun k => ⟨.inr ?_, k.2⟩, fun k => ⟨.inl rfl, k.2⟩⟩) (fun _ _ _ => rfl)
    (look_congr (fun v => ⟨fun k => ⟨.inr ?_, k.2⟩, fun k => ⟨.inl rfl, k.2⟩⟩) (fun _ _ _ => rfl) rfl) <;> by_contra n
  · obtain ⟨q, b, c⟩ := PT_inl.1 k.2
    exact h ⟨_, q, c, .inl ⟨_, n, b⟩⟩
  · exact h ⟨_, _, Sum.inl.inj k.2, .inr ⟨(v.1.2, v.2), n, rfl⟩⟩
theorem seen_step {z} (x) (h : Seen D a z) : Seen D (send y D x a).2 z := by
  cases x with
  | keys => exact h
  | one u x =>
    unfold Seen at h ⊢
    by_cases e : z.1 = u
    · subst e; simp only [send, update_self]; exact Abs.seen_step x h
    · simp only [send, update_of_ne e]; exact h
theorem read_congr (h : ∀ z, Seen D a z → y z = y' z) (p) : read L y D T a false p = read L y' D T a false p := by
  refine look_congr (fun z => and_congr_right fun o => ?_) (fun z o e => ?_)
    (look_congr (fun v => and_congr_right fun o => ?_) (fun _ _ _ => rfl) rfl)
  · have o : (a.1 z.1).Open (curry D z.1) z.2 := by simpa using o
    rw [PT, PT, pt_congr (y := curry y z.1) (y' := curry y' z.1) fun z' i => h (z.1, z') (o z' i)]
  · obtain ⟨q, b, -⟩ := PT_inl.1 e
    exact h z (Abs.open_seen (by simpa using o) b)
  · have := h _ (by simpa using o)
    simp only [DPT, dpt, ck, Fin.ofNat_val_eq_self, curry, this]
theorem send_congr (x) (h : ∀ z, Seen D (send y D x a).2 z → y z = y' z) : send y D x a = send y' D x a := by
  cases x with
  | keys => exact Prod.ext (funext fun u => funext fun c => congrArg (fun x : Node => cut 16 x) (h (u, place (2 ^ (s.h - s.g) + c)) (Abs.seen_place _))) rfl
  | one u x => exact Prod.ext (Abs.reply_congr x fun z k => h (u, z) (by simpa only [Seen, send, update_self] using k)) rfl

abbrev Goal (O : Type) (s : Shape) := Node ⊕ (O × Name s) × Half
def Goal.test (a : Goal O s) (z : O × Name s) (v : Node) : Prop := a.elim (v = ·) fun b => z = b.1 ∧ cut 16 v = b.2
def lift (u : O) (t : Aim s) : Goal O s := t.map id fun b => ((u, b.1), b.2)
theorem lift_test {u : O} {t : Aim s} {z v} (h : t.test z v) : (lift u t).test (u, z) v := by
  rcases t with x | ⟨z', x⟩
  exacts [h, ⟨congrArg _ h.1, h.2⟩]
theorem name_card : Nat.card (Name s) ≤ 2 ^ 64 := by
  refine (Nat.card_le_card_of_injective _ Name.code_inj).trans ?_
  have a : 2 ^ s.h ≤ 2 ^ 27 := Nat.pow_le_pow_right two_pos s.hg.2
  have b : s.R ≤ 2 ^ 27 := Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans s.hg.2)
  have c := Nat.mul_le_mul a s.hw.2
  have d := Nat.mul_le_mul a (Nat.mul_le_mul s.c.hv.1 s.c.L_le)
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin]
  omega
theorem Goal.rare [Fintype (O × Name s)] (hO : Nat.card O ≤ 2 ^ 64) (a : Goal O s) :
    ∑ z, mean (U Node) (fun v => ind (a.test z v)) ≤ .ofReal μ := by
  rcases a with x | ⟨z, x⟩
  · simp only [test, Sum.elim_inl, mean_ind_eq, U_apply, card_node, Finset.sum_const, nsmul_eq_mul, mu_eq]
    have : ((Finset.univ : Finset (O × Name s)).card : ℝ≥0∞) ≤ 2 ^ 128 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod]; exact_mod_cast Nat.mul_le_mul hO (name_card (s := s))
    refine (mul_le_mul_left this _).trans (le_of_eq ?_)
    rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  · rw [Finset.sum_eq_single z (fun b _ n => by simp [test, n]) (by simp)]
    simp [test, cut_rare]
variable [Nonempty O]
variable (L) in
/-- An owner and a point that lie at p, if there are any. -/
def src (p : P) : O × Point s Msg := haveI : Nonempty (Point s Msg) := ⟨.next 0⟩; invFun (uncurry L.put) p
theorem src_put (u q) : (src L (L.put u q)).2 = q ∧ ((src L (L.put u q)).1 = u ∨ q.Bare) := by
  have : Nonempty (Point s Msg) := ⟨.next 0⟩
  obtain ⟨a, b⟩ := L.sep _ _ _ _ (invFun_eq (f := uncurry L.put) ⟨(u, q), rfl⟩)
  exact ⟨a, b.imp_right fun b => (congrArg Point.Bare a).mp b⟩
theorem src_salted {u q} (h : ¬ q.Bare) : src L (L.put u q) = (u, q) := Prod.ext ((src_put u q).2.resolve_right h) (src_put u q).1
theorem hit_goal {p} (h : Hit L y D a p) : ∃ z, ¬ Seen D a z ∧ (lift (src L p).1 (aim (src L p).2)).test z (y z) := by
  obtain ⟨u, q, rfl, h⟩ := h
  obtain ⟨z, n, t⟩ := Abs.hit_aim h
  refine ⟨(u, z), n, ?_⟩
  by_cases b : q.Bare
  · rw [(src_put u q).1]; cases q <;> first | exact t | cases b
  · rw [src_salted b]; exact lift_test t
omit [Nonempty O] in
theorem unseen [Finite O] (hO : Nat.card O ≤ 2 ^ 64) (D : Grid O s Msg) (T) (g : α → All O s Msg → Goal O s)
    (A : Player (Tell.Reply (s := s) (Msg := Msg) (O := O)) P Node α) (a) :
    (mean (U (Vals O s)) fun y => val (host (send y D) fun a => read L y D T a false)
      (fun r a => ind (∃ z, ¬ Seen D a z ∧ (g r a).test z (y z))) A a) ≤ .ofReal μ := by
  have := Fintype.ofFinite (O × Name s)
  refine guess (fun y => host (send y D) fun a => read L y D T a false) (fun z a => ¬ Seen D a z) (fun _ r a => (g r a).test)
    (fun y z x u n k => n ?_) (fun y z v x u n => ?_) (fun _ _ _ _ _ _ => rfl) (fun y r u => le_trans ?_ ((g r u).rare hO)) A a
  · cases x; exacts [seen_step _ k, k, k]
  · have e : ∀ u : All O s Msg, ¬ Seen D u z → ∀ z', Seen D u z' → update y z v z' = y z' := fun u n z' k =>
      update_of_ne (by rintro rfl; exact n k) ..
    cases x
    exacts [(send_congr _ fun z k => (e _ n z k).symm).symm, Prod.ext (read_congr (e _ n) _) rfl, Prod.ext (read_congr (e _ n) _) rfl]
  · exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_left' (ind_le_one _)
end Vrf.Hash.Clock.Crowd

import Vrf.Hash.Clock.Proof.Ideal
/-! In the ideal game no player names an unseen value, and a forgery of the owner's values holds one or repeats digits. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Common.Ahead Function Shape Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {Msg α : Type}

/-- A guess at any whole value, or at the short form of a named one. -/
abbrev Aim (s : Shape) := Node ⊕ Name s × Half
def Aim.test (a : Aim s) (z : Name s) (v : Node) : Prop := a.elim (v = ·) fun b => z = b.1 ∧ cut 16 v = b.2
abbrev μ : ℝ := 1 / 2 ^ 128
theorem mu_eq : ENNReal.ofReal μ = (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [μ, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]; simp
theorem card_node : (Nat.card Node : ℝ≥0∞) = 2 ^ 256 := by
  rw [show Nat.card Node = 256 ^ 32 by simp]; norm_num
theorem cut_rare (x : Half) : (mean (U Node) fun v => ind (cut 16 v = x)) = .ofReal μ := by
  refine (U_comp (Fin.castLE_injective (show 16 ≤ 32 by decide)) fun v => ind (v = x)).trans ?_
  rw [mean_ind_eq, U_apply, mu_eq, show Nat.card (Fin 16 → Fin 256) = 256 ^ 16 by simp]; norm_num
theorem read_rare {c : Chains} (d : c.Digits) : (mean (U Node) fun v => ind (c.read v = d)) ≤ .ofReal μ := by
  rw [c.read_mean, mu_eq]; exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two c.hv.2.2)
theorem Aim.rare [Fintype (Name s)] (a : Aim s) : ∑ z, mean (U Node) (fun v => ind (a.test z v)) ≤ .ofReal μ := by
  rcases a with x | ⟨z, x⟩
  · simp only [test, Sum.elim_inl, mean_ind_eq, U_apply, card_node, Finset.sum_const, nsmul_eq_mul, mu_eq]
    have : ((Finset.univ : Finset (Name s)).card : ℝ≥0∞) ≤ 2 ^ 128 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact_mod_cast Name.card
    refine (mul_le_mul_left this _).trans (le_of_eq ?_)
    rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 128 * 2 ^ 128 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  · rw [Finset.sum_eq_single z (fun b _ n => by simp [test, n]) (by simp)]
    simp [test, cut_rare]
def aim : Point s Msg → Aim s
  | .next x | .seed x _ | .clock x _ | .start x _ => .inl x
  | .step k i j x => .inr (.chain k i j, x) | .tick k j x => .inr (.clock k j, x)
  | .digest k r t _ _ => .inr (.clock k (.ofNat _ t), r) | .leaf k _ r => .inr (.clock k (.ofNat _ (s.w - 1)), r)
  | .node a l _ => .inr (.node a, l)
namespace Abs
variable {y : Name s → Node} {D : Rows s Msg} {u : Abs s Msg}
theorem hit_aim {p} (h : u.Hit y D p) : ∃ z, ¬ u.Seen D z ∧ (aim p).test z (y z) := by
  obtain ⟨z, n, e⟩ | ⟨⟨k, ⟨j, m⟩, c⟩, n, rfl⟩ := h
  · simp only [Open, not_forall] at n
    obtain ⟨z', i, n⟩ := n
    cases z <;> simp only [pt, Ins] at e i
    · obtain ⟨a, rfl⟩ := i; rw [if_neg a] at e; cases e; exact ⟨_, n, rfl⟩
    · subst i; cases e; exact ⟨_, n, rfl⟩
    · split_ifs at e i <;> subst i <;> cases e; exacts [⟨_, n, rfl⟩, ⟨_, n, rfl, rfl⟩]
    · split_ifs at e i <;> subst i <;> cases e; exacts [⟨_, n, rfl⟩, ⟨_, n, rfl, rfl⟩]
    · cases e
      refine ⟨_, fun a => n ?_, rfl, rfl⟩
      obtain rfl | ⟨i, rfl⟩ := i; · exact a
      exact a.imp (fun a => ⟨a.1, a.2.1⟩) fun ⟨a, b, _⟩ => ⟨a, b, (front_le ..).trans s.c.top_val.ge⟩
    · obtain ⟨-, rfl | rfl⟩ := i <;> exact absurd (seen_place _) n
  · have e : Fin.ofNat s.w (Fin.ofNat s.N (k / s.m * s.w + j)) = j := Fin.ext (by
      rw [ofNat_val (slot_lt k j)]; simp [Nat.mod_eq_of_lt j.2])
    exact ⟨_, n, by rw [e], by simp [ck]⟩
variable [Finite Msg]
/-- A guess that reads the result, the state and the digests hits an unseen value with chance 2^-128 at most. -/
theorem unseen (D : Rows s Msg) (T) (a : α → Abs s Msg → Aim s) (P : Player (Say.Reply (s := s) (Msg := Msg)) (Point s Msg) Node α) (u) :
    (mean (U (Name s → Node)) fun y => val (host (send y D) fun u => u.read y D T false)
      (fun r u => ind (∃ z, ¬ u.Seen D z ∧ (a r u).test z (y z))) P u) ≤ .ofReal μ := by
  have := Fintype.ofFinite (Name s)
  refine guess (fun y => host (send y D) fun u => u.read y D T false) (fun z u => ¬ u.Seen D z) (fun _ r u => (a r u).test)
    (fun y z x u n k => n ?_) (fun y z v x u n => ?_) (fun _ _ _ _ _ _ => rfl) (fun y r u => le_trans ?_ (a r u).rare) P u
  · cases x; exacts [seen_step _ k, k, k]
  · have e : ∀ u : Abs s Msg, ¬ u.Seen D z → ∀ z', u.Seen D z' → update y z v z' = y z' := fun u n z' k =>
      update_of_ne (by rintro rfl; exact n k) ..
    cases x
    exacts [Prod.ext (reply_congr _ (e _ n)) rfl, Prod.ext (read_congr (e _ n) _) rfl, Prod.ext (read_congr (e _ n) _) rfl]
  · exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_left' (ind_le_one _)

/-- The digits of a forgery at the owner's clock. -/
def dig (D : Rows s Msg) (f : Forged s Msg) : s.c.Digits := s.c.read (D (f.2.2.key f.1) (.ofNat _ f.1, f.2.1) f.2.2.ctr)
def Own (y : Name s → Node) (D : Rows s Msg) (f : Forged s Msg) : Prop := f.2.2.clock = ck y (f.2.2.key f.1) (f.1 % s.w) ∧
  s.c.Fits (dig D f) ∧ ∀ i, f.2.2.vals i = ch y (f.2.2.key f.1) i (dig D f i)
def New (u : Abs s Msg) (f : Forged s Msg) : Prop := f.1 < s.N ∧ (f.1, f.2.1) ∉ u.signed ∧ (u.stolen → f.1 < u.now)
/-- The key has signed other data with the same digits. -/
def Again (D : Rows s Msg) (u : Abs s Msg) : Prop := ∃ f ∈ u.last, ∃ a ∈ u.mark (f.2.2.key f.1),
  a ≠ (.ofNat _ f.1, f.2.1) ∧ ∃ c, pick (D (f.2.2.key f.1) a) = some (c, dig D f)
/-- The place in a forgery that holds an unseen value. -/
def target (D : Rows s Msg) (u : Abs s Msg) : Aim s := u.last.elim (.inl 0) fun f => let k := f.2.2.key f.1
  if h : ∃ i, ¬ u.Seen D (.chain k i (dig D f i)) ∧ u.Seen D (.clock k (.ofNat _ f.1)) then
    .inr (.chain k h.choose (dig D f h.choose), f.2.2.vals h.choose) else .inr (.clock k (.ofNat _ f.1), f.2.2.clock)
omit [Finite Msg] in
theorem own_cases (i : u.Inv D) {f} (l : u.last = some f) (o : Own y D f) (n : u.New f) :
    (∃ z, ¬ u.Seen D z ∧ (u.target D).test z (y z)) ∨ u.Again D := by
  obtain ⟨t, m, σ⟩ := f
  obtain ⟨oc, fit, ov⟩ := o
  obtain ⟨lt, new, st⟩ := n
  simp only [target, l, Option.elim_some]
  dsimp only at oc ov lt new st
  split_ifs with h
  · exact .inl ⟨_, h.choose_spec.1, rfl, by rw [ov, ch, Fin.ofNat_val_eq_self]⟩
  by_cases c : u.Seen D (.clock (σ.key t) (.ofNat _ t))
  swap; · exact .inl ⟨_, c, rfl, by rw [oc, ck]; congr 3; exact Fin.ext (by simp)⟩
  have run : (σ.key t : ℕ) / s.m = t / s.w := key_run (slot_run lt) _
  obtain ⟨a, mk, -⟩ := c.resolve_left fun ⟨a, b, c⟩ => by
    have st := st a
    have := Nat.div_le_div_right (c := s.w) st.le
    have c : u.now % s.w ≤ t % s.w := c.resolve_left (by omega)
    obtain ⟨o, mem, e⟩ := b.resolve_left (by omega)
    have l' : u.now < s.N := not_le.1 fun e => by rw [i.ended e] at mem; cases mem
    rw [e, key_run (slot_run l')] at run
    have := Nat.div_add_mod t s.w; have := Nat.div_add_mod u.now s.w
    rw [run] at *; omega
  have low : ∀ j, front (D (σ.key t) a) j ≤ dig D (t, m, σ) j := fun j => by
    by_contra k
    refine h ⟨j, ?_, c⟩
    rintro (⟨-, b⟩ | ⟨a', b, e⟩)
    · rw [i.fresh _ b] at mk; cases mk
    · rw [mk] at b; cases b; exact k e
  unfold front at low
  cases p : pick (D (σ.key t) a) with
  | none =>
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ => low j
    simp only [p, Option.elim_none] at this; rw [fit] at this
    exact absurd this (by simpa using s.c.sum_lt)
  | some d =>
    simp only [p, Option.elim_some] at low
    have e : d.2 = dig D (t, m, σ) := funext fun j => Fin.ext
      ((Finset.sum_eq_sum_iff_of_le fun j _ => low j).1 ((pick_some p).1.trans fit.symm) j (Finset.mem_univ _))
    refine .inr ⟨_, l, a, mk, ?_, d.1, by rw [p, ← e]⟩
    rintro rfl
    refine new ?_
    have := i.logged _ _ mk (by rw [p]; rfl)
    rwa [run, Fin.val_ofNat, Nat.div_add_mod'] at this
end Abs
end Vrf.Hash.Clock

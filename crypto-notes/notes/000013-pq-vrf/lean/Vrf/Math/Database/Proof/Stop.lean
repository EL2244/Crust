import Vrf.Math.Database.Proof.Host
/-! # Trees that stop outside a finite set of points -/
noncomputable section
namespace Vrf.Database
open Classical Common Quantum Function
open scoped ENNReal
variable {X Y K B σ ι τ α β : Type} {S : Regs} {F F' : Finset X}

def Call.In (F : Finset X) : Call X K → Prop | .ask x | .look x => x ∈ F | .step _ => True
def Inside (F : Finset X) : Prog (Call X K) (Call.Reply Y B) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Inside F (k b)
  | .ask c k => c.In F ∧ ∀ r, Inside F (k r)
def TreeIn (F : Finset X) : Tree S (Call X K) (Call.Reply Y B) α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, TreeIn F (k b)
  | .ask c k => c.In F ∧ ∀ r, TreeIn F (k r)
  | .act _ _ k => ∀ o, TreeIn F (k o)
  | .layer _ f k => (∀ x, Inside F (f x)) ∧ TreeIn F k
def stop (F : Finset X) : Tree S (Call X K) (Call.Reply Y B) α → Tree S (Call X K) (Call.Reply Y B) (Option α)
  | .ret a => .ret (some a)
  | .draw p k => .draw p fun b => stop F (k b)
  | .ask c k => if c.In F then .ask c fun r => stop F (k r) else .ret none
  | .act m op k => .act m op fun o => stop F (k o)
  | .layer l f k => if ∀ x, Inside F (f x) then .layer l f (stop F k) else .ret none
variable (t : Tree S (Call X K) (Call.Reply Y B) α)
theorem stop_in : TreeIn F (stop F t) := by
  induction t with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask c k ih => unfold stop; split_ifs with h; exacts [⟨h, ih⟩, trivial]
  | act m op k ih => exact ih
  | layer l f k ih => unfold stop; split_ifs with h; exacts [⟨h, ih⟩, trivial]
theorem stop_caps {o ok q d n} (c : t.Caps o ok q d n) : (stop F t).Caps o ok q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => unfold stop; split_ifs; exacts [⟨c.1, fun r => ih r (c.2 r)⟩, trivial]
  | act m op k ih => exact ⟨c.1, fun i => ih i (c.2 i)⟩
  | layer l f k ih => unfold stop; split_ifs; exacts [⟨c.1, c.2.1, c.2.2.1, ih c.2.2.2⟩, trivial]
theorem Inside.bind {p : Prog (Call X K) (Call.Reply Y B) β} {f : β → Prog (Call X K) (Call.Reply Y B) α} (hp : Inside F p)
    (hf : ∀ b, Inside F (f b)) : Inside F (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem inside_each : ∀ (n : ℕ) (f : Fin n → Prog (Call X K) (Call.Reply Y B) β), (∀ i, Inside F (f i)) → Inside F (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => (h 0).bind fun _ => (inside_each n _ fun i => h i.succ).bind fun _ => trivial
theorem inside_shadow (h : TreeIn F t) (ψ) : Inside F (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) ψ
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) ψ⟩
  | act n op k ih => exact fun o => ih o (h o) _
  | layer l f k ih => exact Inside.bind (Inside.bind (inside_each _ _ fun _ => h.1 _) fun _ => trivial) fun _ => ih h.2 _
theorem Call.In.mono (l : F ⊆ F') : ∀ {c : Call X K}, c.In F → c.In F'
  | .ask _, h | .look _, h => l h
  | .step _, _ => trivial
theorem Inside.mono (l : F ⊆ F') {p : Prog (Call X K) (Call.Reply Y B) α} (h : Inside F p) : Inside F' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1.mono l, fun r => ih r (h.2 r)⟩
/-- A routine is a value, or a map of the answer to one ask. -/
theorem plain_one {f : Prog (Call X K) (Call.Reply Y B) α} (h : Law.Plain (· matches .ask _) f 1) :
    (∃ a, f = .ret a) ∨ ∃ (x : X) (g : Y → α), f = .ask (.ask x) fun y => .ret (g y) := by
  rcases f with a | _ | ⟨_ | _ | _, k⟩
  · exact .inl ⟨a, rfl⟩
  · exact h.elim
  · rename_i x
    have (y : Y) : ∃ a, k y = .ret a := by
      have := h.2.2 y
      cases e : k y with
      | ret a => exact ⟨a, rfl⟩
      | draw => rw [e] at this; exact this.elim
      | ask => rw [e] at this; exact absurd this.2.1 (lt_irrefl 0)
    choose g hg using this
    exact .inr ⟨x, g, congrArg _ (funext hg)⟩
  all_goals cases h.1

section
variable {Q : Type} {R : Q → Type} (h : (c : Q) → τ → PMF (R c × τ)) (φ : α × τ → ℝ≥0∞) (ψ : S.Basis → ℂ) (s : τ)
theorem sh_ret (a : α) : mean h ((Tree.ret a).shadow ψ) s φ = φ (a, s) := mean_ret ..
theorem sh_draw (p : PMF β) (k : β → Tree S Q R α) :
    mean h ((Tree.draw p k).shadow ψ) s φ = ∑' b, p b * mean h ((k b).shadow ψ) s φ := mean_draw ..
theorem sh_ask (c : Q) (k : R c → Tree S Q R α) :
    mean h ((Tree.ask c k).shadow ψ) s φ = ∑' r, h c s r * mean h ((k r.1).shadow ψ) r.2 φ := mean_ask h c (fun r => (k r).shadow ψ) s φ
theorem sh_act (m op) (k : Fin (m + 1) → Tree S Q R α) :
    mean h ((Tree.act m op k).shadow ψ) s φ = ∑' o, born op ψ o * mean h ((k o).shadow ((op o).mulVec ψ)) s φ := mean_draw ..
theorem sh_layer (l f) (k : Tree S Q R α) : mean h ((Tree.layer l f k).shadow ψ) s φ =
    ∑' r, lawWith h (every f) s r * mean h (k.shadow (shift l r.1 ψ)) r.2 φ := fin_mean_bind h _ (fun v => k.shadow (shift l v ψ)) s φ
end
variable (h : (c : Call X K) → τ → PMF (c.Reply Y B × τ)) (φ : α × τ → ℝ≥0∞)
theorem stop_mono (l : F ⊆ F') (ψ s) : mean h ((stop F t).shadow ψ) s (kept φ) ≤ mean h ((stop F' t).shadow ψ) s (kept φ) := by
  induction t generalizing ψ s with
  | ret a => exact le_rfl
  | draw p k ih => simp only [stop, sh_draw]; exact weighted_le _ fun b _ => ih b ψ s
  | ask c k ih =>
    unfold stop
    by_cases a : c.In F
    · rw [if_pos a, if_pos (a.mono l), sh_ask, sh_ask]; exact weighted_le _ fun r _ => ih r.1 ψ r.2
    · rw [if_neg a, sh_ret]; exact zero_le
  | act m op k ih => simp only [stop, sh_act]; exact weighted_le _ fun b _ => ih b _ s
  | layer l' f k ih =>
    unfold stop
    by_cases a : ∀ x, Inside F (f x)
    · rw [if_pos a, if_pos fun x => (a x).mono l, sh_layer, sh_layer]; exact weighted_le _ fun r _ => ih _ r.2
    · rw [if_neg a, sh_ret]; exact zero_le
theorem sup_le (p : PMF β) {x : β → ℝ≥0∞} {v : β → Finset X → ℝ≥0∞} {H : Finset X → ℝ≥0∞} (F : Finset X) (m : ∀ b, Monotone (v b))
    (hx : ∀ b ∈ p.support, x b ≤ ⨆ F, v b F) (hH : ∀ F', F ⊆ F' → H F' = ∑' b, p b * v b F') : ∑' b, p b * x b ≤ ⨆ F, H F := by
  refine (weighted_le p hx).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  simp only [ENNReal.mul_iSup]
  rw [ENNReal.finsetSum_iSup_of_monotone (f := fun b F => p b * v b F) fun b _ _ l => mul_le_mul_right (m b l) _]
  refine iSup_le fun G => le_iSup_of_le (G ∪ F) ?_
  rw [hH _ Finset.subset_union_right]
  exact (Finset.sum_le_sum fun b _ => mul_le_mul_right (m b Finset.subset_union_left) _).trans (ENNReal.sum_le_tsum s)
theorem stop_sup {o q d n} (c : t.Caps o (Law.Plain (· matches .ask _) · 1) q d n) (ψ s) :
    mean h (t.shadow ψ) s φ ≤ ⨆ F, mean h ((stop F t).shadow ψ) s (kept φ) := by
  induction t generalizing ψ s q d n with
  | ret a => refine le_iSup_of_le ∅ ?_; rw [stop, sh_ret, sh_ret]; exact le_rfl
  | draw p k ih =>
    rw [sh_draw]
    exact sup_le p ∅ (fun b _ _ l => stop_mono (k b) h φ l ψ s) (fun b hb => ih b (c b hb) ψ s) fun _ _ => by rw [stop, sh_draw]
  | ask x k ih =>
    obtain ⟨F, hF⟩ : ∃ F, x.In F := by
      rcases x with x | x | x
      exacts [⟨{x}, Finset.mem_singleton_self x⟩, ⟨{x}, Finset.mem_singleton_self x⟩, ⟨∅, trivial⟩]
    rw [sh_ask]
    exact sup_le _ F (fun r _ _ l => stop_mono (k r.1) h φ l ψ r.2) (fun r _ => ih r.1 (c.2 _) ψ r.2)
      fun F' l => by rw [stop, if_pos (hF.mono l), sh_ask]
  | act m op k ih =>
    rw [sh_act]
    exact sup_le _ ∅ (v := fun b F => mean h ((stop F (k b)).shadow ((op b).mulVec ψ)) s (kept φ))
      (fun b _ _ l => stop_mono (k b) h φ l _ s) (fun b _ => ih b (c.2 b) _ s) fun _ _ => by rw [stop, sh_act]
  | layer l f k ih =>
    have (x : S.X) : ∃ F, Inside F (f x) := by
      rcases plain_one (c.1 x) with ⟨a, e⟩ | ⟨y, g, e⟩ <;> rw [e]
      exacts [⟨∅, trivial⟩, ⟨{y}, Finset.mem_singleton_self y, fun _ => trivial⟩]
    choose G hG using this
    rw [sh_layer]
    refine sup_le (lawWith h (every f) s) (Finset.univ.biUnion G)
      (v := fun r F => mean h ((stop F k).shadow (shift l r.1 ψ)) r.2 (kept φ)) (fun r _ _ a => ?_) (fun r _ => ?_) fun F' a => ?_
    · exact stop_mono k h φ a (shift l r.1 ψ) r.2
    · exact ih c.2.2.2 (shift l r.1 ψ) r.2
    · rw [stop, if_pos fun x => (hG x).mono ((Finset.subset_biUnion_of_mem G (Finset.mem_univ x)).trans a), sh_layer]
/-- The run that stops early has paid no more. -/
theorem stop_paid [Fintype Y] [Nonempty Y] (Γ : Game X Y K B σ ι) {cost : σ → ℝ≥0∞}
    (hc : ∀ s k, cost s ≤ ∑' b, Γ.draw s k b * cost (Γ.next s k b)) (ψ u) :
    mean (seen Γ) ((stop F t).shadow ψ) u (paid cost) ≤ mean (seen Γ) (t.shadow ψ) u (paid cost) := by
  induction t generalizing ψ u with
  | ret a => rw [stop, sh_ret, sh_ret]; exact le_rfl
  | draw p k ih => simp only [stop, sh_draw]; exact weighted_le _ fun b _ => ih b ψ u
  | ask c k ih =>
    unfold stop
    split_ifs
    · rw [sh_ask, sh_ask]; exact weighted_le _ fun r _ => ih r.1 ψ r.2
    · rw [sh_ret]; exact rises_run Γ hc ..
  | act m op k ih => simp only [stop, sh_act]; exact weighted_le _ fun b _ => ih b _ u
  | layer l' f k ih =>
    unfold stop
    split_ifs
    · rw [sh_layer, sh_layer]; exact weighted_le _ fun r _ => ih _ r.2
    · rw [sh_ret]; exact rises_run Γ hc ..
end Vrf.Database

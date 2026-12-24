import MaskedHiding.QuantumSeededHops
/-! late queries: tools -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Val Rq Rc Out σ σ' I D : Type} [Fintype B]
namespace QAdv

theorem bud_map (π : σ' → σ) {live : σ → Prop} {tick : σ → Option ℕ → σ} {nx : σ → Rq → Rc → σ}
    {tick' : σ' → Option ℕ → σ'} {nx' : σ' → Rq → Rc → σ'} (h1 : ∀ s e, π (tick' s e) = tick (π s) e)
    (h2 : ∀ s q r, π (nx' s q r) = nx (π s) q r) (A : QAdv B Pt Val Rq Rc Out) : ∀ s d T C N,
    A.BudFree live tick nx (π s) d T C N → A.BudFree (fun s => live (π s)) tick' nx' s d T C N := by
  induction A with
  | done o => intros; trivial
  | call x k ih => intro s d T C N ⟨c, e, b⟩; exact ⟨c, e, fun y => ih _ _ _ _ _ _ (h1 s _ ▸ b y)⟩
  | req q k ih => intro s d T C N ⟨c, e, b⟩; exact ⟨c, e, fun y => ih _ _ _ _ _ _ (h2 s _ _ ▸ b y)⟩
  | query Q k ih => intro s d T C N ⟨c, c', e, e', b⟩; exact ⟨c, c', e, e', ih _ _ _ _ _ (h1 s _ ▸ b)⟩
  | meas n M hM k ih => intro s d T C N b i; exact ih _ _ _ _ _ _ (b i)

variable {late : σ → Prop} {tick : σ → Option ℕ → σ}

theorem quiet_const (hl : ∀ s e, late s → late (tick s e)) (rd : σ × σ' → Pt → Val)
    (O : σ × σ' → Rq → Law (Rc × σ × σ')) (f : σ' → ℝ) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, late s.1 → A.Quiet late tick s.1 →
      A.val rd (fun s e => (tick s.1 e, s.2)) O (fun _ s => f s.2) s ψ = ‖ψ‖ ^ 2 * f s.2 := by
  induction A with
  | done o => intro s ψ _ _; rfl
  | call x k ih => intro s ψ l q; exact ih _ _ _ (hl _ _ l) (q _)
  | req q k ih => intro s ψ l q; exact (q.1 l).elim
  | query Q k ih =>
    intro s ψ l q
    exact (ih (tick s.1 _, s.2) _ (hl _ _ l) q).trans (by rw [LinearIsometryEquiv.norm_map])
  | meas n M hM k ih =>
    intro s ψ l q
    exact (sum_congr rfl fun i _ => ih _ _ _ l (q i)).trans (by rw [← sum_mul, hM])

theorem quiet_early (hl : ∀ s e, late s → late (tick s e)) (rd rd' : σ × List Rq → Pt → Val)
    (e : ∀ s, ¬ late s.1 → rd s = rd' s) (a : Rq → Rc) (f : List Rq → ℝ) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, A.Quiet late tick s.1 →
      A.val rd (fun s e => (tick s.1 e, s.2)) (fun s q => ret (a q, s.1, q :: s.2)) (fun _ s => f s.2) s ψ
      = A.val rd' (fun s e => (tick s.1 e, s.2)) (fun s q => ret (a q, s.1, q :: s.2)) (fun _ s => f s.2) s ψ := by
  induction A with
  | done o => intro s ψ _; rfl
  | call x k ih =>
    intro s ψ q
    by_cases l : late s.1
    · rw [quiet_const hl _ _ _ _ _ _ l q, quiet_const hl _ _ _ _ _ _ l q]
    · simp only [val, e s l]; exact ih _ _ _ (q _)
  | req q k ih => intro s ψ h; simp only [val, E_ret]; exact ih _ (s.1, q :: s.2) _ (h.2 _)
  | query Q k ih =>
    intro s ψ q
    by_cases l : late s.1
    · rw [quiet_const hl _ _ _ _ _ _ l q, quiet_const hl _ _ _ _ _ _ l q]
    · simp only [val, e s l]; exact ih _ _ q
  | meas n M hM k ih => intro s ψ q; exact sum_congr rfl fun i _ => ih _ _ _ (q i)

theorem quiet_congr (rd : σ × List Rq → Pt → Val) (a a' : σ × List Rq → Rq → Rc)
    (e : ∀ s, ¬ late s.1 → a s = a' s) (f) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, A.Quiet late tick s.1 →
      A.val rd (fun s e => (tick s.1 e, s.2)) (fun s q => ret (a s q, s.1, q :: s.2)) f s ψ
      = A.val rd (fun s e => (tick s.1 e, s.2)) (fun s q => ret (a' s q, s.1, q :: s.2)) f s ψ := by
  induction A with
  | done o => intro s ψ _; rfl
  | call x k ih => intro s ψ q; exact ih _ _ _ (q _)
  | req q k ih => intro s ψ h; simp only [val, E_ret, e s h.1]; exact ih _ (s.1, q :: s.2) _ (h.2 _)
  | query Q k ih => intro s ψ q; exact ih _ _ q
  | meas n M hM k ih => intro s ψ q; exact sum_congr rfl fun i _ => ih _ _ _ (q i)

def ovr (key : Rq → I) : List (Rq × D) → (I → D) → I → D
  | [], F => F
  | e :: l, F => fun i => if key e.1 = i then e.2 else ovr key l F i

theorem over_ne (key : Rq → I) (F : I → D) (k : I) (d : D) (i : I) (h : i ≠ k) :
    ∀ l : List (Rq × D), ovr key l (Function.update F k d) i = ovr key l F i
  | [] => Function.update_of_ne h _ _
  | e :: l => by simp only [ovr, over_ne key F k d i h l]

theorem over_upd (key : Rq → I) (F : I → D) (q : Rq) (d : D) :
    ∀ l : List (Rq × D), look key q l ≠ none → ovr key l (Function.update F (key q) d) = ovr key l F
  | [], h => (h rfl).elim
  | e :: l, h => by
    funext i
    simp only [ovr]
    split_ifs with c
    · rfl
    · by_cases z : key e.1 = key q
      · exact over_ne key F _ d i (fun n => c (z.trans n.symm)) l
      · rw [over_upd key F q d l (by simpa [look, z] using h)]

theorem over_mix (key : Rq → I) (F F' : I → D) : ∀ l : List (Rq × D), (∀ e ∈ l, e.2 = F (key e.1)) →
    ovr key l F' = fun i => if ∃ q ∈ l.map Prod.fst, key q = i then F i else F' i
  | [], _ => by simp [ovr]
  | e :: l, h => by
    funext i
    simp only [ovr, over_mix key F F' l fun e m => h e (by simp [m]), List.map_cons, List.mem_cons,
      exists_eq_or_imp]
    by_cases c : key e.1 = i
    · simp [c, h e (by simp)]
    · simp only [c, false_or, if_false]

theorem lazy_mix [Finite I] [Finite D] [Nonempty D] (key : Rq → I) (att : Rq → D → Rc)
    (hl : ∀ s e, late s → late (tick s e)) (Tb : σ → (I → D) → Pt → Val)
    (hT : ∀ s F F', ¬ late s → Tb s F = Tb s F') (f : Out → ℝ) (A : QAdv B Pt Val Rq Rc Out) (s ψ)
    (hq : A.Quiet late tick s) :
    ((unif (I → D)).E fun F => A.val (fun s : σ × List Rq => Tb s.1 F) (fun s e => (tick s.1 e, s.2))
        (fun s q => ret (att q (F (key q)), s.1, q :: s.2)) (fun o _ => f o) (s, []) ψ)
      = (unif (I → D)).E fun F => (unif (I → D)).E fun F' => A.val (fun s : σ × List Rq =>
          Tb s.1 fun i => if ∃ q ∈ s.2, key q = i then F i else F' i) (fun s e => (tick s.1 e, s.2))
        (fun s q => ret (att q (F (key q)), s.1, q :: s.2)) (fun o _ => f o) (s, []) ψ := by
  have sim : ∀ F F' : I → D, A.val (fun s : σ × List (Rq × D) => Tb s.1 (ovr key s.2 F'))
      (fun s e => (tick s.1 e, s.2)) (memo key att fun q => ret (F (key q))) (fun o _ => f o) (s, []) ψ
      = A.val (fun s : σ × List Rq =>
          Tb s.1 fun i => if ∃ q ∈ s.2, key q = i then F i else F' i) (fun s e => (tick s.1 e, s.2))
        (fun s q => ret (att q (F (key q)), s.1, q :: s.2)) (fun o _ => f o) (s, []) ψ := by
    intro F F'
    refine val_sim (fun s : σ × List (Rq × D) => (s.1, s.2.map Prod.fst)) (fun s => ∀ e ∈ s.2, e.2 = F (key e.1))
      (fun s i => ?_) (fun s e i => ?_) (fun s q i => ?_) (fun _ _ _ => ?_) A (s, []) ψ (by simp)
    · simp only [over_mix key F F' s.2 i]
    · exact ⟨rfl, i⟩
    · rw [memo_ret key att F s q i]
      refine ⟨ext_E fun f => by simp, fun a m => ?_⟩
      rw [← supp_ret m]; simpa using i
    · rfl
  have a := lazyQ key att hl (fun F s => Tb s.1 (ovr key s.2 F)) (fun F F' s l => hT _ _ _ l)
    (fun F q d s h => by simp only [over_upd key F q d s.2 h]) (fun o _ => f o) A (s, []) ψ hq
  have b := fun F' => lazyQ key att hl (fun _ s => Tb s.1 (ovr key s.2 F')) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun o _ => f o) A (s, []) ψ hq
  simp only [E_const, sim] at a b
  simp only [ite_self, ← b] at a
  rw [E_comm]; exact a
end QAdv

theorem condLe_of {Ω : Type} {μ : Law Ω} {R : Ω → Ω → Prop} (hR : ∀ a b, R a b) {p : Ω → Prop} {P : ℝ}
    (h : μ.Pr p ≤ P) : CondLe μ R p P := fun φ φ0 m => condLe_top h φ φ0 fun a b _ => m a b (hR a b)

theorem swap_pair {X Y : Type} [Finite X] [Finite Y] [Nonempty Y] (S : X → Prop) (f : (X → Y) → (X → Y) → ℝ) :
    ((unif (X → Y)).E fun a => (unif (X → Y)).E fun b => f a fun x => if S x then b x else a x)
    = (unif (X → Y)).E fun a => (unif (X → Y)).E fun b => f (fun x => if S x then b x else a x) a := by
  have inv : Function.Involutive fun p : (X → Y) × (X → Y) =>
      (fun x => if S x then p.2 x else p.1 x, fun x => if S x then p.1 x else p.2 x) := fun p => by
    ext x <;> by_cases c : S x <;> simp [c]
  have := E_unif_inj inv.injective fun p => f p.1 fun x => if S x then p.2 x else p.1 x
  rw [E_unif_prod, E_unif_prod] at this
  rw [← this]
  refine E_congr _ fun a => E_congr _ fun b => ?_
  congr 1; funext x; by_cases c : S x <;> simp [c]
end MaskedHiding

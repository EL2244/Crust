import Ledger.PlacesStep
import Ledger.SideMatchingRules
/-! Late matching. u s b π is a weight for side s, output b and order coins π. 𝓑 is the set of matchings that are
still admissible; every observation so far is invariant under each of them. -/
namespace PrivacyGame
open Hide Finset
abbrev Mat := Nat → Equiv.Perm Nat
abbrev Wt := Bool → Bool → List (List Nat) → ℚ
variable {N : Nat} {sh : Hide.Sh} {𝓑 𝓑' : Mat → Prop}
structure Bal (N : Nat) (sh : Hide.Sh) (𝓑 : Mat → Prop) (u : Wt) : Prop where
  nn : ∀ s b π, 0 ≤ u s b π
  two : 0 < N → ∀ s π, u s true π + u s false π ≤ 1
  eq : ∀ b (X : Finset (List (List Nat))) (w : Bool → _ → ℚ), (∀ π, π ∈ X ↔ Fits N sh π) →
    (∀ σ, 𝓑 σ → ∀ π ∈ X, w false π = w true (act σ π)) →
    ∑ π ∈ X, w false π * u false b π = ∑ π ∈ X, w true π * u true b π
def KeepsAll (sh : Hide.Sh) (σ : Mat) : Prop := ∀ p x, sh[p]? = some x → Keeps (σ p) x.1
theorem Bal.mono {u} (h : Bal N sh 𝓑' u) (g : ∀ σ, 𝓑' σ → 𝓑 σ) : Bal N sh 𝓑 u :=
  ⟨h.nn, h.two, fun b X w hX hw => h.eq b X w hX fun σ a => hw σ (g σ a)⟩
theorem Bal.ret (a : Bool) (h : ∃ σ, 𝓑 σ ∧ KeepsAll sh σ) : Bal N sh 𝓑 fun _ b _ => if a = b then 1 else 0 := by
  obtain ⟨σ, s, k⟩ := h
  refine ⟨fun _ _ _ => by split <;> simp, fun _ _ _ => by cases a <;> simp, fun b X w hX hw => ?_⟩
  have k' : ∀ p x, sh[p]? = some x → Keeps (σ p).symm x.1 := fun p x e => (k p x e).symm
  refine sum_nbij' (act σ) (act fun p => (σ p).symm) (fun π m => (hX _).2 (((hX _).1 m).act k).1)
    (fun π m => (hX _).2 (((hX _).1 m).act k').1) (fun π m => (((hX _).1 m).act k).2)
    (fun π m => (((hX _).1 m).act k').2) fun π m => ?_
  rw [hw σ s π m]
theorem Bal.zero : Bal N sh 𝓑 fun _ _ _ => 0 := ⟨fun _ _ _ => le_rfl, fun _ _ _ => by simp, by simp⟩
theorem Bal.coin {u : Nat → Wt} (h : ∀ v, Bal N sh 𝓑 (u v)) : Bal N sh 𝓑 fun s b π => avg N fun v => u v s b π := by
  refine ⟨fun _ _ _ => avg_nn fun v => (h v).nn _ _ _, fun hN _ _ => avg_two hN fun v => (h v).two hN _ _,
    fun b X w hX hw => ?_⟩
  simp only [avg, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm, sum_comm (s := X)]
  congr 1; exact sum_congr rfl fun v _ => (h v).eq b X w hX hw
theorem Bal.obs {α : Type} {u : α → Wt} (f : Bool → List (List Nat) → α)
    (g : ∀ σ, 𝓑 σ → ∀ π, Fits N sh π → f false π = f true (act σ π)) (h : ∀ v, Bal N sh 𝓑 (u v)) :
    Bal N sh 𝓑 fun s b π => u (f s π) s b π := by
  classical
  refine ⟨fun _ _ _ => (h _).nn _ _ _, fun hN _ _ => (h _).two hN _ _, fun b X w hX hw => ?_⟩
  refine split_sum X f w (fun s v π => u v s b π) fun v => ?_
  refine (h v).eq b X (fun s π => if f s π = v then w s π else 0) hX fun τ a π m => ?_
  simp only [hw τ a π m, g τ a π ((hX π).1 m)]
theorem Bal.plan {n m u} (h : Bal N (sh ++ [(n, m)]) 𝓑 u) :
    Bal N sh 𝓑 fun s b π => draws N n [] fun c => u s b (π ++ [c]) := by
  refine ⟨fun _ _ _ => draws_nn (fun _ => h.nn _ _ _) _ _, fun hN _ _ => draws_two hN (fun _ => h.two hN _ _) _ _,
    fun b X w hX hw => ?_⟩
  let X' := (X ×ˢ (Vec N n).filter List.Nodup).image fun x => x.1 ++ [x.2]
  have e : ∀ s, ∑ π ∈ X, w s π * (draws N n [] fun c => u s b (π ++ [c])) =
      (∑ π ∈ X', w s π.dropLast * u s b π) / (N : ℚ) ^ n := by
    intro s
    rw [sum_image (by rintro ⟨⟩ _ ⟨⟩ _ e; simpa using List.append_inj' e rfl), sum_product, sum_div]
    apply sum_congr rfl; intro π _
    simp only [draws_eq _ n [] .nil, List.nil_append, List.dropLast_concat, ← mul_sum, sum_filter, mul_div_assoc]
  rw [e, e]; congr 1
  refine h.eq b X' (fun s π => w s π.dropLast) (fun π => ?_) ?_
  · simp only [X', mem_image, mem_product, mem_filter, hX, mem_Vec, Fits, List.map_append]
    constructor
    · rintro ⟨⟨π, c⟩, ⟨⟨a, b⟩, ⟨l, d⟩, e⟩, rfl⟩
      refine ⟨by simp_all, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact b x hx
      · rw [List.mem_singleton.1 hx]; exact ⟨e, d⟩
    · rintro ⟨a, b⟩
      rcases List.eq_nil_or_concat π with rfl | ⟨π, c, rfl⟩
      · simp at a
      · rw [List.concat_eq_append] at *
        rw [List.map_append] at a
        have := List.append_inj' a rfl
        exact ⟨(π, c), ⟨⟨this.1, fun x hx => b x (by simp [hx])⟩, ⟨by simpa using this.2, (b c (by simp)).2⟩,
          (b c (by simp)).1⟩, rfl⟩
  · intro τ a π' m'
    obtain ⟨⟨π, c⟩, m2, rfl⟩ := mem_image.1 m'
    simp only [List.dropLast_concat, hw τ a π (mem_product.1 m2).1, act, List.mapIdx_concat]
theorem Bal.sides {u} (h : Bal N [] 𝓑 u) (b) : u false b [] = u true b [] := by
  simpa using h.eq b {[]} (fun _ _ => 1) (fun π => by simp [Fits]; rintro rfl; simp) (by simp)
theorem perm_act' {π σ p x} (h : Fits N sh π) (hx : sh[p]? = some x) (k : Keeps (σ p) x.1) :
    (perm ((act σ π).getD p [])).map (σ p) = perm (π.getD p []) := by
  obtain ⟨c, e, l⟩ := h.get hx
  simp only [List.getD, act, List.getElem?_mapIdx, e, Option.map_some, Option.getD_some]
  exact perm_relabel (l ▸ k) (h.2 c (List.mem_of_getElem? e)).1
/-- a map that permutes the numbers below n extends to a permutation -/
theorem permOf {n} {f : Nat → Nat} (h : ((List.range n).map f).Perm (List.range n)) :
    ∃ σ : Equiv.Perm Nat, Keeps σ n ∧ ∀ i < n, σ i = f i := by
  have lt : ∀ i < n, f i < n := fun i hi => List.mem_range.1 (h.subset (List.mem_map_of_mem (List.mem_range.2 hi)))
  have inj : ∀ i < n, ∀ j < n, f i = f j → i = j := fun i hi j hj =>
    List.inj_on_of_nodup_map (h.nodup_iff.2 List.nodup_range) (List.mem_range.2 hi) (List.mem_range.2 hj)
  let g := fun i => if i < n then f i else i
  have bij : Function.Bijective g := by
    constructor
    · intro i j e; simp only [g] at e
      split at e <;> split at e
      · exact inj _ ‹_› _ ‹_› e
      · have := lt i ‹_›; omega
      · have := lt j ‹_›; omega
      · exact e
    · intro j
      by_cases hj : j < n
      · obtain ⟨i, hi, e⟩ := List.mem_map.1 (h.symm.subset (List.mem_range.2 hj))
        exact ⟨i, by simp [g, List.mem_range.1 hi, e]⟩
      · exact ⟨j, by simp [g, hj]⟩
  refine ⟨.ofBijective g bij, fun i => ?_, fun i hi => by simp [g, hi]⟩
  by_cases hi : i < n <;> simp [g, hi, lt]

/-! ## One weight bounds the plays of both sides -/
open PrunedLedger
variable {η ι : Type} {ω : K Tag Nat → Nat} {tm : ι → T} {p p' : Bool → η → Play Tag} {I I' : Hid η ι → Prop}
def Sim (N : Nat) (ω : K Tag Nat → Nat) (tm : ι → T) (sh : Hide.Sh) (𝓑 : Mat → Prop) (p : Bool → η → Play Tag) (I : Hid η ι → Prop) : Prop :=
  ∃ u, Bal N sh 𝓑 u ∧ ∀ b σ n, I σ → σ.Fix ω tm n → UB N ω b (p σ.s σ.h) (σ.L tm) σ.ans n (u σ.s b σ.π)
theorem Sim.mono (h : Sim N ω tm sh 𝓑 p' I') (g : ∀ σ n, I σ → σ.Fix ω tm n → I' σ ∧ ∀ b u,
    UB N ω b (p' σ.s σ.h) (σ.L tm) σ.ans n u → UB N ω b (p σ.s σ.h) (σ.L tm) σ.ans n u) : Sim N ω tm sh 𝓑 p I :=
  let ⟨t, w, h⟩ := h; ⟨t, w, fun b σ n i F => (g σ n i F).2 _ _ (h b σ n (g σ n i F).1 F)⟩
/-- the hidden state and the names of nodes may change -/
theorem Sim.move (h : Sim N ω tm sh 𝓑 p' I') (g : ∀ σ n, I σ → σ.Fix ω tm n → ∃ h D, I' { σ with h := h, D := D } ∧
    Hid.L tm { σ with h := h, D := D } = σ.L tm ∧ ∀ b u,
    UB N ω b (p' σ.s h) (σ.L tm) σ.ans n u → UB N ω b (p σ.s σ.h) (σ.L tm) σ.ans n u) : Sim N ω tm sh 𝓑 p I :=
  let ⟨t, w, h⟩ := h; ⟨t, w, fun b σ n i F => by
    obtain ⟨h', D, i', e, g⟩ := g σ n i F
    exact g _ _ (e ▸ h b _ n i' (by unfold Hid.Fix; rw [e]; exact F))⟩
theorem Sim.weak (h : Sim N ω tm sh 𝓑 p I') (g : ∀ σ n, I σ → σ.Fix ω tm n → I' σ) : Sim N ω tm sh 𝓑 p I :=
  h.mono fun σ n i F => ⟨g σ n i F, fun _ _ h => h⟩
theorem Sim.shrink (h : Sim N ω tm sh 𝓑' p I) (g : ∀ σ, 𝓑' σ → 𝓑 σ) : Sim N ω tm sh 𝓑 p I :=
  let ⟨t, w, h⟩ := h; ⟨t, w.mono g, h⟩
theorem Sim.ret (a : Bool) (h : ∃ σ, 𝓑 σ ∧ KeepsAll sh σ) : Sim N ω tm sh 𝓑 (fun _ _ => .ret a) I :=
  ⟨_, .ret a h, fun _ _ _ _ _ => le_rfl⟩
theorem Sim.void (h : ∀ σ n, I σ → σ.Fix ω tm n → False) : Sim N ω tm sh 𝓑 p I :=
  ⟨_, .zero, fun _ σ n i F => (h σ n i F).elim⟩
/-- a fact that holds in every state may be assumed -/
theorem Sim.assume {c : Prop} (g : ∀ σ n, I σ → σ.Fix ω tm n → c) (h : c → Sim N ω tm sh 𝓑 p I) :
    Sim N ω tm sh 𝓑 p I := by
  by_cases e : c
  exacts [h e, .void fun σ n i F => e (g σ n i F)]
theorem Sim.det {α} {m : Bool → η → M α} {a : α} {k : Bool → η → α → Play Tag}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → Det n (m σ.s σ.h) a) (h : Sim N ω tm sh 𝓑 (fun s h => k s h a) I) :
    Sim N ω tm sh 𝓑 (fun s h => m s h (k s h)) I :=
  h.mono fun σ n i F => ⟨i, fun _ _ t => g σ n i F _ _ _ _ _ _ _ t⟩
theorem Sim.bind {α β} {m : Bool → η → M α} {f : Bool → η → α → M β} {k : Bool → η → β → Play Tag}
    (h : Sim N ω tm sh 𝓑 (fun s h => m s h fun a => f s h a (k s h)) I) :
    Sim N ω tm sh 𝓑 (fun s h => (m s h >>= f s h) (k s h)) I := h
theorem Sim.detB {α β} {m : Bool → η → M α} {f : Bool → η → α → M β} {a : α} {k : Bool → η → β → Play Tag}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → Det n (m σ.s σ.h) a) (h : Sim N ω tm sh 𝓑 (fun s h => f s h a (k s h)) I) :
    Sim N ω tm sh 𝓑 (fun s h => (m s h >>= f s h) (k s h)) I :=
  Sim.det (m := m) (k := fun s h a => f s h a (k s h)) g h
theorem Sim.ask {t a v} {k : Bool → η → Nat → Play Tag}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → n (.h t (a.map .w)) = .w v ∧ I' (σ.hear v))
    (h : Sim N ω tm sh 𝓑 (fun s h => k s h v) I') : Sim N ω tm sh 𝓑 (fun s h => .ask t a (k s h)) I :=
  let ⟨T, w, h⟩ := h
  ⟨T, w, fun b σ n i F => ⟨w.nn _ _ _, fun v' F' e => by
    have := (g σ n i F).1.symm.trans e; cases this
    exact h b (σ.hear v) n (g σ n i F).2 F'⟩⟩
theorem DetOf.shw {n : T → T} {x v} (g : n x = .w v) : Det n (shw x) v :=
  fun _ _ _ _ _ _ _ h => ⟨fun v' e => by cases g.symm.trans e; exact h, fun c => absurd (g ▸ trivial) c⟩
theorem Sim.new {x : Bool → η → ι} {k : Bool → η → Nat → Play Tag} {J : Nat → Hid η ι → Prop}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → Sec n (tm (x σ.s σ.h)) ∧ ∀ v, J v (σ.add (x σ.s σ.h) v))
    (h : ∀ v, Sim N ω tm sh 𝓑 (fun s h => k s h v) (J v)) :
    Sim N ω tm sh 𝓑 (fun s h => .shw (tm (x s h)) (k s h)) I := by
  choose T w h using h
  exact ⟨_, .coin w, fun b σ n i F => ⟨fun v e => absurd (e ▸ trivial) (g σ n i F).1, fun _ =>
    ⟨_, le_rfl, fun v _ => ⟨(w v).nn _ _ _, fun n' F' => h v b (σ.add _ v) n' ((g σ n i F).2 v) F'⟩⟩⟩⟩
theorem Sim.obs {α : Type} (f : Bool → List (List Nat) → α)
    (g : ∀ σ, 𝓑 σ → ∀ π, Fits N sh π → f false π = f true (act σ π))
    (h : ∀ v, Sim N ω tm sh 𝓑 p fun σ => I σ ∧ f σ.s σ.π = v) : Sim N ω tm sh 𝓑 p I := by
  choose T w h using h
  exact ⟨_, .obs f g w, fun b σ n i F => h _ b σ n ⟨i, rfl⟩ F⟩
theorem Sim.dec {x : Bool → η → T} {k : Bool → η → Nat → Play Tag}
    (h : Sim N ω tm sh 𝓑 (fun s h => .shw (x s h) (k s h)) I) :
    Sim N ω tm sh 𝓑 (fun s h => .dec (x s h) (k s h)) I := h.mono fun _ _ i _ => ⟨i, fun _ _ g => g⟩
theorem Sim.plan {k m} {x : Bool → η → Nat → ι} {upd : Bool → η → List Nat → η}
    (g : ∀ σ c n, I σ → c.length < k → Hid.Fix ω tm { σ with D := ext (x σ.s σ.h) c ++ σ.D } n →
      Sec n (tm (x σ.s σ.h c.length)))
    (g' : ∀ σ c, I σ → c.length = k →
      I' { σ with π := σ.π ++ [c], h := upd σ.s σ.h c, D := ext (x σ.s σ.h) c ++ σ.D })
    (h : Sim N ω tm (sh ++ [(k, m)]) 𝓑 p I') : Sim N ω tm sh 𝓑
      (fun s h => each (fun i => PrunedLedger.dec (tm (x s h i))) (List.range k) fun c => p s (upd s h c)) I := by
  obtain ⟨t, w, h⟩ := h
  refine ⟨_, w.plan, fun b σ n i F => ?_⟩
  have key : ∀ r c n, c.length + r = k → Hid.Fix ω tm { σ with D := ext (x σ.s σ.h) c ++ σ.D } n →
      UB N ω b (each (fun i => PrunedLedger.dec (tm (x σ.s σ.h i))) (List.range' c.length r)
        fun c' => p σ.s (upd σ.s σ.h (c ++ c'))) (Hid.L tm { σ with D := ext (x σ.s σ.h) c ++ σ.D }) σ.ans n
        (draws N r c fun c => t σ.s b (σ.π ++ [c])) := by
    intro r
    induction r with
    | zero => intro c n e F; have := h b _ n (g' σ c i e) F; simpa [each, pure, draws, Hid.L] using this
    | succ r ih =>
      intro c n e F
      refine ⟨fun v a => absurd (a ▸ trivial) (g σ c n i (by omega) F), fun _ => ⟨_, le_rfl, fun v _ =>
        ⟨by split; exacts [le_rfl, draws_nn (fun _ => w.nn _ _ _) _ _], fun n' F' => ?_⟩⟩⟩
      have nv : v ∉ c := fun m => by
        have := (List.nodup_cons.1 (List.nodup_cons.1 F'.nodup).2).1
        apply this; simp [Hid.L, PrunedLedger.ext, Function.comp_def, m]
      have e2 : ext (x σ.s σ.h) (c ++ [v]) = (x σ.s σ.h c.length, v) :: ext (x σ.s σ.h) c := by
        simp [PrunedLedger.ext, List.zipIdx_append]
      have := ih (c ++ [v]) n' (by simp; omega) (by rw [e2]; exact F')
      rw [e2] at this
      simp only [if_neg nv, List.length_append, List.length_singleton, List.append_assoc] at this ⊢
      exact this
  rw [List.range_eq_range']; exact key k [] n (by simp) F
end PrivacyGame

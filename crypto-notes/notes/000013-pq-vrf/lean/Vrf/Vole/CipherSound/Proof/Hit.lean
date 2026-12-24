import Vrf.Vole.CipherSound.Proof.Play
/-! # The named call ends a chain and is lucky -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype Equiv Function
variable {X : Type} {RX : X → Type} {P : Params} {b : Bool} {A : Split P RX} {a : Blk → Perm Blk} {n ε : ℝ} {D : P.R.Doom ε}
  {e : Blk ≃ Ctr × RestB} {π : Dg → Perm (Ctr × RestB)}

theorem last_val {t : Table (V P)} {h i c} (l : val t ((chain P).last h i) = some c) :
    low (t (.inr (.inr (h, true, num i.val)))) < P.thr ∧ t (.inl (.delta h i)) = c := by
  simp only [chain, val_bind, val_ite, val_map, val_pure] at l
  split_ifs at l with u
  exact ⟨u, Option.some.inj l⟩
theorem lucky_cases {C : Vole.Chain P.R (V P) Dg P.S.First} {t s σ f q l S} (h : C.Lucky t s σ f q l S D) :
    let A := P.R.passLine s () S (C.c₁ t s σ f l).1 l.α (C.β t s σ f q l)
    P.R.LuckyLine s () S (C.c₁ t s σ f l).1 ∨ P.R.LuckyChi s () A [((), ())] (C.χ t s σ f q l) ∨
      LuckyLast A (P.R.batch s () [((), ())] (C.χ t s σ f q l)) l.a (C.a₀ t s σ f q l) l.c := by
  rcases h with h | ⟨r, z, -⟩ | h
  exacts [.inl h, absurd z (Nat.not_lt_zero _), .inr h]
theorem no_chi (h : P.nh = 0) {s A l χ} : ¬ P.R.LuckyChi s () A l χ := fun u =>
  u.1.elim fun (k : Fin P.nh) _ => absurd k.2 (by omega)
theorem no_batch (h : P.nh = 0) {s l χ} : P.R.batch s () l χ = 0 := funext fun _ =>
  Finset.sum_eq_zero fun (k : Fin P.nh) _ => absurd k.2 (by omega)
theorem chained {g : Table (V₂ RX P)} {x : Ctx P} {k : Z₂ P X} {h₃} (m : Matches b x (fun j => .inl (.inl (x.point j))) k)
    (hk : stage b k ≤ top b ∨ ∃ i, k = .inr (h₃, i))
    (s : g (.inl (.inl (.salt x.name))) = x.σ) (d : ∀ i, g (.inl (.inl (.lane (P.lane x.f.1 i)))) = x.d i)
    (h₁ : g (.inl (.inl (.first x.σ x.d x.y x.f.2.1 x.f.2.2))) = x.h₁) (h₂ : g (.inl (.inl (.second x.h₁ x.α x.β))) = x.h₂)
    (h₃' : (if b then x.h₂ else g (.inl (.inl (.third x.h₂ x.A x.a₀)))) = h₃) (i : Fin 12) (hi : i.val < stage b k) :
    linkAt (X := X) (.inl (.inl (x.point i))) i ∧ head _ (g (.inl (.inl (x.point i)))) =
      input i (pick b (fun j : Fin 12 => .inl (.inl (x.point j))) k (if i.val ≤ 8 then 9 else i + 1)) := by
  have t := top_le (b := b)
  have nine : 9 ≤ stage b k := by
    rcases k with (z | z) | z
    · cases z <;> simp [stage] at hi ⊢
    · simp [stage] at hi
    · simp [stage]; omega
  obtain ⟨i, l⟩ := i
  have up : stage b k ≤ top b + 1 := hk.elim (by omega) fun ⟨_, e⟩ => e ▸ le_rfl
  by_cases c : i = top b
  · subst c
    obtain ⟨j, rfl⟩ := hk.resolve_left (by simpa using hi)
    cases b
    exacts [⟨rfl, h₃'⟩, ⟨rfl, h₂.trans h₃'⟩]
  rw [m _ (by split_ifs <;> [exact nine; exact hi]) (by split_ifs <;> simp only at * <;> omega)]
  have : i ≤ 10 := by simp only at hi; omega
  interval_cases i <;> first | exact ⟨rfl, s⟩ | exact ⟨by simp [Ctx.point, linkAt], d _⟩ | exact ⟨rfl, h₁⟩ | exact ⟨rfl, h₂⟩
attribute [local irreducible] num low Rel.LuckyLine Rel.LuckyChi LuckyLast Rel.passLine Rel.batch pts in
theorem trace_hit (ok : P.Sound) (fl : Flat P b) (okA : A.Ok) (g : Table (V₂ RX P)) {y : P.St × Proof (A.opsB b)} {m k} (v : val (up e a π g) (traceB A a n D y) = some (m, k))
    (good : GoodB P a n (aes e π g)) : (links b A e a π n).Hit g m k := by
  simp only [traceB, val_bind, val_left, val_pure, inner_val] at v
  set t : Table (V P) := fun z => up e a π g (.inl z)
  rcases ev : val t ((ops P).recover (t (.inl (.salt (A.salt y.1)))) (plainProof A y.2)) with _ | ⟨f, q⟩
  · rw [ev] at v; cases v
  rw [ev, Option.map_some, Option.bind_some] at v
  have H := rest_val (A := A) t y (t (.inl (.salt (A.salt y.1)))) (saltKeys t (t (.inl (.salt (A.salt y.1))))) f q
  dsimp only at H v
  generalize val t (restB A y _ _ f q) = r at H v
  obtain ⟨hn, hy, hσ, rfl, hκ, hα, hA, hd, h₁, h₂, h₃, hM, hχ, hl, cM, cβ, cχ, ca, ch⟩ := H
  split_ifs at v with pass
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj v)
  obtain ⟨c0, l, s, u, few⟩ := pass
  rw [← okA.joins, ← hy, ← hn] at s ⊢
  rw [← hσ] at ev hκ h₁ cM cβ cχ ca ch
  have es : (res A e a π g r.x).1 = y.1 := s
  have eP : r.x.all a (aes e π g) = pts (bothOf a) r.κ r.x.f := by rw [hκ]; rfl
  have eM : mat (counterMode (ctr₁ P) (aes e π g) r.x.h₁) = r.M := hM.symm
  have eχ (hb : b = false) : (fun k : P.R.NH => P.toK (counterMode (ctr₂ P) (aes e π g) r.x.h₂ k)) = r.χ := by
    subst hb; exact (hχ.trans (chi_val t _)).symm
  replace h₃ : (if b then r.x.h₂ else t (.inl (.third r.x.h₂ r.x.A r.x.a₀))) = r.h₃ := by cases b <;> exact h₃
  have mem : (y.2.later.c, q) ∈ pts (bothOf a) r.κ r.x.f := by
    rw [hκ]; exact (pts_eq t r.x.σ r.x.f).ge ⟨plainProof A y.2, rfl, ev⟩
  have lucky := (unlucky _ _ _ _ _ _ (A.opsB b).C t y.1 r.x.σ r.x.f q y.2.later ε D _ ok.lift ok.graded mem c0).2.2 u
  replace lucky : P.R.LuckyLine y.1 () (pts (bothOf a) r.κ r.x.f) r.M ∨
      P.R.LuckyChi y.1 () (P.R.passLine y.1 () (pts (bothOf a) r.κ r.x.f) r.M r.x.α r.x.β) [((), ())] r.χ ∨
      LuckyLast (P.R.passLine y.1 () (pts (bothOf a) r.κ r.x.f) r.M r.x.α r.x.β) (P.R.batch y.1 () [((), ())] r.χ)
        r.x.A r.x.a₀ y.2.later.c := by
    rw [cM, cβ, cχ, ca, hα, hA]
    exact lucky_cases lucky
  have tp := top_le (b := b)
  have hm : Matches b r.x (fun j => .inl (.inl (r.x.point j)))
      (choice A a y r (used (val (up e a π g) (logged (A.resolve (A.join r.x.name r.x.y)))).2)) := fun j b' c => by
    unfold pick; split_ifs with w
    · rfl
    · obtain rfl : j = _ := le_antisymm b' (not_lt.1 fun z => w ⟨z, by omega⟩)
      revert c; unfold choice; dsimp only; split_ifs <;> first | exact fun _ => rfl | exact fun c => absurd c (by simp [stage])
  refine ⟨chained (h₃ := r.h₃) hm ?_ (by rw [hn]; exact hσ.symm) hd h₁ h₂ h₃, r.x, hm, ?_⟩
  · unfold choice; dsimp only; split_ifs with _ w₂ w₃
    exacts [.inl (by simp [stage]; omega), .inl (by simp [stage]; omega), .inl (by
      cases b
      exacts [le_rfl, (w₂ (.inr ⟨rfl, w₃⟩)).elim]), .inr ⟨_, rfl⟩]
  unfold choice; dsimp only
  split_ifs with w₁ w₂ w₃
  · refine ⟨good, ?_⟩
    change r.x.L₁ _ _ _ _ (t (.inl (.first ..)))
    rw [h₁, Ctx.L₁, es, eP, eM]; exact ⟨few, w₁⟩
  · cases b
    · refine ⟨good, ?_⟩
      change r.x.L₂ _ _ _ (t (.inl (.second ..)))
      rw [h₂, Ctx.L₂, Ctx.passed, es, eP, eM, eχ rfl]; exact w₂.resolve_right (nomatch ·.1)
    · change r.x.L₃ _ _ (t (.inl (.second ..)))
      rw [h₂.trans h₃]
      exact (w₂.resolve_left (no_chi (fl rfl).2)).2
  · cases b
    swap
    · exact (w₂ (.inr ⟨rfl, w₃⟩)).elim
    refine ⟨rfl, ?_⟩
    change r.x.L₃ _ _ (t (.inl (.third ..)))
    rw [show t (.inl (.third ..)) = _ from h₃]; exact w₃
  · obtain ⟨l₁, l₂⟩ := last_val (hl.symm.trans l)
    refine ⟨w₃, l₁, ?_⟩
    change r.x.L₄ _ _ _ _ (t (.inl (.delta ..)))
    have last := (lucky.resolve_left w₁).resolve_left fun u => w₂ (.inl u)
    rw [l₂]
    cases b
    · rw [Ctx.L₄, Ctx.passed, es, eP, eM, eχ rfl]; exact last
    · have : IsEmpty (Fin P.dm) := by rw [(fl rfl).1]; infer_instance
      have z : P.R.batch y.1 () [((), ())] r.χ = 0 := no_batch (fl rfl).2
      have z₀ : r.x.a₀ = 0 := by
        refine ca.trans ((congrArg (Rel.const (S := P.S) · _ _ _) (no_batch (fl rfl).2)).trans ?_)
        simp [Rel.const]
      rw [Ctx.L₄, Ctx.passed, es, eP, eM]
      rwa [z, z₀, Subsingleton.elim r.x.A 0] at last
end Vrf.Vole.Cipher

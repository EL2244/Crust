import Vrf.Vole.AesHide.Proof.Quantum.EndsPoints
import Vrf.Vole.AesHide.Proof.KeepNew
import Vrf.Vole.AesHide.Proof.Clean
/-! # Off the bad events, the prover on the planted table gives the simulator's proof and table -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
attribute [local irreducible] List.finRange
variable {P : Params} {ω : Ω P} {s : P.St} {w : Bits P.S.Wit}

/-- The table that gives the digests h at the points z alone. -/
def off (z : Fin 3 → Pt P) (h₁ h₂ h₃ : Dg) (ω : Ω P) : Ω P := (fun
  | .first a b c d e => if .first a b c d e = z 0 then ω.1 (.first a b c d e) else h₁ + 1
  | .second a b c => if .second a b c = z 1 then ω.1 (.second a b c) else h₂ + 1
  | .third a b c => if .third a b c = z 2 then ω.1 (.third a b c) else h₃ + 1 | y => ω.1 y, ω.2)
theorem off_agrees {σ h z h₁ h₂ h₃} (ch : Chained ω σ h z) {D : Log (V P)} {a b : Pt P} (ha : ∃ s, a = .salt s)
    (hb : (∃ s, b = .salt s) ∨ ∃ σ δ, b = .coins σ δ)
    (hD : ∀ y, ¬ y.Free → Has D y → y = a ∨ y = b ∨ y = z 0 ∨ y = z 1 ∨ y = z 2) :
    ∀ e ∈ D, tab (off z h₁ h₂ h₃ ω) e.1 = tab ω e.1 := by
  rintro ⟨y | y | y, v⟩ he
  rotate_left
  · rfl
  · rfl
  obtain ⟨d, y', a', b', α, β, a₁, a0, rfl, -⟩ := ch.shape
  obtain ⟨s, rfl⟩ := ha
  have := fun f => hD y f ⟨_, he, rfl⟩
  cases y <;> first
    | rfl
    | (refine if_pos ?_
       rcases hb with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases this id with h | h | h | h | h <;> first | exact h | cases h)
theorem dg_ne (h : Dg) : h + 1 ≠ h := fun e => by
  have := congrFun e 0
  simp at this
theorem of_ite {c : Prop} [Decidable c] {a h : Dg} (e : (if c then a else h + 1) = h) : c := by
  by_contra n; rw [if_neg n] at e; exact dg_ne h e
theorem made_congr {ω' : Ω P} {x i c} (h : ∀ e ∈ trace (tab ω) (rest s w x i c), tab ω' e.1 = tab ω e.1) :
    made ω' s w x i c = made ω s w x i c ∧ trace (tab ω') (rest s w x i c) = trace (tab ω) (rest s w x i c) := by
  rw [← val_rest, ← val_rest]; exact trace_congr _ _ h

theorem points_eq (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (rel : P.R.Holds (say s) w) {x : Drawn P}
    {i : Fin (2 ^ 32)} {c : P.G.Chal} {k r} (f : (faker P).found x.1 = some (i, c))
    (h : ∀ a ∈ (made ω s w x i c).cells k (fill (made ω s w x i c).unseen r), a.Holds ω) (y : Pt P) (fr : ¬ y.Free) :
    Has (trace (tab ω) ((ops P).prove (say s) w)) y ↔
      y = .coins (ω.1 (.salt s)) (w ∘ .inl) ∨ Has (trace (tab ω) (rest s w x i c)) y := by
  obtain ⟨z, ch, hz, -⟩ := rest_points ω s w x i c
  obtain ⟨d, y', a', b', α, β, a₁, a0, ez, eh⟩ := ch.shape
  generalize e₁ : ω.1 (.first (made ω s w x i c).σ d y' a' b') = h₁ at ez eh
  generalize e₂ : ω.1 (.second h₁ α β) = h₂ at ez eh
  let ω' := off z h₁ h₂ (made ω s w x i c).h ω
  have m := (made_congr (ω' := ω') (off_agrees ch ⟨s, rfl⟩ (.inl ⟨s, rfl⟩) fun y fr a =>
    ((hz y fr).1 a).elim .inl fun a => .inr (.inr a))).1
  have dg := (held' (ω := ω') steps ok ex gr rel (k := k) (r := r) f (by
    rw [m]; exact (cells_hold ω').2 ((cells_hold ω).1 h))).2
  obtain ⟨z', ch', hz'⟩ := prove_points ω' s w steps
  obtain ⟨d₂, y₂, a₂, b₂, α₂, β₂, a₃, a4, ez', eh'⟩ := ch'.shape
  have t3 := of_ite (eh'.symm.trans (dg.trans (congrArg Made.h m)))
  have t2 := of_ite (Pt.third.inj (t3.trans (congrFun ez 2))).1
  have t1 := of_ite (Pt.second.inj (t2.trans (congrFun ez 1))).1
  obtain rfl : z' = z := by
    rw [ez']; funext j
    match j with | 0 => exact t1 | 1 => exact t2 | 2 => exact t3
  have tr := (trace_congr (tab ω') (g' := tab ω) ((ops P).prove (say s) w) fun e he =>
    (off_agrees ch ⟨s, rfl⟩ (.inr ⟨_, _, rfl⟩) (fun y fr a => (hz' y fr).1 a) e he).symm).2
  rw [tr, hz' y fr, hz y fr]
  exact or_left_comm

theorem foldr_holds {ι : Type} {a f : ι → Blk} (ha : Injective a) (hf : Injective f) (π₀ : Equiv.Perm Blk) :
    ∀ l : List ι, l.Nodup → ∀ j ∈ l, (l.foldr (init := π₀) fun j π => Equiv.swap (π (a j)) (f j) * π) (a j) = f j
  | [], _, _, h => nomatch h
  | i :: l, n, j, h => by
    rw [List.foldr_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.1 h with rfl | h
    · exact Equiv.swap_apply_left ..
    have ne : j ≠ i := fun e => (List.nodup_cons.1 n).1 (e ▸ h)
    have ih := foldr_holds ha hf π₀ l (List.nodup_cons.1 n).2 j h
    refine ih ▸ Equiv.swap_apply_of_ne_of_ne (fun e => ne (ha (Equiv.injective _ e))) fun e => ne (hf (ih.symm.trans e))
theorem lay_at {key arg ans : Slot P → Blk} (inj : Injective key) (u : Ω P) (j) :
    (lay univ key arg ans u).2.1 (key j) = Equiv.swap (u.2.1 (key j) (arg j)) (ans j) * u.2.1 (key j) := by
  have h : ∃ i ∈ (univ : Finset (Slot P)), key i = key j := ⟨j, mem_univ _, rfl⟩
  have e : h.choose = j := inj h.choose_spec.2
  simp only [lay, dif_pos h, e]

/-- The lot that the five digests give. -/
def lotOf (D : Five) (δ : Blk) (B : Ω P) (r : Rest P) : Lot P :=
  ⟨(D 0, D 2, D 3, D 4), B, r, fun i => D 1 ⟨i, by omega⟩, (fun i : Fin 128 => D 1 ⟨i + 128, by omega⟩) + δ⟩
theorem halves_lot (D : Five) (δ : Blk) (B : Ω P) (r) : halves (lotOf D δ B r).tag ((lotOf D δ B r).pad + δ) = D 1 := by
  funext i
  simp only [halves, lotOf, add_assoc, blk_add_self, add_zero]
  split
  · rfl
  · congr 1; ext; simp; omega
theorem ite_iff {β : Type} {a b : Prop} {i : Decidable a} {i' : Decidable b} {x y : β} (h : a ↔ b) :
    @ite β a i x y = @ite β b i' x y := @if_congr _ _ _ i i' _ _ _ _ h rfl rfl
def fresh (D : Five) (B u : Ω P) : Ω P := patch (fun c => ∃ i, region i (D i) c) B u
variable {D : Five} {B u : Ω P} {δ : Blk} {r : Rest P}
theorem fresh_hash : (fresh D B u).1 = (patch (lotOf D δ B r).D.places B u).1 := by
  funext z
  refine ite_iff ?_
  cases z <;> simp [region, Links.places, lotOf]
theorem fresh_lo : (fresh D B u).2.1 = u.2.1 := funext fun _ => if_neg fun ⟨_, h⟩ => h
theorem fresh_hi (k) : (fresh D B u).2.2 k = if k = D 0 ∨ k = D 1 ∨ k = D 4 then B.2.2 k else u.2.2 k :=
  ite_iff (by simp [region, or_and_right, exists_or])
theorem places_lo (D : Links) : (patch D.places B u).2.1 = u.2.1 := funext fun _ => if_neg (by simp [Links.places, region])
theorem places_hi (k) : (patch (lotOf D δ B r).D.places B u).2.2 k = if k = D 0 ∨ k = D 4 then B.2.2 k else u.2.2 k :=
  ite_iff (by simp [region, Links.places, lotOf])
theorem plan_fresh : planOf (D 4) (fresh D B u) = (lotOf D δ B r).plan :=
  Prod.ext ((fresh_hi _).trans (if_pos (.inr (.inr rfl)))) (funext fun _ => if_pos ⟨4, rfl, rfl⟩)

/-- A table that agrees with the cover g on all that the simulator reads. -/
theorem made_near {v ω' : Ω P} {x i c} (h0 : D 0 ≠ D 1) (h2 : D 2 ≠ D 1) (h3 : D 3 ≠ D 1)
    (hH : ∀ z : Pt P, (∀ σ δ, z ≠ .coins σ δ) → ω'.1 z = (cover (some ∘ D) v).1 z) (hF : ∀ k ≠ D 1, ω'.2.2 k = v.2.2 k)
    (hE : let m := made (cover (some ∘ D) v) s w x i c; ∀ a : Spot P, a.Ok c →
      ω'.2.1 (m.key a.slot) (a.pos (cover (some ∘ D) v) m) = v.2.1 (m.key a.slot) (a.pos (cover (some ∘ D) v) m)) :
    made ω' s w x i c = made (cover (some ∘ D) v) s w x i c ∧
      trace (tab ω') (rest s w x i c) = trace (tab (cover (some ∘ D) v)) (rest s w x i c) := by
  obtain ⟨z, ch, hz, kinds⟩ := rest_points (cover (some ∘ D) v) s w x i c
  refine made_congr fun e he => ?_
  rcases kinds e he with ⟨y, a⟩ | ⟨k, ⟨y, a⟩, hk⟩ | ⟨a, ok, b⟩
  · rw [a]
    refine hH y ?_
    rintro σ δ rfl
    obtain ⟨_, _, _, _, _, _, _, _, rfl, -⟩ := ch.shape
    rcases (hz _ id).1 ⟨e, he, a⟩ with h | h | h | h <;> cases h
  · rw [a]
    refine congrArg (Core.both · y) (hF k ?_)
    rcases hk with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    exacts [h0, h2, h3]
  · rw [b]; exact hE a ok

theorem stamp_eq {T T' : Log (V P)} {u₁ : Ω P} (pts : ∀ y, ¬ y.Free → (Has T y ↔ y = .coins (D 0) δ ∨ Has T' y))
    (nc : ∀ σ δ, ¬ Has T' (.coins σ δ)) (h : u₁.1 = (fresh D B u).1) (z : Pt P) : (stamp (some ∘ D) T u₁).1 z =
      update (stamp (lotOf D δ B r).D.five T' (patch (lotOf D δ B r).D.places B u)).1 (.coins (D 0) δ) (D 1) z := by
  replace h := h.trans (fresh_hash (δ := δ) (r := r))
  by_cases e : z = .coins (D 0) δ
  · subst e; rw [update_self]; exact if_pos ((pts _ id).2 (.inl rfl))
  rw [update_of_ne e]
  simp only [stamp]
  by_cases fr : z.Free
  · cases z <;> first | exact fr.elim | skip
    all_goals exact (ite_self _).trans ((congrFun h _).trans (ite_self _).symm)
  have iff := (pts z fr).trans (or_iff_right e)
  by_cases hz : Has T z
  · refine (if_pos hz).trans (.trans ?_ (if_pos (iff.1 hz)).symm)
    cases z <;> first | rfl | exact (fr trivial).elim | exact (nc _ _ (iff.1 hz)).elim
  · exact (if_neg hz).trans ((congrFun h z).trans (if_neg (mt iff.2 hz)).symm)
theorem same (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (rel : P.R.Holds (say s) w) {x : Open P × P.S.Draws}
    {i : Fin (2 ^ 32)} {c : P.G.Chal}
    (f : (faker P).found (planOf (D 4) (fresh D B u)) = some (i, c)) (h0 : D 0 ≠ D 1) (h2 : D 2 ≠ D 1) (h3 : D 3 ≠ D 1)
    (h4 : D 4 ≠ D 1) {m : Made P} (hm : made (cover (some ∘ D) (fresh D B u)) s w (planOf (D 4) (fresh D B u), x) i c = m)
    (inj : Injective (m.coin (fill m.unseen r))) (miss : ¬ Struck (cover (some ∘ D) (fresh D B u)) u.2.1 m (fill m.unseen r)) :
    let y := keptOn s (lotOf D (w ∘ .inl) B r) x u
    runW (some ∘ D) ((ops P).prove (say s) w)
      (lay univ m.key m.arg (m.ans (fill m.unseen r)) (spend (D 1) (m.coin (fill m.unseen r)) (fresh D B u))) =
      (y.map (·.m.π), after s w (D 0) y u) := by
  set t := lotOf D (w ∘ .inl) B r with ht
  set p := planOf (D 4) (fresh D B u) with hp
  have pl : t.plan = p := plan_fresh.symm
  set Y := fill m.unseen r
  set u₁ := lay univ m.key m.arg (m.ans Y) (spend (D 1) (m.coin Y) (fresh D B u)) with hu
  have ki : Injective m.key := fun j j' h => by
    rw [← hm, made_key, made_key] at h; exact addr_inj ok (Equiv.injective _ h)
  -- the simulator's table
  obtain ⟨a1, a2⟩ := made_near (D := D) (v := fresh D B u) (ω' := cover t.D.five (patch t.D.places t.B u)) (s := s) (w := w)
    (x := (p, x)) (i := i) (c := c) h0 h2 h3
    (fun z hz => by cases z <;> first | rfl | exact (hz _ _ rfl).elim | exact (congrFun fresh_hash _).symm)
    (fun k hk => (places_hi k).trans ((fresh_hi k).trans (by simp [hk])).symm)
    (fun a _ => by rw [fresh_lo]; exact congrFun (congrArg _ (congrFun (places_lo _) _)) _)
  -- the prover's table
  have hF : ∀ k ≠ D 1, u₁.2.2 k = (fresh D B u).2.2 k := fun k hk => update_of_ne hk ..
  obtain ⟨b1, b2⟩ := made_near (D := D) (v := fresh D B u) (ω' := cover (some ∘ D) u₁) (s := s) (w := w)
    (x := (p, x)) (i := i) (c := c) h0 h2 h3 (fun z _ => rfl) hF (by
      rw [hm]
      intro _ a oa
      have mc : m.c = c := hm ▸ rfl
      have n := not_or.1 fun h => miss ⟨a, mc ▸ oa, h⟩
      refine (congrFun (congrArg _ (lay_at ki _ a.slot)) _).trans ?_
      show Equiv.swap ((fresh D B u).2.1 _ _) _ ((fresh D B u).2.1 _ _) = _
      rw [fresh_lo]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => n.1 (Equiv.injective _ e)) n.2)
  rw [hm] at a1 b1
  have mσ : m.σ = D 0 := hm ▸ rfl
  have mδ : m.δ = w ∘ .inl := hm ▸ rfl
  have mp : m.plan = p := hm ▸ rfl
  have mh : m.h = D 4 := by
    obtain ⟨_, ⟨_, _, _, _, _, _, _, _, -, e⟩, -⟩ := rest_points (cover (some ∘ D) (fresh D B u)) s w (p, x) i c
    rw [hm] at e; exact e
  have cells : ∀ a ∈ (made (cover (some ∘ D) u₁) s w (p, x) i c).cells (D 1)
      (fill (made (cover (some ∘ D) u₁) s w (p, x) i c).unseen r), a.Holds (cover (some ∘ D) u₁) := by
    rw [b1, cells_hold, mh, mp]
    refine ⟨rfl, hF _ h4, fun j => ?_, fun j => ?_, fun _ => rfl⟩
    · refine (congrFun (congrArg _ (update_self ..)) _).trans ?_
      exact foldr_holds (caddr_inj ok) inj _ _ (nodup_toList _) j (by simp)
    · exact (congrFun (congrArg _ (lay_at ki _ j)) _).trans (Equiv.swap_apply_left ..)
  have rp := held steps ok ex gr rel (x := (p, x)) f cells
  have pts := points_eq ok ex gr rel (x := (p, x)) f cells
  rw [b1] at rp
  rw [b2, ← a2] at pts
  obtain ⟨y, hy, yt, ym, yl⟩ : ∃ y : Kept P, keptOn s t x u = some y ∧ y.toLot = t ∧ y.told w = m ∧
      y.log = trace (tab (cover t.D.five (patch t.D.places t.B u))) (rest s w (p, x) i c) := by
    refine ⟨⟨t, made (cover t.D.five (patch t.D.places t.B u)) s 0 (p, x) i c, trace (tab (cover t.D.five (patch t.D.places t.B u)))
      (rest s 0 (p, x) i c)⟩, by rw [keptOn, pl, f]; rfl, rfl, a1, ?_⟩
    simp only [rest, trace_bind, trace_pure]
  intro y'
  rw [show y' = some y from hy]
  have κ : y.κ (w ∘ .inl) = D 1 := by rw [Kept.κ, yt]; exact halves_lot ..
  have bl : y.blocks w = Y := by rw [Kept.blocks, ym, yt]; rfl
  refine Prod.ext (rp.trans (by rw [← ym]; rfl)) ?_
  have nc (σ δ) : ¬ Has y.log (.coins σ δ) := fun h => by
    obtain ⟨z, ch, hz', -⟩ := rest_points (cover t.D.five (patch t.D.places t.B u)) s w (p, x) i c
    obtain ⟨_, _, _, _, _, _, _, _, rfl, -⟩ := ch.shape
    rcases (hz' _ id).1 (yl ▸ h) with h | h | h | h <;> cases h
  rw [← yl] at pts
  show stamp _ _ u₁ = y.apply w u
  simp only [Kept.apply, κ, Kept.ans, Kept.coins, bl, ym, yt, show y.m.key = m.key from ym ▸ rfl]
  obtain ⟨t', m', l'⟩ := y
  have yt : t' = t := yt
  subst t'
  refine Prod.ext (funext fun z => stamp_eq (B := B) (u := u) (u₁ := u₁) (r := r) (fun y fr => pts y fr) nc rfl z) (Prod.ext ?_ (funext fun k => ?_))
  · have : (fresh D B u).2.1 = (patch t.D.places t.B u).2.1 := fresh_lo.trans (places_lo _).symm
    show (lay univ _ _ _ (spend _ _ _)).2.1 = _
    simp only [lay, spend, stamp, this]
  · by_cases e : k = D 1
    · subst e
      show update _ _ _ _ = update _ _ _ _
      rw [update_self, update_self, fresh_hi, if_pos (.inr (.inl rfl))]; rfl
    · exact (hF k e).trans (((fresh_hi k).trans (by simp [e])).trans ((places_hi k).symm.trans (update_of_ne e ..).symm))
end Vrf.Vole.Cipher

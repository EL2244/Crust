import Vrf.Symmetric.Sets.Proof.Keep
/-! # A new simulated proof keeps a state good, outside the named events -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {κ : ℕ}

theorem recover_rest {P : Params} (ω : Cipher.Ω P) (s w x i c) : let m := made ω s w x i c
    ∀ e ∈ trace (Cipher.tab ω) ((ops P).recover m.σ m.π), e ∈ trace (Cipher.tab ω) (rest s w x i c) := by
  intro m e he
  obtain ⟨f, _, β, ms, l, a0, rfl, h1, -⟩ := trace_look (O := ops P) (g := Cipher.tab ω) (σ := m.σ) (s := seeds ω m.σ c x.2.1) (say s) c x.2.2
  have r := (trace_recover (π := m.π) (val_regrow (Cipher.tab ω) m.σ ..)).1
  rw [show m.π.later.c = c from (made_later ω s w x i c).2.2.1] at r
  have q : trace (Cipher.tab ω) (rest s w x i c) = trace (Cipher.tab ω) ((faker P).note m.σ m.π) ++
      (trace (Cipher.tab ω) ((ops P).look (say s) m.σ c (seeds ω m.σ c x.2.1) x.2.2) ++
        (trace (Cipher.tab ω) ((ops P).T.regrow m.σ c x.2.1) ++ [⟨.inl (.salt s), m.σ⟩])) := by
    refine Eq.trans ?_ (congrArg (fun X => _ ++ (_ ++ (X ++ _))) (trace_regrow (Cipher.tab ω) m.σ c x.2.1).symm)
    simp only [rest, trace_bind, trace_pure, List.nil_append, List.append_assoc, val_allD]; rfl
  rw [r, ← List.append_assoc, List.mem_append] at he
  rw [q, h1]
  refine List.mem_append_right _ (List.mem_append.2 (he.imp (fun h => ?_) (List.mem_append_left _)))
  iterate 6 refine List.mem_append_right _ ?_
  exact h
variable {j : F.I} (ω : Ω F) (s : F.St) (w : F.Wit) (x : Draw j) (i : Fin (2 ^ 32)) (c : (F.P j).G.Chal)
abbrev calls := trace (tab ω) (inSet j (rest s w x.cut i c))
/-- The message α as blocks. -/
def Draw.alpha : Fin 4 → Blk := (F.toK j).symm ∘ x.2.2.2.2.2.1
theorem trace_rest : let m := item ω s w x i c; ∃ A T₁ T₂ T₃ h₁ h₂ d y a b β a' a0, calls ω s w x i c =
    T₃ ++ ⟨.inl (.third h₂ a' a0), m.2.1.h⟩ :: (T₂ ++ ⟨.inl (.second h₁ x.alpha β), h₂⟩ ::
      (T₁ ++ ⟨.inl (.first m.2.1.σ d j y a b), h₁⟩ :: (A ++ [⟨.inl (.salt j s), m.2.1.σ⟩]))) ∧
    (∀ e ∈ T₁, Hi h₁ e.1) ∧ (∀ e ∈ T₂, Hi h₂ e.1) ∧ (∀ e ∈ A, (∃ j x, e.1 = .inl (.lane j x)) ∨ e ∈ trace (tab ω) (recover m)) ∧
    (∀ e ∈ T₃, Hi m.2.1.σ e.1 ∨ e ∈ trace (tab ω) (recover m)) ∧ ∀ e ∈ trace (tab ω) (recover m), e ∈ calls ω s w x i c := by
  intro m
  obtain ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, e, p₁, p₂, pA, p₃⟩ := Cipher.trace_rest (proj j ω) s w x.cut i c
  have ag := agrees_trace (Cipher.tab (proj j ω)) (rest s w x.cut i c)
  rw [e] at ag
  have q₃ := ag _ (List.mem_append_right _ (.head _))
  have q₂ := ag _ (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _))))
  have q₁ := ag _ (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _))))))
  have up {e} (h : e ∈ trace (Cipher.tab (proj j ω)) ((ops _).recover m.2.1.σ m.2.1.π)) : lift j (tab ω) e ∈ trace (tab ω) (recover m) := by
    rw [trace_on, view_tab]; exact List.mem_map_of_mem h
  refine ⟨A.map (lift j (tab ω)), T₁.map (lift j (tab ω)), T₂.map (lift j (tab ω)), T₃.map (lift j (tab ω)), h₁, h₂, d, y, a, b,
    (F.toK j).symm ∘ β, (F.toK j).symm ∘ a', (F.toK j).symm a0, ?_, List.forall_mem_map.2 fun e h => hi_spot (p₁ e h),
    List.forall_mem_map.2 fun e h => hi_spot (p₂ e h), List.forall_mem_map.2 fun e h => (pA e h).imp (fun ⟨x, q⟩ => ⟨j, x, congrArg (spot j) q⟩) up,
    List.forall_mem_map.2 fun e h => (p₃ e h).imp hi_spot up, fun e h => ?_⟩
  · rw [calls, trace_on, view_tab, e]
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact congrArg₂ (fun u v => _ ++ u :: v) (congrArg (Sigma.mk _) q₃) (congrArg₂ (fun u v => _ ++ u :: v) (congrArg (Sigma.mk _) q₂)
      (congrArg (fun u => _ ++ u :: _) (congrArg (Sigma.mk _) q₁)))
  · rw [trace_on, view_tab] at h; rw [calls, trace_on, view_tab]
    exact List.map_subset _ (recover_rest (proj j ω) s w x.cut i c) h
variable {ω s w x i c} {u : Core F} {D : Log (V F)}
theorem not_seen {T A B : Log (V F)} {e d} (l : ¬ Lucky Hit D T) (eq : T = A ++ e :: (B ++ D)) (hd : digest e = some d)
    (new : ∀ e' ∈ B ++ D, e'.1 ≠ e.1) : ¬ Seen (B ++ D) d :=
  fun x => l ⟨A, e, _, eq, List.suffix_append _ _, new, d, hd, x⟩
theorem seen_first {B : Log (V F)} {e} (he : e ∈ B) {k d j y a b} (x : e.1 = .inl (.first k d j y a b)) : Seen B k := by
  obtain ⟨z, v⟩ := e; obtain rfl : z = _ := x; exact ⟨_, he, .head _⟩
theorem seen_third {B : Log (V F)} {e} (he : e ∈ B) {k a b} (x : e.1 = .inl (.third k a b)) : Seen B k := by
  obtain ⟨z, v⟩ := e; obtain rfl : z = _ := x; exact ⟨_, he, .head _⟩
theorem seen_delta {B : Log (V F)} {e} (he : e ∈ B) {k i} (x : e.1 = .inl (.delta k i)) : Seen B k := by
  obtain ⟨z, v⟩ := e; obtain rfl : z = _ := x; exact ⟨_, he, .head _⟩
def Core.push (u : Core F) (m : Item F) : Core F := { u with ms := m :: u.ms, pend := m :: u.pend }
theorem keep_new (ok : (F.P j).Ok) (h : Good u D) (new : ∀ e ∈ D, e.1 ≠ .inl (.salt j s)) (hw : (s, w) ∈ u.L)
    (fd : (faker _).found x.cut.1 = some (i, c)) (l : ¬ Lucky Hit D (calls ω s w x i c ++ D))
    (al : ¬ ∃ e ∈ D, ∃ h β, e.1 = .inl (.second h x.alpha β)) (me : ¬ ∃ m' ∈ u.ms, Meets (item ω s w x i c) m') :
    ¬ Seen D (item ω s w x i c).2.1.σ ∧ Good (u.push (item ω s w x i c)) (calls ω s w x i c ++ D) ∧
      ∀ e ∈ calls ω s w x i c, ∀ j' s', e.1 = .inl (.salt j' s') → j = j' := by
  have va : (item ω s w x i c).2.1.Valid := valid_made _ s w x.cut i c ok fd
  have ms_j : (item ω s w x i c).1 = j ∧ (item ω s w x i c).2.1.s = s := ⟨rfl, rfl⟩
  have ms_w : ((item ω s w x i c).2.1.s, (item ω s w x i c).2.1.w) ∈ u.L := hw
  have cov (e) (he : e ∈ trace (tab ω) (recover (item ω s w x i c))) : Covers (item ω s w x i c) (calls ω s w x i c ++ D) e := fun g ag => by
    obtain ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, q, -, -, -, -, sub⟩ := trace_rest ω s w x i c
    have ag := ((agrees_append g).1 ag).1
    refine ⟨ag ⟨.inl (.salt j s), (item ω s w x i c).2.1.σ⟩ (by rw [q]; simp), ?_⟩
    rwa [(trace_congr (tab ω) _ fun e he => (ag e (sub e he)).trans (agrees_trace _ _ e he).symm).2]
  obtain ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, e, p₁, p₂, pA, p₃, -⟩ := trace_rest ω s w x i c
  generalize x.alpha = α at *
  generalize calls ω s w x i c = T at *
  generalize item ω s w x i c = m at *
  have sσ : ¬ Seen D m.2.1.σ := not_seen (B := []) (e := ⟨.inl (.salt j s), _⟩) l (A := T₃ ++ _ :: (T₂ ++ _ :: (T₁ ++ _ :: A)))
    (by rw [e]; simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl) rfl new
  have rc := under_recover (tab ω) m
  -- the kinds of calls before each link
  have kA : ∀ e ∈ A ++ [⟨.inl (.salt j s), m.2.1.σ⟩], (∃ j x, e.1 = .inl (.lane j x)) ∨ Under m.2.1.σ e.1 ∨ e.1 = .inl (.salt j s) := fun e he =>
    (List.mem_append.1 he).elim (fun he => (pA e he).imp_right fun x => .inl (rc e x)) fun he => by
      rw [List.mem_singleton.1 he]; exact .inr (.inr rfl)
  generalize eA : A ++ [(⟨.inl (.salt j s), m.2.1.σ⟩ : Σ z, V F z)] = A' at e kA
  have nA : ∀ e ∈ A', ∀ z, e.1 = .inl z → (∃ j x, z = .lane j x) ∨ z = .salt j s := fun e he z ez =>
    (kA e he).elim (fun ⟨j, x, q⟩ => .inl ⟨j, x, Sum.inl.inj (ez.symm.trans q)⟩) fun q => q.elim (fun q => (q.ne z ez).elim)
      fun q => .inr (Sum.inl.inj (ez.symm.trans q))
  have s₁ : ¬ Seen (A' ++ D) h₁ := not_seen (e := ⟨.inl (.first m.2.1.σ d j y a b), h₁⟩) l (A := T₃ ++ _ :: (T₂ ++ _ :: T₁))
    (by rw [e]; simp only [List.append_assoc, List.cons_append]; rfl) rfl fun e he q => (List.mem_append.1 he).elim
      (fun he => by rcases nA e he _ q with ⟨_, _, q⟩ | q <;> cases q) fun he => sσ (seen_first he q)
  generalize e₁ : T₁ ++ (⟨.inl (.first m.2.1.σ d j y a b), h₁⟩ : Σ z, V F z) :: A' = B₁ at e
  have n₁ : ∀ e ∈ B₁, ∀ z, e.1 = .inl z → z = .first m.2.1.σ d j y a b ∨ (∃ j x, z = .lane j x) ∨ z = .salt j s := fun e he z ez => by
    rw [← e₁, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    exacts [(Under.ne (.inr (p₁ e he)) z ez).elim, .inl (Sum.inl.inj ez).symm, .inr (nA e he z ez)]
  have s₂ : ¬ Seen (B₁ ++ D) h₂ := not_seen (e := ⟨.inl (.second h₁ α β), h₂⟩) l (A := T₃ ++ _ :: T₂)
    (by rw [e]; simp only [List.append_assoc, List.cons_append]; rfl) rfl fun e he q => (List.mem_append.1 he).elim
      (fun he => by rcases n₁ e he _ q with q | ⟨_, _, q⟩ | q <;> cases q) fun he => al ⟨e, he, _, _, q⟩
  generalize e₂ : T₂ ++ (⟨.inl (.second h₁ α β), h₂⟩ : Σ z, V F z) :: B₁ = B₂ at e
  have n₂ : ∀ e ∈ B₂, ∀ z, e.1 = .inl z →
      z = .second h₁ α β ∨ z = .first m.2.1.σ d j y a b ∨ (∃ j x, z = .lane j x) ∨ z = .salt j s := fun e he z ez => by
    rw [← e₂, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    exacts [(Under.ne (.inr (p₂ e he)) z ez).elim, .inl (Sum.inl.inj ez).symm, .inr (n₁ e he z ez)]
  have s₃ : ¬ Seen (B₂ ++ D) m.2.1.h := not_seen (e := ⟨.inl (.third h₂ a' a0), m.2.1.h⟩) l (A := T₃)
    (by rw [e]; simp only [List.append_assoc, List.cons_append]) rfl fun e he q => (List.mem_append.1 he).elim
      (fun he => by rcases n₂ e he _ q with q | q | ⟨_, _, q⟩ | q <;> cases q)
      fun he => s₂ ((seen_third he q).mono fun _ => List.mem_append_right _)
  have inA : ∀ e ∈ A', e ∈ B₂ := fun e he => by rw [← e₂, ← e₁]; simp [he]
  have salt : (⟨.inl (.salt j s), m.2.1.σ⟩ : Σ z, V F z) ∈ A' := by rw [← eA]; simp
  have σh : m.2.1.σ ≠ m.2.1.h := fun q => s₃ ⟨_, List.mem_append_left _ (inA _ salt), q ▸ .head _⟩
  have old : ∀ m' ∈ u.ms, m.2.1.σ ≠ m'.2.1.h ∧ h₁ ≠ m'.2.1.h ∧ h₂ ≠ m'.2.1.h ∧ m.2.1.h ≠ m'.2.1.h := fun m' hm =>
    have q := (h.seen m' hm).1
    ⟨fun e => sσ (e ▸ q), fun e => s₁ (e ▸ q.mono fun _ => List.mem_append_right _),
      fun e => s₂ (e ▸ q.mono fun _ => List.mem_append_right _), fun e => s₃ (e ▸ q.mono fun _ => List.mem_append_right _)⟩
  have u₃ : ∀ e ∈ T₃, Under m.2.1.σ e.1 := fun e he => (p₃ e he).elim .inr (rc e)
  -- each call of the simulator
  have kT : ∀ e' ∈ T, e' ∈ trace (tab ω) (recover m) ∨ Hi m.2.1.σ e'.1 ∨ Hi h₁ e'.1 ∨ Hi h₂ e'.1 ∨
      ∃ z, e'.1 = .inl z ∧ (∀ k i, z ≠ .delta k i) ∧ (∀ k δ, z ≠ .coins k δ) ∧ ∀ j' s', z = .salt j' s' → j = j' ∧ s = s' := fun e' he => by
    rw [e, ← e₂, ← e₁, ← eA] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | he | rfl | he | rfl | he | rfl
    · exact (p₃ e' he).symm.imp_right .inl
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, nofun⟩)))
    · exact .inr (.inr (.inr (.inl (p₂ e' he))))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, nofun⟩)))
    · exact .inr (.inr (.inl (p₁ e' he)))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, nofun⟩)))
    · exact (pA e' he).symm.imp_right fun ⟨_, _, q⟩ => .inr (.inr (.inr ⟨_, q, nofun, nofun, nofun⟩))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, nofun, nofun, fun _ _ q => Pt.salt.inj q⟩)))
  have up {d} (q : Seen D d) : Seen (T ++ D) d := q.mono fun _ => List.mem_append_right _
  have slt : ∀ e' ∈ T, ∀ j' s', e'.1 = .inl (.salt j' s') → j = j' ∧ s = s' := fun e' he j' s' q => by
    rcases kT e' he with x | x | x | x | ⟨z, ez, -, -, x⟩
    exacts [((rc e' x).ne _ q).elim, (Under.ne (.inr x) _ q).elim, (Under.ne (.inr x) _ q).elim, (Under.ne (.inr x) _ q).elim,
      x j' s' (Sum.inl.inj (ez.symm.trans q))]
  refine ⟨sσ, ⟨List.forall_mem_cons.2 ⟨⟨va, ms_w⟩, h.valid⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun e he j' s' q => (slt e he j' s' q).1⟩
  · intro m' q e' he
    rcases List.mem_cons.1 q with rfl | q
    · have : e' ∈ T₃ ∨ e' = ⟨.inl (.third h₂ a' a0), m'.2.1.h⟩ ∨ e' ∈ B₂ ++ D := by
        rw [e] at he; simpa only [List.mem_append, List.mem_cons, or_assoc] using he
      rcases this with he | rfl | he
      · exact ⟨fun c => σh ((u₃ e' he).hi c), fun _ => (u₃ e' he).ne _⟩
      · exact ⟨fun c => Under.ne (.inr c) _ rfl, fun _ q => nomatch Sum.inl.inj q⟩
      · exact ⟨fun c => s₃ (seen_hi he c), fun _ q => s₃ (seen_delta he q)⟩
    · refine (List.mem_append.1 he).elim (fun he => ?_) (h.clear m' q e')
      have o := old m' q
      have k {k} (x : Under k e'.1) (ne : k ≠ m'.2.1.h) : ¬ Hi m'.2.1.h e'.1 ∧ ∀ i, e'.1 ≠ .inl (.delta m'.2.1.h i) :=
        ⟨fun c => ne (x.hi c), fun _ => x.ne _⟩
      rcases kT e' he with x | x | x | x | ⟨z, ez, x, -⟩
      exacts [k (rc e' x) o.1, k (.inr x) o.1, k (.inr x) o.2.1, k (.inr x) o.2.2.1,
        ⟨fun c => Under.ne (.inr c) z ez, fun _ q => x _ _ (Sum.inl.inj (ez.symm.trans q))⟩]
  · intro m' q
    rcases List.mem_cons.1 q with rfl | q
    · exact ⟨⟨⟨.inl (.third h₂ a' a0), m'.2.1.h⟩, by rw [e]; simp, .tail _ (.head _)⟩,
        ⟨⟨.inl (.salt j s), m'.2.1.σ⟩, by rw [e]; simp [inA _ salt], .head _⟩⟩
    · exact (h.seen m' q).imp up up
  · exact List.pairwise_cons.2 ⟨fun m' q => ⟨(old m' q).2.2.2, fun e => sσ (e ▸ (h.seen m' q).2),
      fun j j' k x => me ⟨m', q, .inl ⟨j, j', k, x⟩⟩, fun p p' k x => me ⟨m', q, .inr ⟨p, p', k, x⟩⟩⟩, h.beside⟩
  · exact List.forall_mem_cons.2 ⟨List.forall_mem_cons.2 ⟨σh, fun m' q => (old m' q).1⟩, fun m' q => List.forall_mem_cons.2
      ⟨fun e => s₃ (e ▸ (h.seen m' q).2.mono fun _ => List.mem_append_right _), h.apart m' q⟩⟩
  · intro e' he q
    refine (List.mem_append.1 he).elim (fun he => .inr ⟨m, .head _, cov e' ?_⟩)
      fun he => (h.asked e' he q).imp_right fun ⟨x, hx, c⟩ => ⟨x, .tail _ hx, c.grow _⟩
    have k {k} (x : Hi k e'.1) : False := q.elim (fun ⟨_, q⟩ => x.elim fun _ x => nomatch q.symm.trans x)
      fun ⟨_, _, q⟩ => Under.ne (.inr x) _ q
    rcases kT e' he with x | x | x | x | ⟨z, ez, -, x, -⟩
    exacts [x, (k x).elim, (k x).elim, (k x).elim,
      (q.elim (fun ⟨_, q⟩ => Sum.inl_ne_inr (ez.symm.trans q)) fun ⟨_, _, q⟩ => x _ _ (Sum.inl.inj (ez.symm.trans q))).elim]
  · intro e' he j' s' q
    exact (List.mem_append.1 he).elim (fun he => .inr ⟨m, .head _, ms_j.1.trans (slt e' he _ _ q).1, ms_j.2.trans (slt e' he _ _ q).2⟩)
      fun he => (h.salts e' he j' s' q).imp_right fun ⟨y, hy, q⟩ => ⟨y, .tail _ hy, q⟩
variable (ω s w)
omit x i c
theorem meet_le (ex : (F.P j).G.Exact) (hk : keys (F.P j) ≤ κ) (p : Wide) (i c) {ν : ℕ} {l : List (Item F)} (few : ¬ Crowded ν l) (inj : ∀ m ∈ l, Injective m.2.1.key) :
    mean (unif (Open (F.P j) × (F.P j).S.Draws)) (fun x => ind (∃ m' ∈ l, Meets (item ω s w (p, x) i c) m')) ≤ 2 * ν * κ / 2 ^ 128 := by
  let κ' (b : Slot (F.P j)) := ω.2.2 (ω.1 (.salt j s)) (num (addr _ b))
  have len {β : Type} (k) (f : (m : Item F) → Slot (F.P m.1) → β) : ((heldAt l k f).length : ℝ≥0∞) * (1 / 2 ^ 128) ≤ ν * (1 / 2 ^ 128) :=
    mul_le_mul_left (by rw [length_heldAt]; exact Nat.cast_le.2 (not_lt.1 fun c => few ⟨k, c⟩)) _
  have a := mean_exists_le (unif (Open (F.P j) × (F.P j).S.Draws)) (fun j' x => (made (proj j ω) s w (narrow j p, x) i c).arg j' ∈ heldAt l (κ' j') fun m => m.2.1.arg)
    fun j' => (mean_mem_le _ _ (arg_le (proj j ω) s w (narrow j p) i c ex j') _).trans (len ..)
  have b := mean_exists_le (unif (Open (F.P j) × (F.P j).S.Draws))
    (fun p' x => (made (proj j ω) s w (narrow j p, x) i c).node p' ∈ heldAt l (κ' (.inl p')) fun m => m.2.1.ans 0)
    fun p' => (mean_mem_le _ _ (node_le (proj j ω) s w (narrow j p) i c p') _).trans (len ..)
  refine ((mean_ind_mono _ fun x _ => ?_).trans (mean_ind_or_le _ _ _)).trans ((add_le_add a b).trans ?_)
  · rintro ⟨m', hm, ⟨b, j', k, e⟩ | ⟨q, p', k, e⟩⟩
    · exact .inl ⟨b, by erw [e, show κ' b = m'.2.1.key j' from (made_key ..).symm.trans k]; exact mem_heldAt hm (inj _ hm) j' fun m => m.2.1.arg⟩
    · exact .inr ⟨q, by
        erw [e, show κ' (.inl q) = m'.2.1.key (.inl p') from (made_key ..).symm.trans k]
        exact mem_heldAt hm (inj _ hm) (.inl p') fun m => m.2.1.ans 0⟩
  · have : card (F.P j).G.Inner ≤ κ := (Fintype.card_le_of_injective (Sum.inl : _ → Slot _) Sum.inl_injective).trans (card_Slot.trans_le hk)
    rw [card_Slot]
    calc _ ≤ κ * (ν * (1 / 2 ^ 128 : ℝ≥0∞)) + κ * (ν * (1 / 2 ^ 128)) := by gcongr
      _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
theorem alpha_le (p : Wide) (D : Log (V F)) : mean (unif (Open (F.P j) × (F.P j).S.Draws))
    (fun x => ind (∃ e ∈ D, ∃ h β, e.1 = .inl (.second h (Draw.alpha (j := j) (p, x)) β))) ≤ D.length / 2 ^ 256 := by
  let f : (Σ z, V F z) → Fin 4 → (F.P j).G.K := fun e => match e.1 with | .inl (.second _ α _) => F.toK j ∘ α | _ => 0
  have k : card (F.P j).G.K = 2 ^ 128 := (Fintype.card_congr (F.P j).toK.toEquiv).symm.trans card_Blk
  have := mean_mem_le (unif (Open (F.P j) × (F.P j).S.Draws)) (fun x => (x.2.2.2.2.1 : Fin 4 → (F.P j).G.K)) (mean_shift_group _
    (fun t => (Equiv.refl _).prodCongr <| (Equiv.refl _).prodCongr <| (Equiv.refl _).prodCongr <| (Equiv.refl _).prodCongr <|
      (Equiv.addRight t).prodCongr (.refl _)) fun _ _ => rfl) (D.map f)
  refine (mean_ind_mono _ fun x _ ⟨e, he, h, β, a⟩ => List.mem_map.2 ⟨e, he, by
    simp only [f, a]; exact funext fun _ => (F.toK j).apply_symm_apply _⟩).trans (this.trans ?_)
  rw [List.length_map, Fintype.card_fun, k, Fintype.card_fin, mul_one_div]
  gcongr
  norm_num
end Vrf.Symmetric.Sets

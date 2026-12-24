import Vrf.Vole.AesHide.Proof.Held
import Vrf.Vole.AesHide.Proof.Traces
/-! # The calls of the simulator and of the verifier, by kind -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Function
attribute [local irreducible] List.finRange

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g : (z : Z) → V z)
def leaves (σ : O.Salt) (c : S.Chal) (s : S.Leaves S.Seed) (hid : Fin S.τ → S.Com) :=
  allD fun x : Σ i, Idx (S.n i) => if x.2 = part c x.1 then pure (hid x.1, 0, 0) else O.leaf σ x.1 x.2 (s x.1 x.2)
def tapes (σ : O.Salt) (c : S.Chal) (s : S.Leaves S.Seed) (hid : Fin S.τ → S.Com) : S.Tapes := fun i j => val g (leaves O σ c s hid) ⟨i, j⟩
def hashes (σ : O.Salt) (c : S.Chal) (s : S.Leaves S.Seed) (t : S.Tapes) (fix : S.Fix) :=
  all fun e => O.hash σ (fun i j => (t i j).1) e (label (corrected (rows s t c) fix c) e)
variable {O g} {σ : O.Salt} {π : Proof O} {s : S.Leaves S.Seed}
theorem trace_recover (h : val g (O.T.regrow σ π.later.c π.opening) = some s) :
    trace g (O.recover σ π) = trace g (hashes O σ π.later.c s (tapes O g σ π.later.c s π.hidden) π.fix) ++
      (trace g (leaves O σ π.later.c s π.hidden) ++ trace g (O.T.regrow σ π.later.c π.opening)) ∧
    ∃ y, val g (O.recover σ π) = some y := by
  simp only [Ops.recover, trace_bind, val_bind, h, trace_pure, val_pure, List.nil_append, List.append_assoc]
  exact ⟨rfl, _, rfl⟩
theorem trace_labels (h : val g (O.T.regrow σ π.later.c π.opening) = some s) :
    trace g (O.labels σ π) = trace g (leaves O σ π.later.c s π.hidden) ++ trace g (O.T.regrow σ π.later.c π.opening) ∧
    val g (O.labels σ π) = label (corrected (rows s (tapes O g σ π.later.c s π.hidden) π.later.c) π.fix π.later.c) := by
  simp only [Ops.labels, trace_bind, val_bind, h, trace_pure, val_pure, List.nil_append]
  exact ⟨rfl, rfl⟩
theorem trace_verify {st y} (hs : val g (O.salt st π.sent) = σ) (h : val g (O.recover σ π) = some y) :
    trace g (O.verify st π) = trace g (O.C.accepts st σ y.1 y.2 π.later) ++ (trace g (O.recover σ π) ++ trace g (O.salt st π.sent)) := by
  simp only [Ops.verify, trace_bind, hs, h, List.append_assoc]
theorem mem_accepts {Salt F} (C : Chain R V Salt F) {st σ f q} {π : C.Later} {e} (h : e ∈ trace g (C.accepts st σ f q π)) :
    (∃ h i, e ∈ trace g (C.last h i)) ∨ (∃ h a b, e ∈ trace g (C.third h a b)) ∨ (∃ h, e ∈ trace g (C.chi h)) ∨
    (∃ a h l, e ∈ trace g (C.rounds R.more a h l)) ∨ (∃ h a b m, e ∈ trace g (C.second h a b m)) ∨ (∃ h, e ∈ trace g (C.one h)) ∨
    e ∈ trace g (C.first st σ f π.m0) := by
  simp only [Chain.accepts, Chain.replay, trace_bind, trace_pure, List.nil_append, List.mem_append] at h
  rcases h with h | ((((h | h) | h) | h) | h) | h
  exacts [.inl ⟨_, _, h⟩, .inr (.inl ⟨_, _, _, h⟩), .inr (.inr (.inl ⟨_, h⟩)), .inr (.inr (.inr (.inl ⟨_, _, _, h⟩))),
    .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, h⟩)))), .inr (.inr (.inr (.inr (.inr (.inl ⟨_, h⟩))))),
    .inr (.inr (.inr (.inr (.inr (.inr h)))))]
theorem trace_look (x c) (d : S.Draws) : ∃ f α' β m l a0, α' = d.2.2.2.1 ∧
    let h₁ := val g (O.C.first x.1 σ f x.2.1); let h₂ := val g (O.C.second h₁ α' β m)
    let h₃ := (val g (O.C.rounds R.more l h₂ [((val g (O.C.one h₁)).2, m)])).1
    let v := val g (O.look x σ c s d)
    trace g (O.look x σ c s d) = trace g (O.C.third h₃ d.2.2.2.2.1 a0) ++ (trace g (O.C.chi h₃) ++
      (trace g (O.C.rounds R.more l h₂ [((val g (O.C.one h₁)).2, m)]) ++ (trace g (O.C.second h₁ α' β m) ++ (trace g (O.C.one h₁) ++
      (trace g (O.C.first x.1 σ f x.2.1) ++ (trace g (hashes O σ c s (tapes O g σ c s d.2.2.1) d.1) ++
        trace g (leaves O σ c s d.2.2.1))))))) ∧ v.h = val g (O.C.third h₃ d.2.2.2.2.1 a0) ∧
      v.lab = label (corrected (rows s (tapes O g σ c s d.2.2.1) c) d.1 c) := by
  obtain ⟨fix, gb, hd, α, a, pads⟩ := d
  simp only [Ops.look, trace_bind, val_bind, trace_pure, val_pure, List.nil_append, List.append_assoc]
  exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
end Any

variable {P : Params} (g : (z : Z P) → V P z)
/-- A call of AES-256 under k. -/
def Hi (k : Dg) (z : Z P) : Prop := ∃ x, z = .inr (.inr (k, x))
def Lo (z : Z P) : Prop := ∃ x, z = .inr (.inl x)
/-- A call of AES-128, or of AES-256 under k. -/
def Under (k : Dg) (z : Z P) : Prop := Lo z ∨ Hi k z
theorem hi_aes (k x) : ∀ e ∈ trace g (aes256 k x), Hi k e.1 := fun e h => by
  obtain rfl := List.mem_singleton.1 h; exact ⟨_, rfl⟩
theorem under_under (σ a x) : ∀ e ∈ trace g (under σ a x), Under σ e.1 := fun e h => by
  rw [under, trace_bind, List.mem_append] at h
  rcases h with h | h
  · obtain rfl := List.mem_singleton.1 h; exact .inl ⟨_, rfl⟩
  · exact .inr (hi_aes g _ _ e h)
theorem under_regrowTree (σ i) : ∀ n hid sib, ∀ e ∈ trace g (regrowTree (node P σ i) n hid sib), Under σ e.1
  | 0, _, _ => fun _ h => nomatch h
  | n + 1, _, _ => fun e h => by
    simp only [regrowTree, split, trace_bind, trace_pure, List.nil_append, List.mem_append, mem_trace_all, trace_ite] at h
    rcases h with ⟨p, h⟩ | h
    · split at h
      · cases h
      · rw [node, trace_map] at h; exact under_under g _ _ _ e h
    · exact under_regrowTree σ i n _ _ e h
theorem trace_regrow (σ c o) : trace g ((ops P).T.regrow σ c o) =
    trace g (allD fun i => regrowTree (node P σ i) (P.G.n i) (part c i) fun t => o ⟨i, t⟩) := trace_map g _ _
theorem val_regrow (σ c o) : val g ((ops P).T.regrow σ c o) =
    some fun i => val g (regrowTree (node P σ i) (P.G.n i) (part c i) fun t => o ⟨i, t⟩) :=
  (val_map g _ _).trans (congrArg some (val_allD g _))
theorem under_regrow (σ c o) : ∀ e ∈ trace g ((ops P).T.regrow σ c o), Under σ e.1 := fun e h => by
  rw [trace_regrow, mem_trace_allD] at h; exact h.elim fun i h => under_regrowTree g σ i _ _ _ e h
theorem under_leaves (σ c s hid) : ∀ e ∈ trace g (leaves (ops P) σ c s hid), Under σ e.1 := fun e h => by
  rw [leaves, mem_trace_allD] at h
  obtain ⟨x, h⟩ := h
  rw [trace_ite] at h
  split at h
  · cases h
  · have h : e ∈ trace g (leaf P σ x.1 x.2 (s x.1 x.2)) := h
    simp only [leaf, trace_bind, trace_pure, List.nil_append, List.mem_append, mem_trace_all] at h
    rcases h with ⟨_, h⟩ | h <;> exact under_under g _ _ _ e h
theorem under_hashes (σ c s t fix) : ∀ e ∈ trace g (hashes (ops P) σ c s t fix), Under σ e.1 := fun e h => by
  rw [hashes, mem_trace_all] at h
  obtain ⟨x, h⟩ := h
  simp only [ops, trace_bind, trace_pure, List.nil_append, List.mem_append] at h
  rcases h with h | h <;> exact under_under g _ _ _ e h
theorem under_recover (σ) (π : Proof (ops P)) : ∀ e ∈ trace g ((ops P).recover σ π), Under σ e.1 := fun e h => by
  rw [(trace_recover (val_regrow g ..)).1, List.mem_append, List.mem_append] at h
  exact h.elim (under_hashes g _ _ _ _ _ e) fun h => h.elim (under_leaves g _ _ _ _ e) (under_regrow g _ _ _ e)
theorem trace_first (s σ f m) : ∃ d y a b A, trace g ((chain P).first s σ f m) = ⟨.inl (.first σ d y a b), g _⟩ :: A ∧
    val g ((chain P).first s σ f m) = g (.inl (.first σ d y a b)) ∧ ∀ e ∈ A, ∃ x, e.1 = .inl (.lane x) := by
  simp only [chain, trace_bind, val_bind]
  refine ⟨_, _, _, _, _, rfl, rfl, fun e h => ?_⟩
  obtain ⟨r, h⟩ := (mem_trace_all g _).1 h
  obtain rfl := List.mem_singleton.1 h; exact ⟨_, rfl⟩
theorem hi_one (h) : ∀ e ∈ trace g ((chain P).one h), Hi h e.1 := fun e x => by
  simp only [chain, trace_map, mem_trace_all] at x; exact x.elim fun _ x => hi_aes g _ _ e x
theorem hi_chi (h) : ∀ e ∈ trace g ((chain P).chi h), Hi h e.1 := fun e x => by
  have x : e ∈ trace g (all fun k : Fin P.nh => P.toK <$> aes256 h k) := x
  obtain ⟨k, x⟩ := (mem_trace_all g _).1 x; rw [trace_map] at x; exact hi_aes g _ _ e x
theorem trace_hash (z : Pt P) : trace g (hash z) = [⟨.inl z, g _⟩] := rfl
theorem trace_second (h α β m) : trace g ((chain P).second h α β m) = [⟨.inl (.second h α β), g _⟩] := trace_hash g _
theorem trace_third (h a b) : trace g ((chain P).third h a b) = [⟨.inl (.third h a b), g _⟩] := trace_hash g _
theorem trace_rounds (a h l) : trace g ((chain P).rounds P.R.more a h l) = [] := rfl
theorem mem_last {h i e} (x : e ∈ trace g ((chain P).last h i)) : Hi h e.1 ∨ e.1 = .inl (.delta h i) := by
  have : (chain P).last h i = aes256 h i.val >>= fun b => if low b < P.thr then some <$> hash (.delta h i) else pure none := rfl
  rw [this, trace_bind, List.mem_append] at x
  refine x.symm.imp (hi_aes g _ _ e) fun x => ?_
  generalize val g (aes256 h i.val) = b at x
  by_cases c : low b < P.thr
  · rw [if_pos c, trace_map, trace_hash] at x; rw [List.mem_singleton.1 x]
  · rw [if_neg c] at x; exact absurd x List.not_mem_nil
/-- The verifier hashes its own statement into a salt, and no other. -/
theorem salt_verify (s) (π : Proof (ops P)) : ∀ e ∈ trace g ((ops P).verify s π), ∀ s', e.1 = .inl (.salt s') → s' = s := by
  intro e h s' es
  obtain ⟨y, hy⟩ := (trace_recover (π := π) (val_regrow g (g (.inl (.salt s))) ..)).2
  rw [trace_verify (σ := g (.inl (.salt s))) (val_call g _) hy, List.mem_append, List.mem_append] at h
  have hi {k} (x : Hi k e.1) : False := x.elim fun _ x => Sum.inl_ne_inr (es.symm.trans x)
  have pt {z : Pt P} {v} (x : e = ⟨.inl z, v⟩) : .salt s' = z := Sum.inl.inj (es.symm.trans (congrArg Sigma.fst x))
  rcases h with h | h | h
  · exfalso
    rcases mem_accepts (chain P) h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, h⟩ | h
    · exact (mem_last g h).elim hi fun x => nomatch Sum.inl.inj (es.symm.trans x)
    · rw [trace_third] at h; exact nomatch pt (List.mem_singleton.1 h)
    · exact hi (hi_chi g _ e h)
    · rw [trace_rounds] at h; exact List.not_mem_nil h
    · rw [trace_second] at h; exact nomatch pt (List.mem_singleton.1 h)
    · exact hi (hi_one g _ e h)
    · obtain ⟨d, y, a, b, A, h1, -, h2⟩ := trace_first g s (g (.inl (.salt s))) y.1 π.later.m0
      rcases List.mem_cons.1 (h1 ▸ h) with h | h
      · exact nomatch pt h
      · obtain ⟨_, x⟩ := h2 e h; exact nomatch Sum.inl.inj (es.symm.trans x)
  · exact (under_recover g _ π e h).elim (fun ⟨_, x⟩ => (Sum.inl_ne_inr (es.symm.trans x)).elim) fun x => (hi x).elim
  · exact Pt.salt.inj (pt (List.mem_singleton.1 ((trace_hash g (.salt s)) ▸ h)))
theorem trace_note (σ) (π : Proof (ops P)) : ∀ e ∈ trace g ((faker P).note σ π), Hi σ e.1 ∨ e ∈ trace g ((ops P).recover σ π) := by
  intro e h
  simp only [faker, trace_bind, trace_pure, List.nil_append, List.mem_append, mem_trace_all, mem_trace_allD] at h
  rcases h with ((⟨_, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | h
  iterate 3 exact .inl (hi_aes g _ _ e h)
  rw [(trace_labels (val_regrow g ..)).1] at h
  rw [(trace_recover (val_regrow g ..)).1]; exact .inr (List.mem_append_right _ h)
theorem val_note (σ) (π : Proof (ops P)) : (val g ((faker P).note σ π)).1 = val g ((ops P).labels σ π) := by
  simp only [faker, val_bind, val_pure]
variable (ω : Ω P) (s : P.St) (w : Bits P.S.Wit) (x : Drawn P) (i : Fin (2 ^ 32)) (c : P.G.Chal)
theorem made_note : (made ω s w x i c).note.1 = (made ω s w x i c).v.lab := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ :=
    trace_look (O := ops P) (g := tab ω) (σ := ω.1 (.salt s)) (s := seeds ω (ω.1 (.salt s)) c x.2.1) (say s) c x.2.2
  have hc := (made_later ω s w x i c).2.2.1
  refine (val_note (tab ω) _ (made ω s w x i c).π).trans (((trace_labels (val_regrow _ ..)).2).trans (Eq.trans ?_ h.symm))
  rw [hc]; rfl
/-- The simulator's calls in order. -/
theorem trace_rest' : let m := made ω s w x i c; ∃ A T₁ T₂ T₃ h₁ h₂ d y a b β a' a0, trace (tab ω) (rest s w x i c) =
    T₃ ++ ⟨.inl (.third h₂ a' a0), m.h⟩ :: (T₂ ++ ⟨.inl (.second h₁ x.2.2.2.2.2.1 β), h₂⟩ ::
      (T₁ ++ ⟨.inl (.first m.σ d y a b), h₁⟩ :: (A ++ [⟨.inl (.salt s), m.σ⟩]))) ∧
    (∀ e ∈ T₁, Hi h₁ e.1) ∧ (∀ e ∈ T₂, Hi h₂ e.1) ∧
    (∀ e ∈ A, (∃ x, e.1 = .inl (.lane x)) ∨ e ∈ trace (tab ω) ((ops P).recover m.σ m.π)) ∧
    (∀ e ∈ T₃, Hi m.σ e.1 ∨ e ∈ trace (tab ω) ((ops P).recover m.σ m.π)) ∧
    m.h = ω.1 (.third h₂ a' a0) ∧ (P.nh = 0 → T₂ = []) := by
  intro m
  obtain ⟨f, _, β, ms, l, a0, rfl, h1, h2, -⟩ :=
    trace_look (O := ops P) (g := tab ω) (σ := m.σ) (s := seeds ω m.σ c x.2.1) (say s) c x.2.2
  obtain ⟨d, y, a, b, A, h3, h4, h5⟩ := trace_first (tab ω) s m.σ f ()
  have hc : m.π.later.c = c := (made_later ω s w x i c).2.2.1
  have r := (trace_recover (π := m.π) (val_regrow (tab ω) m.σ ..)).1
  rw [hc] at r
  have e : trace (tab ω) (rest s w x i c) = trace (tab ω) ((faker P).note m.σ m.π) ++
      (trace (tab ω) ((ops P).look (say s) m.σ c (seeds ω m.σ c x.2.1) x.2.2) ++
        (trace (tab ω) ((ops P).T.regrow m.σ c x.2.1) ++ [⟨.inl (.salt s), m.σ⟩])) := by
    refine Eq.trans ?_ (congrArg (fun X => _ ++ (_ ++ (X ++ _))) (trace_regrow (tab ω) m.σ c x.2.1).symm)
    simp only [rest, trace_bind, trace_pure, List.nil_append, List.append_assoc, val_allD]; rfl
  generalize e₁ : ω.1 (.first m.σ d y a b) = h₁
  have h4 : val (tab ω) ((ops P).C.first (say s).1 m.σ f (say s).2.1) = h₁ := h4.trans e₁
  have h3 : trace (tab ω) ((ops P).C.first (say s).1 m.σ f (say s).2.1) = ⟨.inl (.first m.σ d y a b), h₁⟩ :: A := e₁ ▸ h3
  rw [h4] at h1 h2
  rw [h3] at h1
  have h2 : m.h = ω.1 (.third (ω.1 (.second h₁ x.2.2.2.2.2.1 β)) x.2.2.2.2.2.2.1 a0) := h2
  refine ⟨A ++ trace (tab ω) ((ops P).recover m.σ m.π), _, _, _, h₁, ω.1 (.second h₁ x.2.2.2.2.2.1 β), d, y, a, b, β,
    x.2.2.2.2.2.2.1, a0, ?_, hi_one (tab ω) _, hi_chi (tab ω) _,
    fun e he => (List.mem_append.1 he).imp_left (h5 e), trace_note (tab ω) _ _, h2, fun n => List.eq_nil_iff_forall_not_mem.2 fun e x => ?_⟩
  swap
  · have x : e ∈ trace (tab ω) (all fun k : Fin P.nh => P.toK <$> aes256 (ω.1 (.second h₁ _ β)) k) := x
    obtain ⟨k, -⟩ := (mem_trace_all _ _).1 x
    exact absurd k.2 (by omega)
  rw [e, h1, r, h2]
  simp only [List.append_assoc, List.cons_append]
  rfl
theorem trace_rest : let m := made ω s w x i c; ∃ A T₁ T₂ T₃ h₁ h₂ d y a b β a' a0, trace (tab ω) (rest s w x i c) =
    T₃ ++ ⟨.inl (.third h₂ a' a0), m.h⟩ :: (T₂ ++ ⟨.inl (.second h₁ x.2.2.2.2.2.1 β), h₂⟩ ::
      (T₁ ++ ⟨.inl (.first m.σ d y a b), h₁⟩ :: (A ++ [⟨.inl (.salt s), m.σ⟩]))) ∧
    (∀ e ∈ T₁, Hi h₁ e.1) ∧ (∀ e ∈ T₂, Hi h₂ e.1) ∧
    (∀ e ∈ A, (∃ x, e.1 = .inl (.lane x)) ∨ e ∈ trace (tab ω) ((ops P).recover m.σ m.π)) ∧
    ∀ e ∈ T₃, Hi m.σ e.1 ∨ e ∈ trace (tab ω) ((ops P).recover m.σ m.π) :=
  let ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, e, p₁, p₂, p₃, p₄, _⟩ := trace_rest' ω s w x i c
  ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, e, p₁, p₂, p₃, p₄⟩
end Vrf.Vole.Cipher

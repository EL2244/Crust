import Vrf.Vole.AesHide.Proof.Quantum.EndsReads
/-! # The prover hashes the simulator's points -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
attribute [local irreducible] List.finRange

section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (g : (z : Z) → V z)
theorem trace_upto (x w σ s sp) : ∃ A f α β m l a a0,
    let h₁ := val g (O.C.first x.1 σ f x.2.1); let h₂ := val g (O.C.second h₁ α β m)
    let h₃ := (val g (O.C.rounds R.more l h₂ [((val g (O.C.one h₁)).2, m)])).1
    trace g (O.upto x w σ s sp) = trace g (O.C.third h₃ a a0) ++ (trace g (O.C.chi h₃) ++
      (trace g (O.C.rounds R.more l h₂ [((val g (O.C.one h₁)).2, m)]) ++ (trace g (O.C.second h₁ α β m) ++ (trace g (O.C.one h₁) ++
      (trace g (O.C.first x.1 σ f x.2.1) ++ A))))) ∧ (val g (O.upto x w σ s sp)).1 = val g (O.C.third h₃ a a0) ∧
      ∀ e ∈ A, (∃ i j s, e ∈ trace g (O.leaf σ i j s)) ∨ ∃ f y l, e ∈ trace g (O.hash σ f y l) := by
  obtain ⟨s₀, m0, tell⟩ := x
  simp only [Ops.upto, trace_bind, val_bind, trace_pure, val_pure, List.nil_append, List.append_assoc]
  refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, fun e h => ?_⟩
  simp only [List.mem_append, mem_trace_all, mem_trace_allD] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact .inr ⟨_, _, _, h⟩
  · exact .inr ⟨_, _, _, h⟩
  · exact .inl ⟨_, _, _, h⟩
theorem mem_search (h rv) : ∀ l, ∀ e ∈ trace g (O.search h rv l), (∃ i, e ∈ trace g (O.C.last h i)) ∨ ∃ c, e ∈ trace g (rv c)
  | [], _, x => nomatch x
  | i :: l, e, x => by
    rw [Ops.search, trace_bind, List.mem_append] at x
    rcases x with x | x
    swap
    · exact .inl ⟨_, x⟩
    generalize val g (O.C.last h i) = y at x
    rcases y with _ | c
    · exact mem_search h rv l e x
    simp only [trace_ite] at x
    split at x
    · exact mem_search h rv l e x
    rw [trace_bind, List.mem_append] at x
    rcases x with x | x
    swap
    · exact .inr ⟨_, x⟩
    generalize val g (rv c) = y at x
    rcases y with _ | c
    · exact mem_search h rv l e x
    · cases x
end Any

variable {P : Params}
def Has (D : Log (V P)) (z : Pt P) : Prop := ∃ e ∈ D, e.1 = .inl z
/-- The points that hold no drawn digest. -/
def Pt.Free : Pt P → Prop | .lane _ => True | .delta .. => True | _ => False
/-- No call of D is for a salt, coins or a link. -/
def Quiet (D : Log (V P)) : Prop := ∀ z, Has D z → z.Free
theorem has_append {D D' : Log (V P)} {z} : Has (D ++ D') z ↔ Has D z ∨ Has D' z := by
  simp only [Has, List.mem_append, or_and_right, exists_or]
theorem has_cons {D : Log (V P)} {z z' v} : Has (⟨.inl z', v⟩ :: D) z ↔ z = z' ∨ Has D z := by
  simp only [Has, List.mem_cons, or_and_right, exists_or, exists_eq_left, Sum.inl.injEq, eq_comm]
theorem has_nil {z : Pt P} : Has [] z ↔ False := by simp [Has]
theorem Quiet.not {D : Log (V P)} (h : Quiet D) {z} (f : ¬ z.Free) : Has D z ↔ False := iff_false_intro fun a => f (h z a)
theorem quiet_of {D : Log (V P)} (h : ∀ e ∈ D, (∃ k, Under k e.1) ∨ ∃ z : Pt P, z.Free ∧ e.1 = .inl z) : Quiet D := by
  rintro z ⟨e, he, a⟩
  rcases h e he with ⟨k, ⟨x, b⟩ | ⟨x, b⟩⟩ | ⟨z', f, b⟩
  · cases a.symm.trans b
  · cases a.symm.trans b
  · cases a.symm.trans b; exact f
variable (g : (z : Z P) → V P z)
theorem under_node (σ i n j s) : ∀ e ∈ trace g (node P σ i n j s), Under σ e.1 := fun e h => by
  rw [node, trace_map] at h; exact under_under g _ _ _ e h
theorem under_growTree (σ i a δ) : ∀ n, ∀ e ∈ trace g (growTree (node P σ i) a δ n), Under σ e.1
  | 0 => fun _ h => nomatch h
  | n + 1 => fun e h => by
    simp only [growTree, split, trace_bind, trace_pure, List.nil_append, List.mem_append, mem_trace_all, trace_ite] at h
    rcases h with ⟨p, h⟩ | h
    · split at h
      · cases h
      · exact under_node g _ _ _ _ _ e h
    · exact under_growTree σ i a δ n e h
theorem under_revealTree (σ i a δ) : ∀ n j, ∀ e ∈ trace g (revealTree (node P σ i) a δ n j), Under σ e.1
  | 0, _ => fun _ h => nomatch h
  | n + 1, j => fun e h => by
    simp only [revealTree, trace_bind, trace_pure, List.nil_append, List.mem_append] at h
    exact h.elim (under_node g _ _ _ _ _ e) (under_revealTree σ i a δ n _ e)

variable (ω : Ω P) (s : P.St) (w : Bits P.S.Wit)
/-- The points of a chain on the table ω. -/
structure Chained (ω : Ω P) (σ h : Dg) (z : Fin 3 → Pt P) : Prop where
  shape : ∃ d y a b α β a' a0, z = ![.first σ d y a b, .second (ω.1 (.first σ d y a b)) α β,
    .third (ω.1 (.second (ω.1 (.first σ d y a b)) α β)) a' a0] ∧ h = ω.1 (.third (ω.1 (.second (ω.1 (.first σ d y a b)) α β)) a' a0)
theorem prove_points (St : Steps) : let σ := ω.1 (.salt s); let k := val (tab ω) ((ops P).coins s σ w); ∃ z, Chained ω σ
    (val (tab ω) ((ops P).upto (say s) w σ (val (tab ω) ((ops P).T.grow σ k.1 (w ∘ .inl))) k.2)).1 z ∧ ∀ y, ¬ y.Free →
    (Has (trace (tab ω) ((ops P).prove (say s) w)) y ↔ y = .salt s ∨ y = .coins σ (w ∘ .inl) ∨ y = z 0 ∨ y = z 1 ∨ y = z 2) := by
  intro σ k
  obtain ⟨A, f, α, β, m, l, a', a0, h1, h2, h3⟩ := trace_upto (O := ops P) (tab ω) (say s) w σ
    (val (tab ω) ((ops P).T.grow σ k.1 (w ∘ .inl))) k.2
  obtain ⟨d, y, a, b, B, h4, h5, h6⟩ := trace_first (tab ω) s σ f ()
  have h5 : val (tab ω) ((ops P).C.first (say s).1 σ f (say s).2.1) = ω.1 (.first σ d y a b) := h5
  have h4 : trace (tab ω) ((ops P).C.first (say s).1 σ f (say s).2.1) = ⟨.inl (.first σ d y a b), _⟩ :: B := h4
  rw [h5] at h1 h2
  rw [h4] at h1
  refine ⟨_, ⟨d, y, a, b, α, β, a', a0, rfl, h2⟩, fun z fr => ?_⟩
  obtain ⟨T, C, e, qT, qC⟩ : ∃ T C, trace (tab ω) ((ops P).prove (say s) w) = T ++ (trace (tab ω) ((ops P).upto (say s) w σ
      (val (tab ω) ((ops P).T.grow σ k.1 (w ∘ .inl))) k.2) ++ (C ++ [⟨.inl (.coins σ (w ∘ .inl)), ω.1 (.coins σ (w ∘ .inl))⟩, ⟨.inl (.salt s), σ⟩])) ∧
      Quiet T ∧ Quiet C := by
    rw [(St.parts P).1]
    simp only [trace_bind, trace_map, List.append_assoc]
    refine ⟨trace (tab ω) ((ops P).search (val (tab ω) ((ops P).upto (say s) w σ (val (tab ω) ((ops P).T.grow σ k.1 (w ∘ .inl))) k.2)).1
      ((ops P).T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)), trace (tab ω) ((ops P).T.grow σ k.1 (w ∘ .inl)) ++
      (trace (tab ω) (all fun m : P.S.Mask => aes256 (ω.1 (.coins σ (w ∘ .inl))) (20 + mno P m)) ++
        trace (tab ω) (all fun i : Fin P.G.τ => aes256 (ω.1 (.coins σ (w ∘ .inl))) i)), ?_, quiet_of fun e h => ?_, quiet_of fun e h => .inl ?_⟩
    · have ec : trace (tab ω) ((ops P).coins s σ w) =
          trace (tab ω) (all fun m : P.S.Mask => aes256 (ω.1 (.coins σ (w ∘ .inl))) (20 + mno P m)) ++
          (trace (tab ω) (all fun i : Fin P.G.τ => aes256 (ω.1 (.coins σ (w ∘ .inl))) i) ++ [⟨.inl (.coins σ (w ∘ .inl)), ω.1 (.coins σ (w ∘ .inl))⟩]) := by
        simp only [ops, trace_bind, trace_pure, List.nil_append, List.append_assoc]; rfl
      refine (congrArg (fun X => _ ++ (_ ++ (_ ++ (X ++ _)))) ec).trans ?_
      simp only [List.append_assoc]; rfl
    · rcases mem_search _ _ _ _ e h with ⟨i, h⟩ | ⟨c, h⟩
      · exact (mem_last _ h).imp (fun h => ⟨_, .inr h⟩) fun h => ⟨.delta _ i, trivial, h⟩
      · simp only [ops, leanTrees, trace_map, mem_trace_allD] at h
        exact .inl ⟨_, h.elim fun i h => under_revealTree _ _ i _ _ _ _ e h⟩
    · simp only [List.mem_append, mem_trace_all] at h
      rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
      · simp only [ops, leanTrees, mem_trace_allD] at h
        exact ⟨_, h.elim fun i h => under_growTree _ _ i _ _ _ e h⟩
      · exact ⟨_, .inr (hi_aes _ _ _ e h)⟩
      · exact ⟨_, .inr (hi_aes _ _ _ e h)⟩
  have qA : Quiet A := quiet_of fun e h => .inl ⟨σ, by
    rcases h3 e h with ⟨i, j, s, h⟩ | ⟨_, _, _, h⟩
    · have h : e ∈ trace (tab ω) (leaf P σ i j s) := h
      simp only [leaf, trace_bind, trace_pure, List.nil_append, List.mem_append, mem_trace_all] at h
      rcases h with ⟨_, h⟩ | h <;> exact under_under _ _ _ _ e h
    · simp only [ops, trace_bind, trace_pure, List.nil_append, List.mem_append] at h
      rcases h with h | h <;> exact under_under _ _ _ _ e h⟩
  have qB : Quiet B := quiet_of fun e h => .inr ((h6 e h).elim fun x h => ⟨.lane x, trivial, h⟩)
  have q1 (h) : Quiet (trace (tab ω) ((chain P).one h)) := quiet_of fun e x => .inl ⟨_, .inr (hi_one _ _ e x)⟩
  have q2 (h) : Quiet (trace (tab ω) ((chain P).chi h)) := quiet_of fun e x => .inl ⟨_, .inr (hi_chi _ _ e x)⟩
  replace h1 : _ = ⟨.inl (.third (ω.1 (.second (ω.1 (.first σ d y a b)) α β)) a' a0), _⟩ ::
    (trace (tab ω) ((chain P).chi (ω.1 (.second (ω.1 (.first σ d y a b)) α β))) ++ (⟨.inl (.second (ω.1 (.first σ d y a b)) α β), _⟩ ::
      (trace (tab ω) ((chain P).one (ω.1 (.first σ d y a b))) ++ (⟨.inl (.first σ d y a b), _⟩ :: (B ++ A))))) := h1
  rw [e, h1]
  simp only [has_append, has_cons, has_nil, qT.not fr, qC.not fr, qA.not fr, qB.not fr, (q1 (ω.1 (.first σ d y a b))).not fr,
    (q2 (ω.1 (.second (ω.1 (.first σ d y a b)) α β))).not fr, or_false, false_or]
  exact ⟨fun h => h.elim (fun h => .inr (.inr (h.elim (fun h => .inr (.inr h)) fun h => h.elim (fun h => .inr (.inl h)) .inl)))
    fun h => h.elim (fun h => .inr (.inl h)) .inl, fun h => h.elim (fun h => .inr (.inr h)) fun h => h.elim (fun h => .inr (.inl h))
      fun h => .inl (h.elim (fun h => .inr (.inr h)) fun h => h.elim (fun h => .inr (.inl h)) .inl)⟩
theorem rest_points (x i c) : let m := made ω s w x i c; ∃ z, Chained ω m.σ m.h z ∧
    (∀ y, ¬ y.Free → (Has (trace (tab ω) (rest s w x i c)) y ↔ y = .salt s ∨ y = z 0 ∨ y = z 1 ∨ y = z 2)) ∧
    ∀ e ∈ trace (tab ω) (rest s w x i c), (∃ y : Pt P, e.1 = .inl y) ∨ (∃ k, Hi k e.1 ∧ (k = m.σ ∨ (∃ d y a b, k = ω.1 (.first m.σ d y a b)) ∨
      ∃ h α β, k = ω.1 (.second h α β))) ∨ ∃ a : Spot P, a.Ok c ∧ e.1 = .inr (.inl (m.key a.slot, true, a.pos ω m)) := by
  intro m
  obtain ⟨A, T₁, T₂, T₃, h₁, h₂, d, y, a, b, β, a', a0, e, q1, q2, qA, q3⟩ := trace_rest ω s w x i c
  have ag := agrees_trace (tab ω) (rest s w x i c)
  rw [e] at ag
  obtain rfl : ω.1 (.first m.σ d y a b) = h₁ :=
    ag _ (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _))))))
  obtain rfl : ω.1 (.second (ω.1 (.first m.σ d y a b)) x.2.2.2.2.2.1 β) = h₂ :=
    ag _ (List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _))))
  have e3 : ω.1 (.third (ω.1 (.second (ω.1 (.first m.σ d y a b)) x.2.2.2.2.2.1 β)) a' a0) = m.h :=
    ag _ (List.mem_append_right _ (.head _))
  have sp := spot_recover ω s w x i c
  refine ⟨_, ⟨d, y, a, b, _, β, a', a0, rfl, e3.symm⟩, fun z fr => ?_, fun v hv => ?_⟩
  · have f1 : Quiet T₁ := quiet_of fun e h => .inl ⟨_, .inr (q1 e h)⟩
    have f2 : Quiet T₂ := quiet_of fun e h => .inl ⟨_, .inr (q2 e h)⟩
    have f3 : Quiet T₃ := quiet_of fun e h => .inl ⟨_, (q3 e h).elim .inr (under_recover _ _ _ e)⟩
    have fA : Quiet A := quiet_of fun e h => (qA e h).symm.imp (fun h => ⟨_, under_recover _ _ _ e h⟩) fun ⟨x, h⟩ => ⟨.lane x, trivial, h⟩
    rw [e]
    simp only [has_append, has_cons, has_nil, f1.not fr, f2.not fr, f3.not fr, fA.not fr, or_false, false_or]
    exact ⟨fun h => h.elim (fun h => .inr (.inr (.inr h))) fun h => h.elim (fun h => .inr (.inr (.inl h))) fun h =>
      h.elim (fun h => .inr (.inl h)) .inl, fun h => h.elim (fun h => .inr (.inr (.inr h))) fun h =>
        h.elim (fun h => .inr (.inr (.inl h))) fun h => h.elim (fun h => .inr (.inl h)) .inl⟩
  · have r (h : v ∈ trace (tab ω) ((ops P).recover m.σ m.π)) := (sp v h).imp_left fun h => (⟨_, h, .inl rfl⟩ : ∃ k, Hi k v.1 ∧
      (k = m.σ ∨ (∃ d y a b, k = ω.1 (.first m.σ d y a b)) ∨ ∃ h α β, k = ω.1 (.second h α β)))
    rw [e] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | rfl | h | rfl | h | rfl | h | rfl
    · exact .inr ((q3 v h).elim (fun h => .inl ⟨_, h, .inl rfl⟩) r)
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl ⟨_, q2 v h, .inr (.inr ⟨_, _, _, rfl⟩)⟩)
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl ⟨_, q1 v h, .inr (.inl ⟨_, _, _, _, rfl⟩)⟩)
    · exact .inl ⟨_, rfl⟩
    · exact (qA v h).elim (fun ⟨_, h⟩ => .inl ⟨_, h⟩) fun h => .inr (r h)
    · exact .inl ⟨_, rfl⟩
end Vrf.Vole.Cipher

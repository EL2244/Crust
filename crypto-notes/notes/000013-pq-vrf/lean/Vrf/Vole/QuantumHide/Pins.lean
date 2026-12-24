import Vrf.Vole.Statement.QuantumPins
import Vrf.Vole.QuantumHide.Main
/-! # The pins hold -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom Quantum Quantum.Puncture

theorem worldPins : WorldPins := fun S R Z G V RG O F T once wit prove g z s y => by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Ops.Tells.simulate, serve_call, Ops.Tells.host, List.find?_nil, via_map, via_bind, via_call, Wits.answer]
  show (_ <$> Prog.via _ (_ >>= _) : World _ _ _) = _
  rw [via_bind, via_via]
  simp only [via_pure, via_call, bind_pure_comp, Functor.map_map, own, via_map]
  rfl
theorem gapPin : GapPin := fun S R X T e C sa co F more one ε G RG E wit p j q d h n H hE hw hp hj => by
  have := H G Unit RG E wit (fun _ => ()) p j q d h n hE hw hp fun o => hj.resolve_right (by simp [o])
  refine le_of_eq_of_le (congrArg (|· - _|) ?_) this
  rw [Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq, ← unif_map_equiv (Equiv.funUnique Unit X.Key), PMF.bind_map]
  congr!
theorem endGapPin : EndGapPin := fun S R X T e C sa co μ F more one ε G RG E wit p j q d h n H hE hw hp hj => by
  have := H G Unit RG E wit (fun _ => ()) p j q d h n hE hw hp fun o => hj.resolve_right (by simp [o])
  refine le_of_eq_of_le (congrArg (|· - _|) ?_) this
  rw [Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq, ← unif_map_equiv (Equiv.funUnique Unit X.Key), PMF.bind_map]
  congr!

theorem leaves_each {Q α : Type} {A : Q → Type} : ∀ {n} {P : Fin n → α → Prop} {f : Fin n → Prog Q A α}, (∀ i, Leaves (P i) (f i)) →
    Leaves (fun v => ∀ i, P i (v i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, h => Hop.leaves_bind (h 0) fun _ a => Hop.leaves_bind (leaves_each fun i => h i.succ) fun _ v => Fin.cases a v
section Finder
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} [Fintype R.St] {G Z P : Type} {RG : G → Type} {V : Z → Type}
  (wit : Wits R RG) (point : R.St → Z) {Γ : Regs} (ψ : Γ.Basis → ℂ) (tr : R.St → Bool)
/-- The watched run from the state (tr, L). -/
abbrev spied (t : Quantum.Tree Γ _ (Ask.Reply (S := R.St) (W := Unit) RG V P) Prop) (L : List R.St) :=
  (watch (track (α := Prop) wit).host (track wit).last (fun u c => ∃ s, c = .hash (point s) ∧ u.1 s ∧ s ∉ u.2) none' t (tr, L)).shadow ψ
/-- An early call, where L holds the requests so far. -/
def EarlyFrom (L : List R.St) (l : List (Ask G Z R.St Unit)) : Prop := ∃ a s b, l = a ++ .hash (point s) :: b ∧ tr s ∧ s ∉ L ∧ .prove s () ∉ a
omit [Fintype R.St] in
theorem early_cons (L) (c : Ask G Z R.St Unit) (l) : EarlyFrom point tr L (c :: l) ↔
    (∃ s, c = .hash (point s) ∧ tr s ∧ s ∉ L) ∨ EarlyFrom point tr (notedAfter c L) l := by
  have m (s) : s ∉ notedAfter c L ↔ s ∉ L ∧ .prove s () ≠ c := by cases c <;> simp [notedAfter, and_comm]
  constructor
  · rintro ⟨_ | ⟨x, a⟩, s, b, e, t, n, k⟩ <;> cases e
    · exact .inl ⟨s, rfl, t, n⟩
    · exact .inr ⟨a, s, b, rfl, t, (m s).2 ⟨n, List.ne_of_not_mem_cons k⟩, List.not_mem_of_not_mem_cons k⟩
  · rintro (⟨s, rfl, t, n⟩ | ⟨a, s, b, rfl, t, n, k⟩)
    · exact ⟨[], s, l, rfl, t, n, List.not_mem_nil⟩
    · exact ⟨c :: a, s, b, rfl, t, ((m s).1 n).1, List.not_mem_cons_of_ne_of_not_mem ((m s).1 n).2 k⟩
theorem watched_ask (c) (t : Quantum.Tree Γ _ (Ask.Reply (S := R.St) (W := Unit) RG V P) Prop) (L) :
    spied wit point ψ tr (.ask c fun _ => t) L = if ∃ s, c = .hash (point s) ∧ tr s ∧ s ∉ L then .ret (.found false) else
      .ask (.inl c) fun _ => spied wit point ψ tr t (notedAfter c L) := by
  split
  · next h => exact congrArg (Tree.shadow · ψ) (if_pos h)
  · next h => refine (congrArg (Tree.shadow · ψ) ((if_neg h).trans (if_neg id))).trans ?_; cases c <;> rfl
theorem watched_leaves (l L) : Leaves (fun v => (∃ b, v = .found b) ↔ EarlyFrom point tr L l)
    (spied (V := V) (P := P) wit point ψ tr (script (.ret True) l) L) := by
  induction l generalizing L with
  | nil => exact ⟨(nomatch ·), fun ⟨a, _, _, e, _⟩ => by simp at e⟩
  | cons c l ih =>
    rw [script, watched_ask, early_cons]
    split
    · next h => exact ⟨fun _ => .inl h, fun _ => ⟨_, rfl⟩⟩
    · next h => exact fun _ => leaves_mono (ih _) fun v e => e.trans (or_iff_right h).symm
theorem born_one {op : Fin 3 → Matrix Γ.Basis Γ.Basis ℂ} (h : mass ψ = 1) (o) (a : op o = 1) (b : ∀ i ≠ o, op i = 0) : born op ψ = .pure o := by
  have w (i) : ENNReal.ofReal (mass ((op i).mulVec ψ) / mass ψ) = if i = o then 1 else 0 := by
    split
    · next e => simp [e, a, h]
    · next e => simp [b i e, mass]
  simp only [born, w]
  rw [dif_pos (by simp)]
  ext i; simp [PMF.pure_apply]
theorem watched_layer (h : mass ψ = 1) {slots} (ne : slots.Nonempty) (c k g l L) : ∀ v ∈ (fixed g (spied (V := V) (P := P) wit point ψ tr
    (script (.layer slots (fun _ => .ask c k) (.ret True)) l) L)).support, (∃ b, v = .found b) ↔ EarlyFrom point tr L (l ++ [c]) := by
  induction l generalizing L with
  | nil =>
    have m (p : _ → Prop) (z) : Puncture.Meets p slots (fun _ => Prog.ask c k) z ↔ p c :=
      ⟨fun ⟨_, _, _, _, e, a⟩ => by cases e; exact a, fun a => ⟨_, ne.choose_spec, _, _, rfl, a⟩⟩
    have last : ¬ EarlyFrom point tr (notedAfter c L) ([] : List (Ask G Z R.St Unit)) := fun ⟨a, _, _, e, _⟩ => by simp at e
    rw [List.nil_append, early_cons, or_iff_left last]
    show ∀ v ∈ (PMF.bind (born _ ψ) _).support, _
    by_cases e : ∃ s, c = .hash (point s) ∧ tr s ∧ s ∉ L
    · rw [born_one ψ h 1 (by simp [test, m, e]) fun i n => by simp [test, m, e, n.symm], PMF.pure_bind]
      intro v hv
      cases (PMF.mem_support_pure_iff ..).1 hv
      exact ⟨fun _ => e, fun _ => ⟨_, rfl⟩⟩
    · rw [born_one ψ h 0 (by simp [test, m, e]) fun i n => by simp [test, m, e, n.symm], PMF.pure_bind]
      refine Qrom.leaves_support (P := fun v => (∃ b, v = Verdict.found b) ↔ _) (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_) g
      exact ⟨(nomatch ·), (absurd · e)⟩
  | cons x l ih =>
    rw [script, watched_ask, List.cons_append, early_cons]
    split
    · next h => intro v hv; cases (PMF.mem_support_pure_iff ..).1 hv; exact ⟨fun _ => .inl h, fun _ => ⟨_, rfl⟩⟩
    · next h => exact fun v hv => (ih _ v hv).trans (or_iff_right h).symm
theorem fixed_aside_empty {Q α : Type} {A : Q → Type} (ν) (g : Table A) (p : Prog (Q ⊕ Empty) (Two A fun _ => Unit) α) :
    fixed g (aside ν p) = fixed (Math.join g fun _ => ()) p := by
  unfold aside
  generalize (fun _ => none) = T
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => rcases x with x | x; exacts [ih _, x.elim]
variable (A : Attacker Unit (Ask G Z R.St Unit) (Ask.Reply RG V P) Prop)
theorem finder_eq : finder wit point A = (∃ b, · = .found b) <$> aside (track (α := Prop) wit).ν
    ((track (α := Prop) wit).first () >>= fun y => spied wit point A.start y.2.1 (A.tree ()) y.2.2) :=
  congrArg (_ <$> aside _ ·) (shadow_after ..)
theorem fixed_finder (hw : ∀ s, NoDraw (wit s)) (g) (b : Prop) (h : ∀ v ∈ (fixed (Math.join g fun _ => ()) (spied wit point A.start
    (fun s => (val (fun x => g (.other x)) (wit s)).isSome) (A.tree ()) [])).support, (∃ b, v = .found b) ↔ b) :
    fixed g (finder wit point A) = .pure b := by
  have nd : NoDraw ((track (α := Prop) (Z := Z) (V := V) (P := P) wit).first ()) :=
    noDraw_map _ (noDraw_all fun s => noDraw_map _ (noDraw_via (fun _ => noDraw_call _) (hw s)))
  rw [finder_eq, fixed_map]
  erw [fixed_aside_empty, fixed_bind, fixed_eq_val _ nd, PMF.pure_bind]
  have : val (Math.join g fun _ => ()) ((track (α := Prop) wit).first ()) =
      ((), fun s => (val (fun x => g (.other x)) (wit s)).isSome, []) := by
    simp only [track, val_map, val_all, val_via]; rfl
  erw [this, ← PMF.bind_pure_comp]
  exact (bind_congr_support _ fun v hv => congrArg PMF.pure (propext (h v hv))).trans (PMF.bind_const ..)
end Finder
theorem finderPins : FinderPins := fun S R _ G Z P RG V wit point A l => by
  have e (tr : R.St → Bool) (l : List (Ask G Z R.St Unit)) : EarlyFrom point tr [] l ↔ Early point (tr ·) l := by simp [EarlyFrom, Early]
  refine ⟨fun hA => ⟨fun valid hv => ?_, fun g hw => fixed_finder wit point A hw g _ ?_⟩,
    fun slots c k g m ne hA hw => fixed_finder wit point A hw g _ ?_⟩
  · rw [finder_eq, leaves_map_iff, hA]
    refine leaves_map_iff.2 (leaves_served (A := fun v => (∃ b, v = Verdict.found b) ↔ _)
      (Hop.leaves_bind (P := fun y : Unit × (R.St → Bool) × List R.St => y.2.2 = [] ∧ ∀ s, y.2.1 s ↔ valid s) ?_ fun y hy => ?_) _ _)
    · refine leaves_map_iff.2 (leaves_map_iff.2 (leaves_mono (leaves_each
        (P := fun i b => b = true ↔ valid ((equivFin _).symm i)) fun i => leaves_map_iff.2 (leaves_via (hv _) _)) ?_))
      exact fun v a => ⟨rfl, fun s => by simpa using a (equivFin _ s)⟩
    · refine leaves_mono (watched_leaves ..) fun v a => a.trans ?_
      rw [hy.1, e, funext fun s => propext (hy.2 s)]
  · rw [hA, ← e]; exact Qrom.leaves_support (watched_leaves ..) _
  · rw [hA, ← e]; exact watched_layer wit point _ _ m ne c k _ l []
theorem anewPins : AnewPins := fun S R X G RG T e C sa co F A r s σ m s' r' => by
  refine ⟨by simp only [anewHost, List.find?_cons, and_self, decide_true]; rfl, by simp [anewHost], fun n => ?_, fun x => rfl⟩
  have : ¬ (s = s' ∧ r' = r) := by tauto
  simp [anewHost, this]
theorem anewCalls : AnewCalls := fun F x r σ =>
  have (S : Shape) (R : Rel S.K S.Wit S.Pad) : 2 * S.width + card S.E + 2 * R.more + 5 ≤ nv S R := by have := le_nv S R; omega
  ⟨((F.small.keepAt _ x r σ).mono (this ..)).law, fun μ => (((F.smallAt μ).keepAt _ x r σ).mono (this ..)).law⟩
end Vrf.Vole

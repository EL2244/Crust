import Authority.AuthorityProofs.Fair
import Validator.ValidatorProofs.Trans
/-! Trees with ghost calls: answered apart from G, they give the same play until a point is shared. -/
open Classical Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.GhostCalls
open TapeTheorems ByteValidator.Core Function SealLevels
variable {N α β : Type}
inductive Q2 (N α : Type) | done (a : α) | ask (p : Pt) (n : Option Mark) (k : Ans → Q2 N α) | gh (ν : N) (p : Pt) (k : Ans → Q2 N α)
def Q2.flat : Q2 N α → Q α
  | .done a => .done a
  | .ask p n k => .ask p n fun y => (k y).flat
  | .gh _ p k => .ask p none fun y => (k y).flat
def Q2.blind (Φ : N → Ans) : Q2 N α → Q2 N α
  | .done a => .done a
  | .ask p n k => .ask p n fun y => (k y).blind Φ
  | .gh ν _ k => .gh ν [] fun _ => (k (Φ ν)).blind Φ
def bnd : Q β → (β → Q α) → Q α
  | .done b, e => e b
  | .ask p n k, e => .ask p n fun y => bnd (k y) e
def into : Q β → (β → Q2 N α) → Q2 N α
  | .done b, e => e b
  | .ask p n k, e => .ask p n fun y => into (k y) e
theorem flat_into (e : β → Q2 N α) : ∀ t, (into t e).flat = bnd t fun b => (e b).flat
  | .done _ => rfl
  | .ask p n k => congrArg (Q.ask p n) (funext fun y => flat_into e (k y))
theorem blind_into (Φ) (e : β → Q2 N α) : ∀ t, (into t e).blind Φ = into t fun b => (e b).blind Φ
  | .done _ => rfl
  | .ask p n k => congrArg (Q2.ask p n) (funext fun y => blind_into Φ e (k y))
theorem chain_bnd (a n) (e : Ans → Q β) (f : β → Q α) : ∀ k i j r c p d, bnd (chainQ a n e k i j r c p d) f = chainQ a n (fun y => bnd (e y) f) k i j r c p d
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, _, _ => congrArg (Q.ask _ _) (funext fun _ => chain_bnd a n e f k ..)
structure S2 (N α : Type) where
  t : Q2 N α
  g : Log
  ms : List (Pt × Mark)
  γ : N → Option Ans
noncomputable def S2.step : S2 N α → Ans → S2 N α
  | ⟨.gh ν _ k, g, ms, γ⟩, a => ⟨k ((γ ν).getD a), g, ms, update γ ν (some ((γ ν).getD a))⟩
  | ⟨.ask p n k, g, ms, γ⟩, a => let y := (g p).getD (mix (n.bind (·.put)) a); ⟨k y, fun x => if x = p then some y else g x, ms ++ (n.map (p, ·)).toList, γ⟩
  | ⟨.done o, g, ms, γ⟩, a => ⟨.done o, fun x => if x = [] then some ((g []).getD (mix none a)) else g x, ms ++ [], γ⟩
/-- Ghost calls read Φ. -/
noncomputable def eag (Φ : N → Ans) : S2 N α → Ans → S2 N α
  | s@⟨.gh ν _ _, _, _, _⟩, _ => s.step (Φ ν)
  | s, a => s.step a
def Sub {X : Type} (γ γ' : X → Option Ans) : Prop := ∀ ν y, γ ν = some y → γ' ν = some y
theorem sub_set {X : Type} (γ : X → Option Ans) (p a) {i : ∀ x, Decidable (x = p)} : Sub γ fun x => if x = p then some ((γ p).getD a) else γ x := fun x y h => by
  dsimp only; split_ifs with e
  exacts [by rw [← e, h]; rfl, h]
theorem sub_up (γ : N → Option Ans) (p a) : Sub γ (update γ p (some ((γ p).getD a))) := fun x y h => (update_apply ..).trans (sub_set γ p a x y h)
theorem step_sub : ∀ (s : S2 N α) a, Sub s.g (s.step a).g ∧ Sub s.γ (s.step a).γ
  | ⟨.gh .., _, _, _⟩, _ => ⟨fun _ _ => id, sub_up _ _ _⟩
  | ⟨.ask .., _, _, _⟩, _ => ⟨sub_set _ _ _, fun _ _ => id⟩
  | ⟨.done _, _, _, _⟩, _ => ⟨sub_set _ _ _, fun _ _ => id⟩
theorem eag_loc {Φ Φ' : N → Ans} : ∀ (l : List Ans) (s : S2 N α), (∀ ν, s.γ ν = none → Φ ν = Φ' ν) → l.foldl (eag Φ) s = l.foldl (eag Φ') s
  | [], _, _ => rfl
  | a :: l, s, h => by
    have : eag Φ s a = eag Φ' s a ∧ ∃ b, eag Φ' s a = s.step b := by
      rcases s with ⟨_ | _ | ⟨ν, p, k⟩, g, ms, γ⟩ <;> refine ⟨?_, _, rfl⟩ <;> try rfl
      cases e : γ ν
      exacts [congrArg (S2.step ⟨.gh ν p k, g, ms, γ⟩) (h ν e), by simp only [eag, S2.step, e, Option.getD_some]]
    obtain ⟨x, b, y⟩ := this
    rw [List.foldl_cons, List.foldl_cons, x, y]
    exact eag_loc l _ fun ν e => h ν (Option.eq_none_iff_forall_ne_some.2 fun z u => by simp [(step_sub s b).2 ν z u] at e)
theorem E_cons {n} (f : List Ans → ℝ) : (U (Fin (n + 1) → Ans)).E (fun ω => f (.ofFn ω)) = (U Ans).E fun a => (U (Fin n → Ans)).E fun ω => f (a :: .ofFn ω) := by
  rw [← E_equiv (Fin.consEquiv fun _ => Ans), E_pair]
  exact Law.E_congr _ fun a => Law.E_congr _ fun ω => by simp [Fin.consEquiv]
theorem lazyState [Fintype (N → Ans)] (f : S2 N α → ℝ) : ∀ n s, (U (Fin n → Ans)).E (fun ω => f ((List.ofFn ω).foldl S2.step s)) =
    (U (N → Ans)).E fun Φ => (U (Fin n → Ans)).E fun ω => f ((List.ofFn ω).foldl (eag Φ) s)
  | 0, s => (Law.E_const _ _).symm
  | n + 1, s => by
    rw [E_cons fun l => f (l.foldl S2.step s), Law.E_congr _ fun Φ => E_cons fun l => f (l.foldl (eag Φ) s)]
    refine (Law.E_congr _ fun a => lazyState f n (s.step a)).trans ((Law.E_comm ..).trans ?_)
    rcases s with ⟨_ | _ | ⟨ν, p, k⟩, g, ms, γ⟩
    · rfl
    · rfl
    · refine Eq.trans (Law.E_congr _ fun Φ => Law.E_congr _ fun a => ?_) (E_inv (s := fun z : (N → Ans) × Ans => (update z.1 ν z.2, z.1 ν)) (fun z => by simp) _).symm
      simp only [List.foldl_cons, eag, update_self, Law.E_const]
      refine Law.E_congr _ fun ω => congrArg f ?_
      exact eag_loc _ _ fun x e => (update_of_ne (by rintro rfl; simp [S2.step] at e) ..).symm
/-- Under Φ, the play is that of the blind tree, on G and as a machine with ghosts. -/
theorem blind_run (Φ : N → Ans) : ∀ (l : List Ans) (s : S2 N α) (γ : N → Option Ans), (∀ ν, s.γ ν = (γ ν).map fun _ => Φ ν) → (s.g [] ≠ none ∨ ∃ k, s.t = .ask [] none k) →
    let s' := l.foldl (eag Φ) s; let v := l.foldl S2.step ⟨s.t.blind Φ, s.g, s.ms, γ⟩
    l.foldl Ms.raw ⟨(s.t.blind Φ).flat, s.g, s.ms⟩ = ⟨(s'.t.blind Φ).flat, s'.g, s'.ms⟩ ∧ v.g = s'.g ∧ ∀ ν, s'.γ ν = (v.γ ν).map fun _ => Φ ν
  | [], _, _, h, _ => ⟨rfl, rfl, h⟩
  | a :: l, ⟨.done o, g, ms, γ'⟩, γ, h, _ => blind_run Φ l (S2.step ⟨.done o, g, ms, γ'⟩ a) γ h (.inl (by simp [S2.step]))
  | a :: l, ⟨.ask p n k, g, ms, γ'⟩, γ, h, u => blind_run Φ l (S2.step ⟨.ask p n k, g, ms, γ'⟩ a) γ h (.inl (by
      simp only [S2.step]; split_ifs with e
      exacts [nofun, u.resolve_right fun ⟨_, x⟩ => e (Q2.ask.inj x).1.symm]))
  | a :: l, ⟨.gh ν p k, g, ms, γ'⟩, γ, h, u => by
    obtain ⟨y, u⟩ := Option.ne_none_iff_exists'.1 (u.resolve_right nofun)
    have e : (γ' ν).getD (Φ ν) = Φ ν := by rw [show γ' ν = _ from h ν]; cases γ ν <;> rfl
    have := blind_run Φ l ⟨k (Φ ν), g, ms, update γ' ν (some (Φ ν))⟩ (update γ ν (some ((γ ν).getD a))) (fun x => by
      by_cases w : x = ν
      exacts [by simp [w], by simpa [w] using h x]) (.inl (u ▸ nofun))
    have m : Ms.raw ⟨((Q2.gh ν p k).blind Φ).flat, g, ms⟩ a = ⟨((k (Φ ν)).blind Φ).flat, g, ms⟩ := congrArg₂ (Ms.mk _) (funext fun x =>
      show (if x = [] then some ((g []).getD _) else g x) = g x by split_ifs with w; exacts [by rw [w, show g [] = _ from u]; rfl, rfl]) (List.append_nil _)
    simp only [List.foldl_cons, m]
    simpa only [eag, S2.step, e, Q2.blind] using this
theorem few (l : List Ans) (s : S2 N α) : ∃ (A : Finset Pt) (L : Finset N), #A ≤ l.length ∧ #L ≤ l.length ∧
    (∀ p ∉ A, (l.foldl S2.step s).g p = s.g p) ∧ ∀ ν ∉ L, (l.foldl S2.step s).γ ν = s.γ ν := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨∅, ∅, le_rfl, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | append_singleton l a ih =>
    obtain ⟨A, L, x, y, z, w⟩ := ih
    rw [List.foldl_concat, List.length_append]
    have i := fun p => (card_insert_le p A).trans (Nat.succ_le_succ x)
    generalize l.foldl S2.step s = v at *
    rcases v with ⟨_ | ⟨p, n, k⟩ | ⟨ν, p, k⟩, g, ms, γ⟩
    · exact ⟨_, L, i [], y.trans (Nat.le_succ _), fun q m => (if_neg (by rintro rfl; simp at m)).trans (z q fun u => m (mem_insert_of_mem u)), w⟩
    · exact ⟨_, L, i p, y.trans (Nat.le_succ _), fun q m => (if_neg (by rintro rfl; simp at m)).trans (z q fun u => m (mem_insert_of_mem u)), w⟩
    · exact ⟨A, insert ν L, x.trans (Nat.le_succ _), (card_insert_le _ _).trans (Nat.succ_le_succ y), z,
        fun q m => (update_of_ne (by rintro rfl; simp at m) ..).trans (w q fun u => m (mem_insert_of_mem u))⟩
section
variable (pt : (N → Option Ans) → N → Option Pt)
def Wf : Q2 N α → (N → Option Ans) → Prop
  | .done _, _ => True
  | .ask _ _ k, γ => ∀ y, Wf (k y) γ
  | .gh ν p k, γ => pt γ ν = some p ∧ ∀ y γ', Sub γ γ' → γ' ν = some y → Wf (k y) γ'
theorem wf_into {e : β → Q2 N α} {γ} (h : ∀ b, Wf pt (e b) γ) : ∀ t, Wf pt (into t e) γ
  | .done b => h b
  | .ask _ _ k => fun y => wf_into h (k y)
/-- Ghost points are not asked of G, and differ. -/
def Ok (s : S2 N α) : Prop := ∀ ν p, pt s.γ ν = some p → s.g p = none ∧ ∀ ν', pt s.γ ν' = some p → ν' = ν
def Tied (s : S2 N α) (m : Ms α) : Prop := (m.t = s.t.flat ∧ m.ms = s.ms) ∧ Wf pt s.t s.γ ∧ (∀ ν γ', s.γ ν ≠ none → Sub s.γ γ' → pt γ' ν = pt s.γ ν) ∧
  ∀ p y, m.g p = some y ↔ s.g p = some y ∨ ∃ ν, pt s.γ ν = some p ∧ s.γ ν = some y
variable {pt} (mono : ∀ γ γ' ν p, Sub γ γ' → pt γ ν = some p → pt γ' ν = some p)
include mono
theorem Ok.back {s : S2 N α} {a} (h : Ok pt (s.step a)) : Ok pt s := fun ν p e =>
  have := h ν p (mono _ _ _ _ (step_sub s a).2 e)
  ⟨Option.eq_none_iff_forall_ne_some.2 fun y u => by simp [(step_sub s a).1 p y u] at this, fun ν' u => this.2 ν' (mono _ _ _ _ (step_sub s a).2 u)⟩
theorem Tied.step {s : S2 N α} {m a} (r : Tied pt s m) (h : Ok pt (s.step a)) : Tied pt (s.step a) (m.raw a) := by
  have b := h.back mono
  obtain ⟨t, g', ms'⟩ := m
  obtain ⟨⟨rfl, rfl⟩, w, cl, r⟩ := r
  have key : ∀ p y, (∀ ν, pt s.γ ν ≠ some p) → g' p = s.g p ∧ ∀ x z, (if x = p then some y else g' x) = some z ↔
      (if x = p then some y else s.g x) = some z ∨ ∃ ν, pt s.γ ν = some x ∧ s.γ ν = some z := fun p y n =>
    ⟨Option.ext fun z => (r p z).trans (or_iff_left fun ⟨ν, u, _⟩ => n ν u), fun x z => by
      split_ifs with e
      exacts [(or_iff_left fun ⟨ν, u, _⟩ => n ν (e ▸ u)).symm, r x z]⟩
  rcases s with ⟨o | ⟨p, n, k⟩ | ⟨ν, p, k⟩, g, ms, γ⟩
  · obtain ⟨x, y⟩ := key [] ((g []).getD (mix none a)) fun ν u => by simpa [S2.step] using (h ν _ u).1
    simp only [Ms.raw, Ms.step, Ms.put, Q2.flat, Q.hd, Q.nx, x]
    exact ⟨⟨rfl, rfl⟩, w, cl, y⟩
  · obtain ⟨x, y⟩ := key p ((g p).getD (mix (n.bind (·.put)) a)) fun ν u => by simpa [S2.step] using (h ν _ u).1
    simp only [Ms.raw, Ms.step, Ms.put, Q2.flat, Q.hd, Q.nx, x]
    exact ⟨⟨rfl, rfl⟩, w _, cl, y⟩
  · obtain ⟨b1, b2⟩ := b ν p w.1
    have x : g' p = γ ν := Option.ext fun z => (r p z).trans ⟨fun u => u.elim (fun u => nomatch b1.symm.trans u) fun ⟨ν', u, v⟩ => b2 ν' u ▸ v, fun u => .inr ⟨ν, w.1, u⟩⟩
    have sb := sub_up γ ν a
    have pv := mono _ _ _ _ sb w.1
    have us : update γ ν (some ((γ ν).getD a)) ν = _ := update_self ..
    simp only [Ms.raw, Ms.step, Ms.put, Q2.flat, Q.hd, Q.nx, x, Option.bind_none, mix_none]
    refine ⟨⟨rfl, List.append_nil _⟩, w.2 _ _ sb us, fun ν' γ' u v => ?_, fun q z => ?_⟩
    · by_cases e : ν' = ν
      · rw [e]; exact (mono _ _ _ _ v pv).trans pv.symm
      · have u := (update_of_ne e ..).symm.trans_ne u
        exact (cl ν' γ' u fun _ _ c => v _ _ (sb _ _ c)).trans (cl ν' _ u sb).symm
    · simp only [S2.step]
      split_ifs with e
      · subst e
        exact ⟨fun u => .inr ⟨ν, pv, us.trans u⟩, fun u => u.elim (fun u => nomatch b1.symm.trans u) fun ⟨ν', u, v⟩ =>
          us.symm.trans ((h ν _ pv).2 ν' u ▸ v)⟩
      · refine (r q z).trans (or_congr_right ⟨fun ⟨ν', u, v⟩ => ⟨ν', mono _ _ _ _ sb u, sb _ _ v⟩, fun ⟨ν', u, v⟩ => ?_⟩)
        have n : ν' ≠ ν := by rintro rfl; exact e (Option.some.inj (u.symm.trans pv))
        rw [update_of_ne n] at v
        exact ⟨ν', (cl ν' _ (v.trans_ne nofun) sb).symm.trans u, v⟩
theorem Tied.run {s : S2 N α} {m} (r : Tied pt s m) (l : List Ans) : Ok pt (l.foldl S2.step s) → Tied pt (l.foldl S2.step s) (l.foldl Ms.raw m) := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ => r
  | append_singleton l a ih => rw [List.foldl_concat, List.foldl_concat]; exact fun h => (ih (h.back mono)).step mono h
end
/-! Labels of uniform answers. -/
def setLab (a : Ans) (w : Wd 32) : Ans := update a 0 ⟨w.1 ++ (a 0).1.drop 32, by simp [w.2, (a 0).2]⟩
theorem lab_set (a w) : labW (setLab a w) = w := Subtype.ext (by simp [labW, lab, setLab, w.2])
theorem set_set (a w) : setLab (setLab a w) (labW a) = a := by simp [setLab, labW, lab, w.2]
theorem relabel {I B : Type} [Fintype (I → B)] [Nonempty B] [Fintype (N → Ans)] {ι : I → N} (h : Injective ι) (get : B → Wd 32) (set : B → Wd 32 → B)
    (a : ∀ b w, get (set b w) = w) (b : ∀ b w, set (set b w) (get b) = b) (f : (I → B) → ℝ) :
    (U (I → B)).E f = (U (I → B)).E fun k => (U (N → Ans)).E fun Φ => f fun i => set (k i) (labW (Φ (ι i))) :=
  E_inv (s := fun z : (I → B) × (N → Ans) => (fun i => set (z.1 i) (labW (z.2 (ι i))), extend ι (fun i => setLab (z.2 (ι i)) (get (z.1 i))) z.2)) (fun z => by
    refine Prod.ext (funext fun i => by simp only [h.extend_apply, lab_set, b]) (funext fun ν => ?_)
    by_cases e : ∃ i, ι i = ν
    · obtain ⟨i, rfl⟩ := e; simp only [h.extend_apply, a, set_set]
    · simp only [extend_apply' _ _ _ e]) f
theorem guess {I : Type} [Fintype (I → Ans)] (L : Finset I) (D : Finset Str) :
    (U (I → Ans)).P (fun Θ => ∃ i ∈ L, lab (Θ i) ∈ D ∪ (L.erase i).image fun j => lab (Θ j)) ≤ #L * ((#D + #L) / 2 ^ 256) := by
  refine (Law.P_exists _ _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
  rw [Law.P, E_inv (s := fun z : (I → Ans) × Ans => (update z.1 i z.2, z.1 i)) fun z => by simp]
  refine Law.E_le _ fun Θ => le_trans (Law.P_mono _ (B := fun a => ∃ x ∈ D ∪ (L.erase i).image fun j => lab (Θ j), lab a = x) fun a m => ⟨_, ?_, rfl⟩)
    ((Law.P_exists _ _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ => (P_unif _).trans_le (lab_law x)).trans ?_))
  · dsimp only at m
    rwa [update_self, image_congr fun j u => congrArg lab (update_of_ne (ne_of_mem_erase u) ..)] at m
  · rw [nsmul_eq_mul, mul_one_div]
    gcongr
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans card_erase_le) _)
end ByteValidator.GhostCalls

import Vrf.Nizk.Proof.DigestsLink
/-! # Two-step hashes: a game on the new oracles against the same game on the old ones -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P α : Type} {RG : G → Type} {V : Z → Type}
namespace Digests
variable {δ : Digests V} (own : S → δ.Mark → Prop) (Good : S → Prop) (ex : Log V → S → P → Option W)
/-- The host of the second family. -/
def direct : (c : Mix G Z δ.Pt S P) → Log δ.Ans → World RG δ.Ans (c.Reply RG V δ.Ans W × Log δ.Ans)
  | .other g, L => (·, L) <$> call (Sum.inl g)
  | .left z, L => Nizk.own (record (δ.run z) L)
  | .right y, L => (fun v => (v, ⟨y, v⟩ :: L)) <$> call (Sum.inr y)
  | .read s π, L => pure (ex (δ.back (own s) L) s π, L)
def off : Mix G Z δ.Pt S P → Bool
  | .left z => decide (∃ τ, δ.ι.e τ = z ∧ ¬ allowed own Good τ) | .read s _ => decide (¬ Good s) | _ => false
def outLaw (o : δ.Out) : PMF (δ.OutV o) := unif _
theorem run_e (τ : δ.Mark) : δ.run (δ.ι.e τ) = (δ.ι.m τ).symm <$> δ.twice τ := Into.hash_e ..
theorem run_rest (y : δ.ι.Rest) : δ.run y.1 = call (R := δ.Ans) (.rest y) := Into.hash_rest ..
theorem inner_calls (H : δ.A → δ.D) {n} (f : Fin n → δ.A) (L : Log δ.Ans) : ∃ I : Log δ.Ans,
    (∀ x ∈ I, ∃ a ∈ List.ofFn f, x = ⟨.inner a, H a⟩) ∧ (∀ j, ⟨.inner (f j), H (f j)⟩ ∈ I) ∧
    (Nizk.own (RG := RG) (record (each n fun j => call (R := δ.Ans) (.inner (f j))) L)).via (fix H) = pure (fun j => H (f j), I ++ L) := by
  induction n generalizing L with
  | zero => exact ⟨[], nofun, nofun, congrArg (fun x => Prog.ret (x, L)) (funext nofun)⟩
  | succ n ih =>
    obtain ⟨I, a, b, c⟩ := ih (fun j => f j.succ) (⟨.inner (f 0), H (f 0)⟩ :: L)
    refine ⟨I ++ [⟨.inner (f 0), H (f 0)⟩], fun x h => ?_, fun j => ?_, ?_⟩
    · rw [List.ofFn_succ]
      rcases List.mem_append.1 h with h | h
      · obtain ⟨y, i, e⟩ := a x h; exact ⟨y, .tail _ i, e⟩
      · exact ⟨_, .head _, List.mem_singleton.1 h⟩
    · induction j using Fin.cases with
      | zero => simp
      | succ j => exact List.mem_append_left _ (b j)
    · simp only [record] at c
      simp only [record, each_succ, serve_seq, serve_call, serve_pure, bind_map_left, own_bind, via_bind, own_call, via_call, fix,
        pure_bind, c, own_pure, via_pure, List.append_assoc, List.singleton_append]
      congr 2
      funext j
      induction j using Fin.cases <;> rfl
theorem stays (H : δ.A → δ.D) {ok : δ.Mark → Prop} (c : Mix G Z δ.Pt S P) (s : δ.Desk) (b : Bad ok H s) :
    Leaves (fun r => Bad ok H r.2) (translate (RG := RG) ok ex H c s) := by
  rcases c with _ | z | (a | ⟨b', d⟩ | _) | _
  · exact fun _ => b
  · exact fun _ => b.congr (fun a h => ⟨h.imp_right (List.mem_append_right _), rfl⟩) fun _ h => h
  · exact b.congr (fun a h => ⟨h.imp_left (.tail _), rfl⟩) fun _ h => h
  · simp only [translate]
    cases find _
    · exact fun _ => b.congr (fun a h => ⟨h, rfl⟩) fun _ h => .tail _ h
    · exact fun _ => b
  · exact fun _ => b
  · exact b

variable {own Good} (E : Env G RG) {ν : (z : Z) → PMF (V z)} (hν : ∀ τ, (ν (δ.ι.e τ)).map (δ.ι.m τ) = unif _)
  (inj : ∀ b p p', allowed own Good ⟨b, p⟩ → allowed own Good ⟨b, p'⟩ → δ.parts b p = δ.parts b p' → p = p')
  (hex : ∀ s, Good s → ∀ L L' π, mine (own s) L = mine (own s) L' → ex L s π = ex L' s π)
theorem law_map_call {β} {z : Z} (f : V z → β) (u : E.σ × Tab V) : lawWith (romAns E ν) (f <$> call (R := Two RG V) (.inr z)) u =
    (ro ν z u.2).map fun r => (f r.1, u.1, r.2) := by
  rw [lawWith_map, lawWith_call, romAns_inr, PMF.map_comp]; rfl
theorem recast {β γ} {R : β → γ → Prop} {p q : PMF β} {p' q' : PMF γ} (e : p = q) (e' : p' = q') (c : Coupled R 1 0 q q') :
    Coupled R 1 0 p p' := e ▸ e' ▸ c
include hν inj hex
theorem step (H : δ.A → δ.D) (c : Mix G Z δ.Pt S P) (L' : Log δ.Ans) (u' : E.σ × Tab δ.Ans) (s : δ.Desk)
    (u : (E.σ × Tab δ.OutV) × Tab V) (hc : off own Good c = false) (i : u'.1 = u.1.1 ∧ Link own Good H L' u'.2 s u.1.2 u.2) :
    Coupled (fun r r' => Bad (allowed own Good) H r'.1.2 ∨ r.1.1 = r'.1.1 ∧ r.2.1 = r'.2.1.1 ∧ Link own Good H r.1.2 r.2.2 r'.1.2 r'.2.1.2 r'.2.2)
      1 0 (lawWith (romAns E (δ.law ν)) ((direct own ex c L').via (fix H)) u')
      (lawWith (romAns (rom E outLaw) ν) (translate (allowed own Good) ex H c s) u) := by
  obtain ⟨e, T'⟩ := u'
  obtain ⟨⟨_, U⟩, T⟩ := u
  obtain ⟨rfl, i⟩ : e = _ ∧ _ := i
  have other : ∀ y : δ.ι.Rest, Coupled (fun r r' => Bad (allowed own Good) H r'.1.2 ∨ r.1.1 = r'.1.1 ∧ r.2.1 = r'.2.1.1 ∧
      Link own Good H r.1.2 r.2.2 r'.1.2 r'.2.1.2 r'.2.2) 1 0
      (lawWith (romAns E (δ.law ν)) ((fun v => (v, ⟨.rest y, v⟩ :: L')) <$> call (R := Two RG δ.Ans) (.inr (.rest y))) (e, T'))
      (lawWith (romAns (rom E outLaw) ν) ((fun v => (v, { s with L := ⟨y.1, v⟩ :: s.L })) <$>
        call (R := Two (Two RG δ.OutV) V) (.inr y.1)) ((e, U), T)) := fun y => by
    refine recast (law_map_call E (z := Pt.rest y) _ _) (law_map_call _ _ _) ?_
    refine .map ((ro_coupled (y := Pt.rest y) (z := y.1) (T₁ := T') (T₂ := T) id (PMF.map_id _) (by simpa using i.rest y)).mono ?_ le_rfl le_rfl)
    rintro _ _ ⟨v, rfl, rfl⟩
    exact .inr ⟨rfl, rfl, i.other y v⟩
  have mark : ∀ {β} {L' s b d p} (f : δ.O b → β) (g : V (δ.ι.e ⟨b, p⟩) → β), (∀ v, f (δ.ι.m ⟨b, p⟩ v) = g v) →
      Link own Good H L' T' s U T → allowed own Good ⟨b, p⟩ → (∀ j, ⟨.inner (δ.parts b p j), d j⟩ ∈ L') →
      Coupled (fun r r' => Bad (allowed own Good) H r'.1.2 ∨ r.1.1 = r'.1.1 ∧ r.2.1 = r'.2.1.1 ∧
      Link own Good H r.1.2 r.2.2 r'.1.2 r'.2.1.2 r'.2.2) 1 0
      (lawWith (romAns E (δ.law ν)) ((fun v => (f v, ⟨.outer b d, v⟩ :: L')) <$> call (R := Two RG δ.Ans) (.inr (.outer b d))) (e, T'))
      (lawWith (romAns (rom E outLaw) ν) ((fun v => (g v, { s with L := ⟨δ.ι.e ⟨b, p⟩, v⟩ :: s.L })) <$>
        call (R := Two (Two RG δ.OutV) V) (.inr (δ.ι.e ⟨b, p⟩))) ((e, U), T)) := fun {β L' s b d p} f g fg i a l => by
    refine recast (law_map_call E (z := Pt.outer b d) _ _) (law_map_call _ _ _) ?_
    by_cases n : Bad (allowed own Good) H s
    · exact .map (.of_forall _ fun _ _ _ => .inl n)
    · obtain ⟨x, y⟩ := i.matched inj a l n
      refine .map ((ro_coupled (y := Pt.outer b d) (δ.ι.m ⟨b, p⟩) (hν _) x).mono ?_ le_rfl le_rfl)
      rintro _ _ ⟨v, rfl, rfl⟩
      exact .inr ⟨fg v, rfl, y v⟩
  rcases c with g | z | (a | ⟨b, d⟩ | y) | ⟨x, π⟩
  · simp only [direct, translate, via_map, via_call, fix, lawWith_map, lawWith_call, romAns_inl, PMF.map_comp]
    exact recast rfl ((lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans
      ((PMF.map_comp ..).trans (PMF.map_comp (p := E.answer g e) ..)))) (coupled_maps _ fun _ _ => .inr ⟨rfl, rfl, i⟩)
  · induction z using δ.ι.cases with
    | h τ =>
      obtain ⟨b, p⟩ := τ
      obtain ⟨I, h1, h2, h3⟩ := inner_calls (RG := RG) H (δ.parts b p) L'
      have a : allowed own Good ⟨b, p⟩ := by_contra fun n => by simpa [off] using (of_decide_eq_false hc) ⟨_, rfl, n⟩
      have := mark (δ.ι.m ⟨b, p⟩).symm id (by simp) (i.grow _ h1) a fun j => List.mem_append_left _ (h2 j)
      simp only [record] at h3
      simp only [direct, translate, run_e, partsOf_e, twice, record, serve_map, serve_seq, serve_call, own_bind, own_map, via_bind,
        via_map, own_call, via_call, fix, pure_bind, h3, Functor.map_map]
      exact this
    | h' y =>
      simp only [direct, translate, run_rest, partsOf_rest, record, serve_call, own_map, own_call, via_map, via_call, fix]
      exact other y
  · exact .pure (.inr ⟨rfl, rfl, i.inner a⟩)
  · simp only [direct, translate, via_map, via_call, fix]
    rcases find_cases fun p => allowed own Good ⟨b, p⟩ ∧ Fits H (· ∈ s.K) ⟨b, d⟩ p with ⟨q, -⟩ | ⟨p, q, a, f⟩ <;> rw [q]
    · refine recast (law_map_call E (z := Pt.outer b d) _ _) ((lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans
        ((PMF.map_comp ..).trans (PMF.map_comp ..)))) (.map ?_)
      by_cases n : Bad (allowed own Good) H { s with U := ⟨b, d⟩ :: s.U }
      · exact .of_forall _ fun _ _ _ => .inl n
      · obtain ⟨x, y⟩ := i.unmatched n
        refine (ro_coupled (y := Pt.outer b d) (ν₂ := outLaw) (z := ⟨b, d⟩) id (PMF.map_id _) x).mono ?_ le_rfl le_rfl
        rintro _ _ ⟨v, rfl, rfl⟩
        exact .inr ⟨rfl, rfl, y v⟩
    · exact mark id _ (fun _ => rfl) i a fun j => by have := i.known _ (f j).1; rwa [(f j).2] at this
  · simp only [direct, translate, via_map, via_call, fix]
    exact other y
  · have g : Good x := by simpa [off] using hc
    exact .pure (.inr ⟨hex x g _ _ _ (by rw [i.logs x g, mine, mine, List.filter_filter]; simp), rfl, i⟩)

/-- A game on the new oracles is won no more often than on the old ones, up to a clash of digests. -/
theorem core [Fintype δ.A] (pos : δ.A → ℕ) (hpos : ∀ b p j, pos (δ.parts b p j) = j.val) {κ : ℕ} (hκ : ∀ b, δ.k b ≤ κ)
    (M : δ.Game RG S P W Prop) {n m : ℕ} (hn : Law.Calls isRight M n) (hm : Law.Calls isMarked M m) (ho : Law.Calls (off own Good) M 0) :
    (rom E (δ.law ν)).law (Prod.fst <$> M.serve (direct own ex) []) True ≤ mean (unif (δ.A → δ.D)) (fun H =>
      (rom (rom E outLaw) ν).law (Prod.fst <$> M.serve (translate (allowed own Good) ex H) ⟨[], [], [], []⟩) True) +
      ((n + κ * m) ^ 2 : ℕ) * (Fintype.card δ.D : ℝ≥0∞)⁻¹ := by
  refine le_trans ?_ (add_le_add_right (bad_le (ok := allowed own Good) ex pos hpos hκ (rom (rom E outLaw) ν) M hn hm) _)
  rw [eager, ← mean_add]
  refine mean_mono _ fun H _ => ?_
  simp only [rom_law_true, via_map, via_serve, mean_lawWith_map]
  rw [← mean_add]
  refine le_trans (mean_mono _ fun e _ => ?_) (mean_map E.start _ _).ge
  rw [← mean_add]
  have := coupled_serve (Inv := fun L' (u' : E.σ × Tab δ.Ans) s (u : (E.σ × Tab δ.OutV) × Tab V) =>
      u'.1 = u.1.1 ∧ Link own Good H L' u'.2 s u.1.2 u.2) (stays ex H) (step ex E hν inj hex H) ho
    (s := []) (t := (e, fun _ => none)) (s' := ⟨[], [], [], []⟩) (t' := ((e, fun _ => none), fun _ => none))
    ⟨rfl, fun _ => rfl, nofun, nofun, fun _ _ h => (h rfl).elim, nofun, nofun, fun _ _ => rfl⟩
    (fun r => ind r.1.1) (fun r => ind r.1.1 + ind (Bad (allowed own Good) H r.1.2)) (fun _ => ind_le_one _) fun r r' h => by
      rcases h with h | h
      · exact le_add_left ((ind_le_one _).trans_eq (by simp [ind, h]))
      · exact le_add_right (h ▸ le_rfl)
  rw [one_mul, add_zero] at this
  exact this
end Digests
end Vrf.Nizk

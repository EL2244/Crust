import Vrf.Vole.AesHide.Proof.Quiet
import Vrf.Vole.AesHide.Proof.Gap
/-! # The games at degree 2 are those of the plain form on pinned tables -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G α σ σ' : Type} {RG : G → Type}

/-- The calls of an adversary at degree 2, which reads the third hash from τ. -/
def conv (τ : (z : Z P) → V P z) : (c : Call P G) → Adv P RG (c.Reply RG (V P) (Proof (opsTwo P)))
  | .other x => call (Ask.other x)
  | .hash z => if third z then pure (τ z) else call (Ask.hash z)
  | .prove s w => Option.map back <$> call (R := Reply P RG) (Ask.prove s w)
theorem conv_fits (τ) (B : AdvTwo P RG α) {q n} (f : B.Fits q n) : Asker.Fits (B.via (conv τ)) q n := by
  induction B generalizing q n with
  | ret => exact ⟨trivial, trivial⟩
  | draw l k ih => exact ⟨fun b hb => (ih b ⟨f.1 b hb, f.2 b hb⟩).1, fun b hb => (ih b ⟨f.1 b hb, f.2 b hb⟩).2⟩
  | ask c k ih =>
    have h (v) := ih v ⟨f.1.2 v, f.2.2 v⟩
    rcases c with x | z | ⟨s, w⟩
    · exact ⟨⟨f.1.1, fun v => (h v).1⟩, f.2.1, fun v => (h v).2⟩
    · change Asker.Fits (conv τ (.hash z) >>= _) q n
      rw [conv]; split
      · exact ⟨lawCalls_mono (h _).1 (Nat.sub_le ..), (h _).2⟩
      · exact ⟨⟨f.1.1, fun v => (h v).1⟩, f.2.1, fun v => (h v).2⟩
    · exact ⟨⟨f.1.1, fun v => (h _).1⟩, f.2.1, fun v => (h _).2⟩
theorem salted_third {z : Z P} (h : third z) : salted z = [] := by
  rcases z with z | z
  · cases z <;> first | rfl | cases h
  · rfl
theorem wary_rel {K₂ : (c : Call P G) → σ → PMF (c.Reply RG (V P) (Proof (opsTwo P)) × σ)} {K : (c : Call P G) → σ' → PMF (Reply P RG c × σ')}
    (τ) (I : σ → σ' → Prop)
    (other : ∀ x s t, I s t → ∀ φ φ', (∀ r s' t', I s' t' → φ (r, s') = φ' (r, t')) → mean (K₂ (.other x) s) φ = mean (K (.other x) t) φ')
    (hash : ∀ z s t, I s t → ∃ v s', K₂ (.hash z) s = .pure (v, s') ∧
      if third z then v = τ z ∧ I s' t else ∃ t', K (.hash z) t = .pure (v, t') ∧ I s' t')
    (prove : ∀ x w s t, I s t → ∀ φ φ', (∀ r s' t', I s' t' → φ (Option.map back r, s') = φ' (r, t')) →
      mean (K₂ (.prove x w) s) φ = mean (K (.prove x w) t) φ')
    (check : ∀ x π s t, I s t → ∃ v s' v' t', lawWith K₂ (((opsTwo P).verify x (back π)).via fun z => call (Ask.hash z)) s = .pure (v, s') ∧
      lawWith K (((ops P).verify x π).via fun z => call (Ask.hash z)) t = .pure (v', t') ∧ I s' t')
    (B : AdvTwo P RG Prop) {s t} (i : I s t) {φ φ'} (e : ∀ a s' t', I s' t' → φ (a, s') = φ' (a, t')) :
    mean (lawWith K₂ (waryTwo B) s) φ = mean (lawWith K (wary (B.via (conv τ))) t) φ' := by
  rw [waryTwo, wary, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, lawWith_via]
  refine mean_rel (fun a b => a.1 = b.1 ∧ I a.2 b.2) ?_ B ⟨rfl, i⟩ (by rintro a ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, j⟩; exact e _ _ _ j)
  rintro (x | z | ⟨x, w⟩) ⟨u, s⟩ ⟨_, t⟩ ⟨rfl, i⟩ ψ ψ' h
  · simp only [conv, lawWith_call, Common.under, waryTwoHost, waryHost, mean_map, mean_lawWith_map]
    exact other x s t i _ _ fun r _ _ j => h _ _ _ ⟨rfl, j⟩
  · obtain ⟨v, s', a, b⟩ := hash z s t i
    simp only [conv, Common.under, waryTwoHost, mean_map, mean_lawWith_map, lawWith_call, a, mean_pure]
    split at b
    · rw [if_pos ‹_›, salted_third ‹_›, b.1]
      exact Eq.symm ((mean_pure ..).trans (h _ _ _ ⟨rfl, b.2⟩).symm)
    · obtain ⟨t', b, j⟩ := b
      simp only [if_neg ‹_›, lawWith_call, Common.under, waryHost, mean_map, mean_lawWith_map, b, mean_pure]
      exact h _ _ _ ⟨rfl, j⟩
  · rw [conv, mean_lawWith_map, lawWith_call, Common.under, Common.under, mean_map, mean_map, waryTwoHost, waryHost,
      mean_lawWith_call_seq, mean_lawWith_call_seq]
    refine prove x w s t i _ _ fun r s' t' j => ?_
    rcases r with _ | π
    · exact pure_pure (h _ _ _ ⟨rfl, j⟩)
    · obtain ⟨v, s'', v', t'', a, b, j⟩ := check x π s' t' j
      dsimp only [Option.map_some]
      rw [mean_lawWith_seq, mean_lawWith_seq, a, b, mean_pure, mean_pure]
      exact pure_pure (h _ _ _ ⟨rfl, j⟩)

section Hosts
variable {Z S W Pf K : Type} {V : Z → Type} {rel : S → W → Prop} (Γ : System rel V Pf K) (E : Env G RG) (g : (z : Z) → V z)
theorem real_hash (z u) : Common.under (outer E g) (Γ.realHost (RG := RG)) (Ask.hash z) u = .pure (g z, u) := by
  simp only [Common.under, System.realHost, lawWith_map, lawWith_call, outer, PMF.pure_map]
theorem real_other (x u φ) : mean (Common.under (outer E g) (Γ.realHost (RG := RG)) (Ask.other x) u) φ =
    mean (E.answer x u.2) fun r => φ (r.1, u.1, r.2) := by
  simp only [Common.under, System.realHost, mean_map, mean_lawWith_map, lawWith_call, outer]
theorem real_prove {s w v} (h : fixed g (Γ.prove s w) = .pure v) (u) : Common.under (outer E g) (Γ.realHost (RG := RG)) (Ask.prove s w) u =
    .pure (if Γ.Admits u.1 s w then (v, (s, w) :: u.1, u.2) else (none, u)) := by
  simp only [Common.under, System.realHost]
  split
  · simp only [lawWith_map, outer_own, h, PMF.pure_map]
  · simp only [lawWith_pure, PMF.pure_map]
theorem real_quiet (p : Prog Z V α) (h : NoDraw p) (u) :
    lawWith (Common.under (outer E g) Γ.realHost) (p.via fun z => call (Ask.hash z)) u = .pure (val g p, u) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask z k ih =>
    refine (lawWith_call_seq (R := Ask.Reply RG V Pf) _ (Ask.hash z) (fun v => (k v).via fun z => call (Ask.hash z)) u).trans ?_
    rw [real_hash, PMF.pure_bind]; exact ih _ (h _)
theorem light_plain (p : Prog Z V α) (h : NoDraw p) (L l A e) : let g' := fun z => (Γ.set l z).getD (g z)
    lawWith (light Γ E g) (p.via fun z => call (Ask.hash z)) (L, l, A, e) = .pure (val g' p, L, l, trace g' p ++ A, e) := by
  induction p generalizing A with
  | ret a => rfl
  | draw => exact h.elim
  | ask z k ih =>
    refine (lawWith_call_seq (R := Ask.Reply RG V Pf) _ (Ask.hash z) (fun v => (k v).via fun z => call (Ask.hash z)) _).trans ?_
    exact (PMF.pure_bind ..).trans ((ih _ (h _) _).trans (by simp [trace]))
theorem real_light (B : Asker RG V S W Pf Prop) (e) : mean (lawWith (outer E g) (Γ.real B) e) (fun r => ind r.1) =
    mean (lawWith (Common.under (outer E g) Γ.realHost) B ([], e)) fun r => ind r.1 := by
  rw [System.real, mean_lawWith_map, mean_lawWith_serve]
theorem ideal_light (B : Asker RG V S W Pf Prop) (e) :
    mean (lawWith (outer E g) (Prod.fst <$> Γ.ideal true (Γ.orGuessed B)) e) (fun r => ind r.1) =
      mean (lawWith (light Γ E g) B ([], Γ.start, [], e)) fun r =>
        ind (r.1 ∨ ∃ x ∈ r.2.1, (x.1, Γ.secret x.2) ∈ r.2.2.2.1.flatMap (Γ.guess r.2.2.1)) := by
  rw [mean_lawWith_map, System.ideal, mean_lawWith_serve, System.orGuessed, mean_lawWith_seq, System.forget, mean_lawWith_serve]
  refine Eq.trans (mean_congr _ fun r _ => ?_) (light_eq Γ E g B [] _ e _)
  simp only [mean_lawWith_call_seq, Common.under, System.idealHost, lawWith_pure, mean_map, mean_pure]
end Hosts

/-- The simulator has nothing to do with the third hash. -/
structure Deaf (F : Faker (ops P)) : Prop where
  install : ∀ p h z, third z → F.install p h z = none
  guess : ∀ σ π a z, third z.1 → F.guess σ π a z = []
  note : ∀ g σ π, fixed (pinT g) (F.note σ π) = fixed g (F.note σ π)
theorem cases_third {z : Z P} (h : third z) : ∃ a b c, z = .inl (.third a b c) := by
  rcases z with z | z
  · cases z <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  · cases h
theorem deaf_faker : Deaf (faker P) :=
  ⟨fun _ _ _ h => by obtain ⟨_, _, _, rfl⟩ := cases_third h; rfl, fun _ _ _ ⟨_, _⟩ h => by obtain ⟨_, _, _, rfl⟩ := cases_third h; rfl,
    fun g σ π => by rw [fixed_eq_val _ (cost_note loose σ π).1, fixed_eq_val _ (cost_note loose σ π).1, (quiet g (cost_note loose σ π)).1]⟩
theorem deaf_padded : Deaf (padded P) :=
  ⟨deaf_faker.install, fun _ _ _ ⟨_, _⟩ h => by obtain ⟨_, _, _, rfl⟩ := cases_third h; rfl, fun g σ π => by
    simp only [padded, Math.fixed_seq, deaf_faker.note, Math.fixed_sample, Math.fixed_pure]⟩
variable (F : Faker (ops P)) (t : ℕ) (E : Env G RG) (g : (z : Z P) → V P z) (n : P.nh = 0) (B : AdvTwo P RG Prop) (e : E.σ)
abbrev plainSys := (ops P).system F (Outer.fixed P.R ((), fun _ _ => ())) True t
def simBack (l : (plainSys F t).σ) : (systemTwo F t).σ := List.map (fun y => (y.1, y.2.map madeBack)) l
theorem admits_two (L x w) : (systemTwo F t).Admits L x w ↔ (plainSys F t).Admits L x w := by
  simp only [System.Admits, systemTwo, Ops.system]
include n
theorem real_two : mean (lawWith (outer E g) ((systemTwo F t).real (waryTwo B)) e) (fun r => ind r.1) =
    mean (lawWith (outer E (pinT g)) ((plainSys F t).real (wary (B.via (conv g)))) e) fun r => ind r.1 := by
  refine (real_light ..).trans (Eq.trans (wary_rel g Eq ?_ ?_ ?_ ?_ B rfl (by rintro _ _ _ rfl; rfl)) (real_light ..).symm)
  · rintro x s _ rfl φ φ' h
    exact (real_other ..).trans ((mean_congr _ fun _ _ => h _ _ _ rfl).trans (real_other ..).symm)
  · rintro z s _ rfl
    refine ⟨_, _, real_hash .., ?_⟩
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨_, (real_hash ..).trans (congrArg (fun v => PMF.pure (v, s)) (pinT_of (Bool.eq_false_iff.2 ‹_›))), rfl⟩
  · rintro x w s _ rfl φ φ' h
    have a : fixed g ((systemTwo F t).prove x w) = .pure ((val (pinT g) ((ops P).prove (say x) w)).map back) :=
      (PMF.pure_bind _ _).trans ((fixed_eq_val g (noDraw_two (say x) w)).trans (congrArg _ (pin_prove g n ..)))
    have b : fixed (pinT g) ((plainSys F t).prove x w) = .pure (val (pinT g) ((ops P).prove (say x) w)) :=
      (PMF.pure_bind _ _).trans (fixed_eq_val _ (noDraw_prove (say x) w))
    refine (congrArg (mean · φ) (real_prove _ E g a s)).trans (Eq.trans (pure_pure ?_) (congrArg (mean · φ') (real_prove _ E _ b s)).symm)
    by_cases ad : (plainSys F t).Admits s.1 x w
    · exact (congrArg φ (if_pos ((admits_two ..).2 ad))).trans ((h _ _ _ rfl).trans (congrArg φ' (if_pos ad)).symm)
    · exact (congrArg φ (if_neg (mt (admits_two ..).1 ad))).trans ((h none _ _ rfl).trans (congrArg φ' (if_neg ad)).symm)
  · rintro x π s _ rfl
    exact ⟨_, _, _, _, real_quiet _ E g _ (noDraw_verify_two x π) s, real_quiet _ E _ _ (noDraw_verify x π) s, rfl⟩
theorem simulate_two (d : Deaf F) (x : P.St) (l) {ψ₂ ψ} (h : ∀ r l', ψ₂ (Option.map back r, simBack F t l') = ψ (r, l')) :
    mean (fixed g ((systemTwo F t).simulate x (simBack F t l))) ψ₂ = mean (fixed (pinT g) ((plainSys F t).simulate x l)) ψ := by
  have same {β : Type} (l : List (P.St × β)) (p) (hp : ∀ y, p y = true ↔ y.1 = x) : l.find? p = l.find? fun y => decide (y.1 = x) := by
    congr 1; funext y; exact Bool.eq_iff_iff.2 ((hp _).trans (by simp))
  have fm : List.find? (fun y => decide (y.1 = x)) (simBack F t l) =
      (List.find? (fun y => decide (y.1 = x)) l).map fun y => (y.1, y.2.map madeBack) := List.find?_map
  rcases f : List.find? (fun y => decide (y.1 = x)) l with _ | y
  · have a := simulate_none (twoFaker F) (Outer.fixed P.R (say x).2) t x (simBack F t l) g (a := (say x).2) rfl
      (fun p hp => (same _ p hp).trans (fm.trans (by rw [f]; rfl))) ψ₂
    have b := simulate_none F (Outer.fixed P.R (say x).2) t x l (pinT g) (a := (say x).2) rfl (fun p hp => (same l p hp).trans f) ψ
    refine a.trans (Eq.trans ((pin_fake g n F (d.note g) x _).trans (mean_congr _ fun r _ => ?_)) b.symm)
    have := h (r.map (·.π)) ((x, r) :: l)
    cases r <;> exact this
  · have a := simulate_some (twoFaker F) (Outer.fixed P.R (say x).2) t x (simBack F t l) (y := (y.1, y.2.map madeBack))
      fun p hp => (same _ p hp).trans (fm.trans (by rw [f]; rfl))
    have b := simulate_some F (Outer.fixed P.R (say x).2) t x l fun p hp => (same l p hp).trans f
    refine (congrArg (fun p => mean (fixed g p) ψ₂) a).trans (Eq.trans (pure_pure ?_) (congrArg (fun p => mean (fixed (pinT g) p) ψ) b).symm)
    have := h (y.2.map (·.π)) l
    rcases y with ⟨_, _ | _⟩ <;> exact this
theorem ideal_two (d : Deaf F) : mean (lawWith (outer E g) (Prod.fst <$> (systemTwo F t).ideal true ((systemTwo F t).orGuessed (waryTwo B))) e)
      (fun r => ind r.1) = mean (lawWith (outer E (pinT g)) (Prod.fst <$> (plainSys F t).ideal true
        ((plainSys F t).orGuessed (wary (B.via (conv g))))) e) fun r => ind r.1 := by
  let m := simBack F t
  have set (l z) : (systemTwo F t).set (m l) z = (plainSys F t).set l z :=
    List.findSome?_map.trans (congrArg (List.findSome? · _) (funext fun y => by rcases y with ⟨_, _ | _⟩ <;> rfl))
  have none (l z) (h : third z) : (plainSys F t).set l z = none :=
    List.findSome?_eq_none_iff.2 fun y _ => by rcases y with ⟨_, _ | y⟩; exacts [rfl, d.install _ _ _ h]
  have gs (l z) : (systemTwo F t).guess (m l) z = (plainSys F t).guess l z :=
    congrArg (List.take t) ((List.flatMap_map ..).trans (congrArg (List.flatMap · _) (funext fun y => by rcases y with ⟨_, _ | _⟩ <;> rfl)))
  have g0 (l z x) (h : x ∈ (plainSys F t).guess l z) : third z.1 = false := Bool.eq_false_iff.2 fun c => by
    obtain ⟨⟨_, _ | y⟩, -, h⟩ := List.mem_flatMap.1 (List.mem_of_mem_take h)
    · cases h
    · simp [d.guess _ _ _ _ c] at h
  refine (ideal_light ..).trans (Eq.trans ?_ (ideal_light ..).symm)
  refine wary_rel g (fun s u => ∃ A, s = (u.1, m u.2.1, A, u.2.2.2) ∧ ∀ x, third x.1 = false → (x ∈ A ↔ x ∈ u.2.2.1))
    ?_ ?_ ?_ ?_ B ⟨_, rfl, fun _ _ => .rfl⟩ ?_
  · rintro x _ ⟨L, l, A', e⟩ ⟨A, rfl, i⟩ φ φ' h
    simp only [light, mean_map]
    exact mean_congr _ fun _ _ => h _ _ _ ⟨_, rfl, i⟩
  · rintro z _ ⟨L, l, A', e⟩ ⟨A, rfl, i⟩
    refine ⟨_, _, rfl, ?_⟩
    dsimp only
    rw [set]
    split
    · next c => exact ⟨by rw [none l z c]; rfl, _, rfl, fun x hx => (List.mem_cons.trans (or_iff_right fun q => by
        rw [q, c] at hx; cases hx)).trans (i x hx)⟩
    · next c =>
      refine ⟨(L, l, _ :: A', e), ?_, _, rfl, fun x hx => List.mem_cons.trans ((or_congr_right (i x hx)).trans List.mem_cons.symm)⟩
      rw [← pinT_of (g := g) (Bool.eq_false_iff.2 c)]; rfl
  · rintro x w _ ⟨L, l, A', e⟩ ⟨A, rfl, i⟩ φ φ' h
    simp only [light]
    by_cases ad : (plainSys F t).Admits L x w
    swap
    · simp only [if_neg ad, if_neg (mt (admits_two F t L x w).1 ad), mean_pure]
      exact h .none _ _ ⟨_, rfl, i⟩
    simp only [if_pos ad, if_pos ((admits_two F t L x w).2 ad), mean_map]
    exact simulate_two F t g n d x l fun r l' => h r _ ((x, w) :: L, l', A', e) ⟨_, rfl, i⟩
  · rintro x π _ ⟨L, l, A', e⟩ ⟨A, rfl, i⟩
    refine ⟨_, _, _, _, light_plain _ E g _ (noDraw_verify_two x π) .., light_plain _ E _ _ (noDraw_verify x π) .., _, rfl,
      fun y hy => List.mem_append.trans ((or_congr ?_ (i y hy)).trans List.mem_append.symm)⟩
    have : (fun z => ((plainSys F t).set l z).getD (pinT g z)) = pinT fun z => ((systemTwo F t).set (m l) z).getD (g z) := funext fun z => by
      cases c : third z
      · rw [pinT_of c, pinT_of c, set]
      · rw [none l z c]; obtain ⟨_, _, _, rfl⟩ := cases_third c; rfl
    rw [this]; exact (pin_verify _ n x π y hy).symm
  · rintro a _ ⟨L, l, A', e⟩ ⟨A, rfl, i⟩
    refine ind_congr (or_congr_right (exists_congr fun x => and_congr_right fun _ => ?_))
    simp only [List.mem_flatMap, gs]
    exact exists_congr fun z => and_congr_left fun h => i z (g0 l z _ h)
variable [Fintype (Pt P)]
omit n in
/-- The third hash is independent of the rest. -/
theorem split_third (Φ : ((c : Call P G) → Adv P RG (c.Reply RG (V P) (Proof (opsTwo P)))) → Ω P → ℝ≥0∞) :
    (mean (μ P) fun ω => Φ (conv (tab ω)) (pin ω)) = mean (μ P) fun ω' => mean (μB P true) (Φ (conv (tab ω'))) := by
  let mix (a b : Ω P) : Ω P := (fun z => if third (.inl z) then a.1 z else b.1 z, b.2)
  have inv : Function.Involutive fun p : Ω P × Ω P => (mix p.2 p.1, mix p.1 p.2) := fun p =>
    Prod.ext (Prod.ext (funext fun z => by simp only [mix]; split <;> rfl) rfl) (Prod.ext (funext fun z => by simp only [mix]; split <;> rfl) rfl)
  let : Fintype (Ω P) := inferInstance
  let : Fintype (Ω P × Ω P) := instFintypeProd _ _
  simp only [μB, mean_map, μ]
  rw [← mean_unif_prod fun p : Ω P × Ω P => Φ (conv (tab p.1)) (pin p.2), ← mean_const (unif (Ω P)) (mean _ _),
    ← mean_unif_prod fun p : Ω P × Ω P => Φ (conv (tab p.2)) (pin p.2)]
  refine (mean_unif_equiv inv.toPerm _).symm.trans (mean_congr _ fun p _ => ?_)
  refine congrArg₂ Φ (funext fun c => ?_) (Prod.ext (funext fun z => by cases z <;> rfl) rfl)
  rcases c with x | z | ⟨s, w⟩
  · rfl
  · refine ite_congr rfl (fun c => ?_) fun _ => rfl
    obtain ⟨_, _, _, rfl⟩ := cases_third c; rfl
  · rfl
theorem within_two (d : Deaf F) {ε} (h : ∀ τ, Within E (μB P true) (plainSys F t) (wary (B.via (conv τ))) ε) :
    Within E (μ P) (systemTwo F t) (waryTwo B) ε := by
  unfold Within
  simp only [real_two F t E _ n, ideal_two F t E _ n _ _ d, ← tab_pin]
  rw [split_third fun c ω => mean E.start fun e => mean (lawWith (outer E (tab ω)) ((plainSys F t).real (wary (B.via c))) e) fun r => ind r.1,
    split_third fun c ω => mean E.start fun e => mean (lawWith (outer E (tab ω)) (Prod.fst <$> (plainSys F t).ideal true
      ((plainSys F t).orGuessed (wary (B.via c)))) e) fun r => ind r.1, ← mean_add_const]
  exact mean_mono _ fun ω _ => h _
end Vrf.Vole.Cipher

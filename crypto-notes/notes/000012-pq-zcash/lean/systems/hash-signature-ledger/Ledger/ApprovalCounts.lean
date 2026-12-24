import Ledger.FormActions
import Ledger.MadeNotes
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}

theorem listed (hP : P.Ok) (hH : Inj H) {an Y runs avk β} {N N' : Full Nat} (r : Ring P H an Y)
    (s : Y.WitS P H S) (ok : ∀ R ∈ runs, R.Ok P H) (nf : NoForgery H S runs avk Y) (o : N.Of H avk β)
    (m : N' ∈ Y.ins) (e : N'.pk H = N.pk H) :
    ∃ R ∈ runs, R.avk = avk ∧ Truth H R Y ∧ Obeys P H R Y ∧ R.Lists (N'.note H) := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  obtain ⟨R, hR, a, e, l1, l2⟩ := approval_owner_ok hP hH an Y runs avk β N 0 0 j r s ok nf hj (.inl ⟨o, N', m, .inl e⟩)
  obtain ⟨t, b⟩ := approval_truth_ok hP hH an Y R r ⟨ok R hR, by rw [e]⟩
  obtain ⟨c, hc⟩ := zip_mem (l := R.cells) l1 (by have := (ok R hR).1.2.2.1; omega)
  have : N'.note H ∈ (c.acts.filter (·.spend)).map (·.N) := by
    rw [(t.2 _ hc).2.1]; exact List.mem_map.2 ⟨_, m, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.1 this
  rw [List.mem_filter] at hx
  exact ⟨R, hR, a, t, b, x, List.mem_flatMap.2 ⟨c, zip_fst hc, hx.1⟩, hx.2, e⟩
theorem count_one {α} {f : α → Nat} {x} : ∀ {l : List α}, (l.Pairwise fun a b => f a ≠ f b) → x ∈ l →
    (l.filter fun y => f y = f x).length = 1
  | a :: l, h, m => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 m with rfl | m
    · simpa using fun b hb => (h.1 b hb).symm
    · simpa [h.1 x m] using count_one h.2 m
theorem approved (hP : P.Ok) (hH : Inj H) {ch runs os} (h : Honest P H S ch runs os) {o} (ho : o ∈ os)
    {x} (hx : x ∈ forms ch) (m : o.1 ∈ x.2.ins) : Approved P H ch runs o x.2 :=
  ⟨listed hP hH (h.1.1.ring hx) (h.2.1 x hx) h.2.2.1 ((h.2.2.2 o ho).2 x hx) (h.2.2.2 o ho).1 m rfl,
    count_one (f := fun y : Nat × WForm => y.2.eff.tx H)
      ((h.1.far hP hH).imp fun c e => c (.inr (.inr e))) hx⟩
theorem owner_decides (hP : P.Ok) (hH : Inj H) (ch runs os ℓ Y) : OwnerDecides P H S ch runs os ℓ Y := by
  intro h
  refine ⟨fun o ho l => ?_, fun A hin x hx m => ?_⟩
  · by_cases s : o.1 ∈ spent ch
    · obtain ⟨x, hx, m⟩ := mem_spent.1 s; exact .inr ⟨x, hx, approved hP hH h ho hx m⟩
    · exact .inl ((h.1.credited_iff hP hH).2 ⟨leaf_made_form hP hH ch _ h.1.1 l, s⟩)
  · refine (no_preemption hP hH ch ℓ Y h.1 A x hx (.inl m)).imp_left ?_
    rintro ⟨N, a, b⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hin N a)
    exact ⟨o, ho, a, approved hP hH h ho hx b⟩
theorem public_owner_run_ok (hP : P.Ok) (hH : Inj H) (ch runs o f) : PublicOwnerRun P H S ch runs o f := by
  intro h y hy m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  have B := h.1.1.base hP hH
  obtain ⟨N', m', e⟩ := (B.pairs x hx).nf hH m
  obtain ⟨e1, e2, e3, e4⟩ := (Full.mk_inj hH).1 e
  have pk : N'.pk H = o.1.pk H := (Full.pk_inj hH).2 ⟨e2.symm, e1.symm⟩
  obtain ⟨a, b⟩ := h.2.2.2 o (by simp)
  obtain ⟨R, hR, a, t, _, l⟩ := listed hP hH (h.1.1.ring hx) (h.2.1 x hx) h.2.2.1 (b x hx) a m' pk
  refine ⟨R, hR, a, t.1, N'.v, by simpa only [Full.note, pk, e3, e4] using l, fun lf => ?_⟩
  rw [h.1.mk_inj hP hH (leaf_made_form hP hH ch _ h.1.1 lf) (B.spent_made hP hH (mem_spent.2 ⟨x, hx, m'⟩)) e]
theorem public_run_match_ok (hP : P.Ok) (hH : Inj H) (ch R R') : PublicRunMatch P H ch R R' := by
  intro W ok ok' y hy e
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  have r := W.ring hx
  obtain ⟨t, o⟩ := approval_truth_ok hP hH _ _ R r ⟨ok, e⟩
  refine ⟨t.1, fun c hc => ?_, fun e' => ?_⟩
  · obtain ⟨o1, o2, o3⟩ := o.1 _ (zip_fst hc)
    obtain ⟨t1, -, -, t4⟩ := t.2 c hc
    refine ⟨fun a ha hs => ?_, fun f hf => ?_, o2, o3 _ (W.1.2.2.1 _ hy).2.1, t4, by
      rw [r.cellPairs (On.alike hH r ⟨ok, e⟩ hc).1]; simpa using congrArg List.length t1⟩
    · rw [r.cellPairs (On.alike hH r ⟨ok, e⟩ hc).1]
      have g := congrArg (·[a.2]?) t1
      simp only [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 ha, Option.map_some] at g ⊢
      obtain ⟨b, hb, g⟩ := Option.map_eq_some_iff.1 g.symm
      simp only [Prod.mk.injEq] at g
      rw [hb, show a.1.N.ψ = (a.1.N.tri H).ψ from rfl, ← g.2]
      cases b with
      | spend => exact absurd g.1.symm hs
      | out => rfl
    · have : c.2 = x.2.eff.c - 1 := by
        have := t4.1 (by rw [Option.mem_def] at hf; simp [hf]); omega
      obtain ⟨a, b, d, _⟩ := o1 f hf
      exact ⟨by rw [this, ← a]; exact b, d⟩
  · exact (approval_runs_ok hP hH _ _ R R' r ⟨ok, e⟩ ⟨ok', e'⟩).1.imp_right (.imp_right fun h => ⟨h.1, h.2.1⟩)
theorem spend_own_keys_ok (hP : P.Ok) (hH : Inj H) (ch R K k N) : SpendOwnKeys P H ch R K k N := by
  intro W x hx on h pk
  have r := W.1.ring hx
  have e : (K.full H k N).tri H = N.tri H := by simp only [Full.tri, Full.note, ← pk]; rfl
  have : N.tri H ∈ x.2.makes H := by
    rcases h with ⟨a, ha, s, rfl⟩ | ⟨c, hc, f, hf, rfl⟩
    · obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨j, hj⟩ := mem_zip R.lo hc
      obtain ⟨lt, al⟩ := on.alike hH r hj
      refine outs_makes (mem_Youts.2 ⟨j, lt, ?_⟩)
      rw [Cell.outs, ← (ins_eq hH _ al.acts).2.1]
      exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using s⟩, rfl⟩
    · rw [WForm.makes, (((approval_truth_ok hP hH _ _ R r on).2.1 c hc).1 f hf).1]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  rw [Accept, W.credited_iff hP hH, e]
  exact ⟨fun h => h.2.2, fun h => ⟨pk, mem_made.2 ⟨x, hx, this⟩, h⟩⟩
end PrunedLedger
